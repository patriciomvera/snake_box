import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s35899 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457393) (lf 57349) (lf 57349)) (node (lf 100617059360903) (lf 86871887822876) (lf 100617059360903) (lf 100617059360903)) (node (lf 8707854107422429315212) (lf 7896125293534955274286) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104396091627) (lf 1044942876092203076) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1140924421) (lf 963877533244899358) (lf 1140924421) (lf 1140924421)) (node (lf 11142328850567594819598) (lf 138548935098396) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9076798002144061571222) (lf 1080963973643927606) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9224480056519836713138) (lf 6051207673089068548108) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 44531361882121) (lf 13691805772) (lf 44531361882121) (lf 44531361882121)) (node (lf 499739) (lf 9298239963929923944478) (lf 499739) (lf 499739)) (node (lf 6510338079) (lf 1144052852273938516) (lf 6510338079) (lf 6510338079)) (node (lf 139654890127584) (lf 9076536757075279380502) (lf 139654890127584) (lf 139654890127584))) (node (node (lf 1286299) (lf 1080956277062172688) (lf 1286299) (lf 1286299)) (node (lf 44535120453701) (lf 8264925065921484406828) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369543845) (lf 1130512368188047382) (lf 15369543845) (lf 15369543845)) (node (lf 3547567) (lf 127556503011396) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335443) (lf 3539325) (lf 1335443) (lf 1335443)) (node (lf 57728185999397) (lf 8264916049926136627228) (lf 57728185999397) (lf 57728185999397)) (node (lf 62127843418185) (lf 123156980039726) (lf 62127843418185) (lf 62127843418185)) (node (lf 9298240007368016167116) (lf 1130537662727225452) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9597722763) (lf 900827139401121836) (lf 9597722763) (lf 9597722763)) (node (lf 12282388627) (lf 94568603549726) (lf 12282388627) (lf 12282388627)) (node (lf 123159866687688) (lf 9372080996614564446262) (lf 123159866687688) (lf 123159866687688)) (node (lf 69826975260759) (lf 135249326424076) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1220629) (lf 14362894422) (lf 1220629) (lf 1220629)) (node (lf 8389107765) (lf 95668786282536) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401457348696) (lf 138554572243056) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3244301) (lf 9076770944255903072278) (lf 3244301) (lf 3244301))) (node (node (lf 10551816850382935736334) (lf 11677319184) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 57730333810761) (lf 8264961094718503436332) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638257831) (lf 1130537657895387172) (lf 15638257831) (lf 15638257831)) (node (lf 3342667) (lf 129757942218856) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13221568645) (lf 13086916624) (lf 13221568645) (lf 13221568645)) (node (lf 11611234443) (lf 7379517370382741323804) (lf 11611234443) (lf 11611234443)) (node (lf 7718232147) (lf 109963242962996) (lf 7718232147) (lf 7718232147)) (node (lf 132507192058031) (lf 675614716265152520) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 95118293049483) (lf 1144021519413788718) (lf 95118293049483) (lf 95118293049483)) (node (lf 134152566751396) (lf 98966650126366) (lf 134152566751396) (lf 134152566751396)) (node (lf 1810587) (lf 139651399532616) (lf 1810587) (lf 1810587)) (node (lf 9372058511608756486326) (lf 134149948997646) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 5838921751) (lf 16912449603) (lf 5838921751) (lf 5838921751)) (node (lf 1663171) (lf 900812290088566824) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 1044920334828765192) (lf 1876131) (lf 1876131)) (node (lf 3490077) (lf 1044925280483213348) (lf 3490077) (lf 3490077))) (node (node (lf 417827) (lf 1135007169977434128) (lf 417827) (lf 417827)) (node (lf 972888033719779464) (lf 1135001672419541036) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132506789404873) (lf 13154607172) (lf 132506789404873) (lf 132506789404873)) (node (lf 3277145) (lf 7969885260326791331908) (lf 3277145) (lf 3277145)))) (node (node (node (lf 2617434119) (lf 810737553593761820) (lf 2617434119) (lf 2617434119)) (node (lf 95119232770189) (lf 963856087936303132) (lf 95119232770189) (lf 95119232770189)) (node (lf 65426780905495) (lf 123157382692916) (lf 65426780905495) (lf 65426780905495)) (node (lf 1657386792662171728) (lf 1062924286098341896) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 25840603766799) (lf 1135007169977540662) (lf 25840603766799) (lf 25840603766799)) (node (lf 100617327796375) (lf 963857187447930910) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241820749) (lf 9372026965513663807564) (lf 6241820749) (lf 6241820749)) (node (lf 1139548161054703836) (lf 9932767252) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 3825393685) (lf 1144000075715018768) (lf 3825393685) (lf 3825393685)) (node (lf 1026932878448541828) (lf 1144006672785244200) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047258149) (lf 10403086356) (lf 7047258149) (lf 7047258149)) (node (lf 3375405) (lf 129753513033766) (lf 3375405) (lf 3375405))) (node (node (lf 99517413499013) (lf 688144) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535388872717) (lf 9372080991117006307372) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726091) (lf 16510050422) (lf 15906726091) (lf 15906726091)) (lf 3260771)))) (node (node (node (node (lf 1106053) (lf 3211639) (lf 1106053) (lf 1106053)) (node (lf 8486322024707362447522) (lf 7527028272577902870556) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 16040681615) (lf 963865983540953134) (lf 16040681615) (lf 16040681615)) (node (lf 139104127639725) (lf 108862053679174) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 4899282953) (lf 10603749406) (lf 4899282953) (lf 4899282953)) (node (lf 131403384938639) (lf 756691604454309918) (lf 131403384938639) (lf 131403384938639)) (node (lf 1777753) (lf 8265105215404137693238) (lf 1777753) (lf 1777753)) (node (lf 68727329169461) (lf 738667308461096972) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1225023080250851336) (lf 123151745450051) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1007679) (lf 9372080983420424912926) (lf 1007679) (lf 1007679)) (node (lf 15101321431) (lf 9371954913417183887446) (lf 15101321431) (lf 15101321431)) (node (lf 3260675) (lf 10066788374) (lf 3260675) (lf 3260675))) (node (node (lf 1286173) (lf 810742494416699408) (lf 1286173) (lf 1286173)) (node (lf 48933703852103) (lf 9371729710346070769708) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986815079) (lf 1130538756467507222) (lf 7986815079) (lf 7986815079)) (node (lf 3293509) (lf 127556637229126) (lf 3293509) (lf 3293509)))) (node (node (node (lf 872488965) (lf 3441023) (lf 872488965) (lf 872488965)) (node (lf 128104447402149) (lf 6641611578635998052380) (lf 128104447402149) (lf 128104447402149)) (node (lf 62127843418129) (lf 9298239972726016966702) (lf 62127843418129) (lf 62127843418129)) (node (lf 9298226494919463764140) (lf 78074452492296) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 13624270987) (lf 1080958476085461027) (lf 13624270987) (lf 13624270987)) (node (lf 1482805) (lf 6715398556030482104350) (lf 1482805) (lf 1482805)) (node (lf 1007709) (lf 9298077857433082495048) (lf 1007709) (lf 1007709)) (node (lf 140204310421719) (lf 82472901722126) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 5704687637) (lf 1080987066810892384) (lf 5704687637) (lf 5704687637)) (node (lf 4228309039) (lf 7379508369780556333096) (lf 4228309039) (lf 4228309039)) (node (lf 1843423) (lf 747682759421771784) (lf 1843423) (lf 1843423)) (node (lf 3293455) (lf 8560036937906308562980) (lf 3293455) (lf 3293455))) (node (node (lf 10671546511) (lf 900818886352863248) (lf 10671546511) (lf 10671546511)) (node (lf 99135164195684672269221896) (lf 7527172396562072010796) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577781959) (lf 137999849816102) (lf 16577781959) (lf 16577781959)) (node (lf 3539277) (lf 135255903092846) (lf 3539277) (lf 3539277)))) (node (node (node (lf 11074183301) (lf 131948912074768) (lf 11074183301) (lf 11074183301)) (node (lf 8633859947400709554314) (lf 9297978754052024352796) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16309182611) (lf 112162266251316) (lf 16309182611) (lf 16309182611)) (node (lf 16040943791) (lf 91268592222216) (lf 16040943791) (lf 16040943791))) (node (node (lf 112710479093893) (lf 107214463991860) (lf 112710479093893) (lf 112710479093893)) (node (lf 1499191) (lf 100066161770526) (lf 1499191) (lf 1499191)) (node (lf 1826971) (lf 13690896460) (lf 1826971) (lf 1826971)) (node (lf 2089211) (lf 675621313334919188) (lf 2089211) (lf 2089211))) (node (node (lf 118209782145171) (lf 1144052852273938467) (lf 118209782145171) (lf 118209782145171)) (node (lf 97926681115943860034904130) (lf 9298059825442386935848) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892515) (lf 1130494775330652172) (lf 1892515) (lf 1892515)) (node (lf 3440927) (lf 9076680879959936892964) (lf 3440927) (lf 3440927))) (node (node (lf 1466531) (lf 963880277192015888) (lf 1466531) (lf 1466531)) (node (lf 1044953874296242312) (lf 117659287601196) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 132506789388457) (lf 1269840) (lf 132506789388457) (lf 132506789388457)) (node (lf 3490139) (lf 1062957271447371844) (lf 3490139) (lf 3490139)))) (node (node (node (lf 10134560903) (lf 1008895937198424092) (lf 10134560903) (lf 10134560903)) (node (lf 95119165653132) (lf 1134992876326518812) (lf 95119165653132) (lf 95119165653132)) (node (lf 119311441748119) (lf 9298239976024551850036) (lf 119311441748119) (lf 119311441748119)) (node (lf 16175194349) (lf 7969876220142187741192) (lf 16175194349) (lf 16175194349))) (node (node (lf 9961448981879765196806) (lf 109964249694280) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 100617260679318) (lf 1134993975838146590) (lf 100617260679318) (lf 100617260679318)) (node (lf 6241755165) (lf 14362001492) (lf 6241755165) (lf 6241755165)) (node (lf 14093884496544902398014) (lf 1062930883168108564) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 5973155863) (lf 810734797835190288) (lf 5973155863) (lf 5973155863)) (node (lf 12027736542807803314182) (lf 9371909852132142661672) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852564549) (lf 1130511268542185492) (lf 7852564549) (lf 7852564549)) (node (lf 3457327) (lf 13153894456) (lf 3457327) (lf 3457327))) (node (node (lf 8412490009117514285188) (lf 15033171984) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 100344237589254090412032012) (lf 8264952088618760306734) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9224444023324234301610) (lf 118757658394680) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3228009)))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 8855193845887406506012) (lf 1384489) (lf 1384489)) (node (lf 16040845455) (lf 1135002771931168814) (lf 16040845455) (lf 16040845455)) (node (lf 132507057823917) (lf 1130533262130511942) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 92368171745412) (lf 774711505823563816) (lf 92368171745412) (lf 92368171745412)) (node (lf 130853629116558) (lf 9371702681051725103134) (lf 130853629116558) (lf 130853629116558)) (node (lf 6510288983) (lf 8855446061760190873654) (lf 6510288983) (lf 6510288983)) (node (lf 139104664461493) (lf 8560027917512914272268) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3422724115) (lf 1335380) (lf 3422724115) (lf 3422724115)) (node (lf 1466523) (lf 774711500521963560) (lf 1466523) (lf 1466523)) (node (lf 17114587351) (lf 138552827412566) (lf 17114587351) (lf 17114587351)) (node (lf 3416479) (lf 129752439291926) (lf 3416479) (lf 3416479))) (node (node (lf 10478164998020038606860) (lf 1080958476085461008) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 48933166964745) (lf 8264952087519248678956) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449927751) (lf 137999715598372) (lf 7449927751) (lf 7449927751)) (node (lf 3227975) (lf 15838576720) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483134469) (lf 107212987154448) (lf 2483134469) (lf 2483134469)) (node (lf 127554691580068) (lf 8264925057125391384604) (lf 127554691580068) (lf 127554691580068)) (node (lf 62128917192721) (lf 9372080992216517935150) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856897071) (lf 666607517010395144) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 15944059559947) (lf 1144008871808172067) (lf 15944059559947) (lf 15944059559947)) (node (lf 64324987297813) (lf 8264925058224903012382) (lf 64324987297813) (lf 64324987297813)) (node (lf 1007711) (lf 1135017065582329928) (lf 1007711) (lf 1007711)) (node (lf 140204310323383) (lf 8560027918612425900046) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 810733704834072708) (lf 1144037463741677664) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8523341871) (lf 8264952085320225423400) (lf 8523341871) (lf 8523341871)) (node (lf 843877) (lf 85221278416904) (lf 843877) (lf 843877)) (node (lf 3490065) (lf 11006509092) (lf 3490065) (lf 3490065))) (node (node (lf 1302685) (lf 12080021520) (lf 1302685) (lf 1302685)) (node (lf 128107668906183) (lf 8265060173910305767468) (lf 128107668906183) (lf 128107668906183)) (node (lf 1908841) (lf 1130533259983028262) (lf 1908841) (lf 1908841)) (node (lf 3260753) (lf 127550328799288) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1105927) (lf 138546787147792) (lf 1105927) (lf 1105927)) (node (lf 33538124849165) (lf 9371846795140289593372) (lf 33538124849165) (lf 33538124849165)) (node (lf 64327403610133) (lf 1080962874132299828) (lf 64327403610133) (lf 64327403610133)) (node (lf 17114718383) (lf 107761266884616) (lf 17114718383) (lf 17114718383))) (node (node (lf 918820095354028164) (lf 1135006070465912884) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 65424767508503) (lf 109961766567966) (lf 65424767508503) (lf 65424767508503)) (node (lf 2056395) (lf 117661435084876) (lf 2056395) (lf 2056395)) (node (lf 14020088513050675347548) (lf 7231862348601457147924) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 118209782145159) (lf 774704900767711248) (lf 118209782145159) (lf 118209782145159)) (node (lf 97926681115943859833552900) (lf 8855355982071061905448) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990851) (lf 882790748511567884) (lf 1990851) (lf 1990851)) (node (lf 3195173) (lf 9076770951952484466724) (lf 3195173) (lf 3195173))) (node (node (lf 88255274378863047984037892) (lf 1135017065582231568) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15772262603) (lf 123156845821996) (lf 15772262603) (lf 15772262603)) (node (lf 1080992019110461608) (lf 15570526312) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3408225) (lf 1044943972181082182) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11208351879) (lf 13087506460) (lf 11208351879) (lf 11208351879)) (node (lf 129753983254668) (lf 117658213859356) (lf 129753983254668) (lf 129753983254668)) (node (lf 135804250415255) (lf 7527172402059630149686) (lf 135804250415255) (lf 135804250415255)) (node (lf 1990771) (lf 8560181037701221892104) (lf 1990771) (lf 1990771))) (node (node (lf 96217938911367) (lf 13423108168) (lf 96217938911367) (lf 96217938911367)) (node (lf 1107986125593821334) (lf 117658348077086) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101304989) (lf 15033172052) (lf 15101304989) (lf 15101304989)) (node (lf 17114783967) (lf 891794095449096212) (lf 17114783967) (lf 17114783967))) (node (node (lf 5973155849) (lf 1080950779503951888) (lf 5973155849) (lf 5973155849)) (node (lf 15503794375) (lf 131952670539816) (lf 15503794375) (lf 15503794375)) (node (lf 16443580645) (lf 1130538756333289492) (lf 16443580645) (lf 16443580645)) (node (lf 3359031) (lf 15570108472) (lf 3359031) (lf 3359031))) (node (node (lf 30239724216359) (lf 16912449552) (lf 30239724216359) (lf 30239724216359)) (node (lf 130306960629957) (lf 7527091332868290822190) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930637) (lf 138005084799032) (lf 68727060930637) (lf 68727060930637)) (lf 3195245)))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 1597575) (lf 1597575)) (node (lf 31338833174537) (lf 6420241642551826022428) (lf 31338833174537) (lf 31338833174537)) (node (lf 130856783528078) (lf 117659421818926) (lf 130856783528078) (lf 130856783528078)) (node (lf 139104127590605) (lf 138003205521488) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 109962438189190) (lf 1008898686447255592) (lf 109962438189190) (lf 109962438189190)) (node (lf 92487031301390908245950482) (lf 774706002963824670) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6510288969) (lf 131953610063926) (lf 6510288969) (lf 6510288969)) (node (lf 134706416615604) (lf 9395896332) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 12013723795) (lf 138551552344148) (lf 12013723795) (lf 12013723795)) (node (lf 2056347) (lf 6715398561528040243240) (lf 2056347) (lf 2056347)) (node (lf 17114587295) (lf 9372026976508780085344) (lf 17114587295) (lf 17114587295)) (node (lf 3178761) (lf 972859988790149142) (lf 3178761) (lf 3178761))) (node (node (lf 14832345229) (lf 819750793317302288) (lf 14832345229) (lf 14832345229)) (node (lf 44535120437257) (lf 9371756731943835041836) (lf 44535120437257) (lf 44535120437257)) (node (lf 6912794663) (lf 1130512369127571492) (lf 6912794663) (lf 6912794663)) (node (lf 3457353) (lf 129756868477016) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4630814725) (lf 109955995164688) (lf 4630814725) (lf 4630814725)) (node (lf 127554691563656) (lf 9371729701549977747484) (lf 127554691563656) (lf 127554691563656)) (node (lf 12396716473473078722576) (lf 9371765743541136310324) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 13503521126143666995246) (lf 6124994647185017716744) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 42334217707533) (lf 107214061338670) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702322573477) (lf 6715425577628246376478) (lf 134702322573477) (lf 134702322573477)) (node (lf 1827037) (lf 9298167929425630068808) (lf 1827037) (lf 1827037)) (node (lf 1144050111280365750) (lf 118756785979406) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 98966516703364) (lf 1135039060579942512) (lf 98966516703364) (lf 98966516703364)) (node (lf 614467) (lf 8264961092519480180776) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 1130512367248523272) (lf 1892581) (lf 1892581)) (node (lf 3375389) (lf 130852890460196) (lf 3375389) (lf 3375389))) (node (node (lf 15033680028) (lf 918834384642424848) (lf 15033680028) (lf 15033680028)) (node (lf 119310502109321) (lf 963864884029325356) (lf 119310502109321) (lf 119310502109321)) (node (lf 108807456308923179341512744) (lf 458779) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3424597) (lf 1062977062656868408) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4764803079) (lf 878288799225069596) (lf 4764803079) (lf 4764803079)) (node (lf 11068532857727317475340) (lf 8855355975473992138780) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 102762974726248130400632852) (lf 8265105214304626065460) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856946257) (lf 127552476479496) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 918828892453707908) (lf 918834384642424867) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 65424633159703) (lf 8265060166213724373022) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510321749) (lf 9298167931624653324364) (lf 6510321749) (lf 6510321749)) (node (lf 114852565098911132447113276) (lf 9076536755975767752724) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 963870385950048390) (lf 85767544340496) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1026932878649893058) (lf 1008898681950863400) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1876069) (lf 10403037198) (lf 1876069) (lf 1876069)) (node (lf 3162407) (lf 107763280150566) (lf 3162407) (lf 3162407))) (node (node (lf 125905692598437) (lf 13690830864) (lf 125905692598437) (lf 125905692598437)) (node (lf 15772246155) (lf 9298239971626505338924) (lf 15772246155) (lf 15772246155)) (node (lf 1080992018976014504) (lf 15973179502) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3514795) (lf 1108004263508508752) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13356032135) (lf 878297595452440606) (lf 13356032135) (lf 13356032135)) (node (lf 11142112669538808283150) (lf 9298167905236374257692) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 135804653068439) (lf 8265060179407863906358) (lf 135804653068439) (lf 135804653068439)) (node (lf 16443662515) (lf 8781623031379431981064) (lf 16443662515) (lf 16443662515))) (node (node (lf 783713206178758790) (lf 112155823800387) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3825639465) (lf 123155906297886) (lf 3825639465) (lf 3825639465)) (node (lf 1135030266232406172) (lf 1135039055815114836) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 2089185) (lf 7231862349700968775702) (lf 2089185) (lf 2089185))) (node (node (lf 1261056277933637640) (lf 774711497837576208) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 15503909063) (lf 139649252048936) (lf 15503909063) (lf 15503909063)) (node (lf 15906676933) (lf 16845553686) (lf 15906676933) (lf 15906676933)) (node (lf 3391803) (lf 16509747256) (lf 3391803) (lf 3391803))) (node (node (lf 96218610196615) (lf 7379409283991684235292) (lf 96218610196615) (lf 96218610196615)) (node (lf 1062970472097464516) (lf 100067235512366) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68726792233005) (lf 107762542051396) (lf 68726792233005) (lf 68726792233005)) (lf 3285391))))) (node (node (node (node (node (lf 90119) (lf 3482023) (lf 90119) (lf 90119)) (node (lf 127005875364007) (lf 6346436651858344083484) (lf 127005875364007) (lf 127005875364007)) (node (lf 1062970472097415308) (lf 8265060175009817395246) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507057873101) (lf 1130531062973005892) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 2751602697) (lf 1008913529518686238) (lf 2751602697) (lf 2751602697)) (node (lf 96218744414351) (lf 139648446742556) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076770979996205891734) (lf 12214501430) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007157) (lf 8707538819708075819020) (lf 2007157) (lf 2007157))) (node (node (lf 1224988445433233416) (lf 1135019269370642508) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1007677) (lf 9372026940224896368670) (lf 1007677) (lf 1007677)) (node (lf 8523604055) (lf 8855446079352376918102) (lf 8523604055) (lf 8523604055)) (node (lf 3195139) (lf 91269531746326) (lf 3195139) (lf 3195139))) (node (node (lf 1302683) (lf 11274616848) (lf 1302683) (lf 1302683)) (node (lf 48933166964805) (lf 8855220876281263800364) (lf 48933166964805) (lf 48933166964805)) (node (lf 9003074085041038983332) (lf 1130522263792844822) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3178821) (lf 130855037943876) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597587) (lf 3359103) (lf 1597587) (lf 1597587)) (node (lf 57727112224777) (lf 94568469331996) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535388905489) (lf 9298167915131978907694) (lf 44535388905489) (lf 44535388905489)) (node (lf 9298240007368016167084) (lf 1130538762775740532) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11476770955) (lf 918828892922937388) (lf 11476770955) (lf 11476770955)) (node (lf 16308953267) (lf 9297933719155262193694) (lf 16308953267) (lf 16308953267)) (node (lf 15034163400) (lf 918844280784126024) (lf 15034163400) (lf 15034163400)) (node (lf 69826975162455) (lf 1062926485121597452) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1946329107) (lf 1135024762163740739) (lf 1946329107) (lf 1946329107)) (node (lf 4094009373) (lf 9297942731852075089960) (lf 4094009373) (lf 4094009373)) (node (lf 1585320401457348688) (lf 139654083887216) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3162383) (lf 91270471270436) (lf 3162383) (lf 3162383))) (node (node (lf 10551960965571011592206) (lf 1135002771930857488) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 48933703852041) (lf 100067101294636) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577847527) (lf 1130538757407031332) (lf 16577847527) (lf 16577847527)) (node (lf 3391821) (lf 130857453863016) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10000375941) (lf 117660831105040) (lf 10000375941) (lf 10000375941)) (node (lf 15772000427) (lf 7527091322972686172188) (lf 15772000427) (lf 15772000427)) (node (lf 102158438002440724053245970) (lf 9298059832039456702516) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17114734831) (lf 7969669054559328321544) (lf 17114734831) (lf 17114734831))) (node (node (lf 112710479093899) (lf 918841538447507508) (lf 112710479093899) (lf 112710479093899)) (node (lf 134152566751380) (lf 9371756724247253647390) (lf 134152566751380) (lf 134152566751380)) (node (lf 1827027) (lf 9372081006510169096264) (lf 1827027) (lf 1827027)) (node (lf 1024123) (lf 135249460641806) (lf 1024123) (lf 1024123))) (node (node (lf 47832447049751) (lf 16913031292) (lf 47832447049751) (lf 47832447049751)) (node (lf 1728707) (lf 7896107275837910876200) (lf 1728707) (lf 1728707)) (node (lf 1925351) (lf 1130531058946473992) (lf 1925351) (lf 1925351)) (node (lf 3522845) (lf 7305793448880598712356) (lf 3522845) (lf 3522845))) (node (node (lf 1351843) (lf 1144014369366392848) (lf 1351843) (lf 1351843)) (node (lf 1044945627757707400) (lf 1144008871808499756) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132506789404841) (lf 16845930564) (lf 132506789404841) (lf 132506789404841)) (node (lf 3359067) (lf 8560181070686570725444) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4764917767) (lf 900827138327379996) (lf 4764917767) (lf 4764917767)) (node (lf 130303739125925) (lf 1008892084881096732) (lf 130303739125925) (lf 130303739125925)) (node (lf 103367511432038939215151174) (lf 9298167918430513791028) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1657386792662138960) (lf 1071931485487300616) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 9961376916589078724614) (lf 1144014369366499382) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 135801968418983) (lf 1008893184392724510) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389369941) (lf 138552156323916) (lf 8389369941) (lf 8389369941)) (node (lf 2089087) (lf 118757188632596) (lf 2089087) (lf 2089087))) (node (node (lf 5972877333) (lf 756691601501437968) (lf 5972877333) (lf 5972877333)) (node (lf 1630279) (lf 8265105207707556298792) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 16845537300) (lf 7852630117) (lf 7852630117)) (node (lf 3391789) (lf 135251071254566) (lf 3391789) (lf 3391789))) (node (node (lf 125906229502117) (lf 138546787287056) (lf 125906229502117) (lf 125906229502117)) (node (lf 59928820162573) (lf 6715425586424339398702) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726059) (lf 16846340214) (lf 15906726059) (lf 15906726059)) (lf 3309923)))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 1138821) (lf 1138821)) (node (lf 8486285992611741450374) (lf 756690504942682140) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16040845511) (lf 1008901980485746734) (lf 16040845511) (lf 16040845511)) (node (lf 130307900154029) (lf 138001997496390) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 79791760605864921497911300) (lf 13087522846) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 96218677297294) (lf 8264898036627138740254) (lf 96218677297294) (lf 96218677297294)) (node (lf 53332287348821) (lf 8855401025763917086774) (lf 53332287348821) (lf 53332287348821)) (node (lf 13724936101522781798452) (lf 7231862344203410636812) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1225023080250834952) (lf 123158389325908) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 417835) (lf 6641602578033813061672) (lf 417835) (lf 417835)) (node (lf 1843423) (lf 131955757547606) (lf 1843423) (lf 1843423)) (node (lf 3318163) (lf 108861718052886) (lf 3318163) (lf 3318163))) (node (node (lf 10478020865789331144716) (lf 819749693805658128) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 57729796874311) (lf 7527082324569524437036) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274567) (lf 1130494776941264932) (lf 7047274567) (lf 7047274567)) (node (lf 3342661) (lf 130855172161606) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2483101701) (lf 3473791) (lf 2483101701) (lf 2483101701)) (node (lf 128104447402121) (lf 6715398554930970476572) (lf 128104447402121) (lf 128104447402121)) (node (lf 62128917192777) (lf 9372026949020989390894) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298240007367613317292) (lf 639585917635510280) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 13624500363) (lf 1080971124496269356) (lf 13624500363) (lf 13624500363)) (node (lf 31339638464533) (lf 7527055295275178770462) (lf 31339638464533) (lf 31339638464533)) (node (lf 761883) (lf 9371864833728054919240) (lf 761883) (lf 761883)) (node (lf 140204310421687) (lf 6125057700878335901710) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 46732801187861) (lf 1080987068958376032) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228309023) (lf 7527082322370501181480) (lf 4228309023) (lf 4228309023)) (node (lf 15101305049) (lf 1130494775062216712) (lf 15101305049) (lf 15101305049)) (node (lf 3375377) (lf 11006312484) (lf 3375377) (lf 3375377))) (node (node (lf 14966579351) (lf 918833285130780688) (lf 14966579351) (lf 14966579351)) (node (lf 119310502125765) (lf 109962706092076) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577781927) (lf 1130511269750145062) (lf 16577781927) (lf 16577781927)) (node (lf 3178833) (lf 972885277557686328) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221666949) (lf 131954482479120) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 7527172387765978988572) (lf 1417261) (lf 1417261)) (node (lf 1089988771729391762) (lf 9298077846437966217268) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 17114718439) (lf 747672308692598792) (lf 17114718439) (lf 17114718439))) (node (node (lf 112711552835717) (lf 1008905279020490804) (lf 112711552835717) (lf 112711552835717)) (node (lf 31339772796967) (lf 9371765731446508404766) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728715) (lf 1135019264605585484) (lf 1728715) (lf 1728715)) (node (lf 2056435) (lf 7969669061156398088212) (lf 2056435) (lf 2056435))) (node (node (lf 100615985488007) (lf 1144052852273938499) (lf 100615985488007) (lf 100615985488007)) (node (lf 97926090784102505085681668) (lf 9371846801737359360040) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990891) (lf 10403020812) (lf 1990891) (lf 1990891)) (node (lf 3473695) (lf 7969885242734605287460) (lf 3473695) (lf 3473695))) (node (node (lf 1351717) (lf 1008916274136809488) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 9298122878036193493036) (lf 1663051) (lf 1663051)) (node (lf 128108474212521) (lf 2056272) (lf 128108474212521) (lf 128108474212521)) (node (lf 3539291) (lf 8560262135479863541828) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11208302727) (lf 1008913529384468508) (lf 11208302727) (lf 11208302727)) (node (lf 129753983303844) (lf 1144000075715477532) (lf 129753983303844) (lf 129753983303844)) (node (lf 122610110881943) (lf 9372026952319524274228) (lf 122610110881943) (lf 122610110881943)) (node (lf 16175194345) (lf 8560172030501967134728) (lf 16175194345) (lf 16175194345))) (node (node (lf 96217938911371) (lf 963880284506996808) (lf 96217938911371) (lf 96217938911371)) (node (lf 135252212596902) (lf 1144001175227105310) (lf 135252212596902) (lf 135252212596902)) (node (lf 8389369885) (lf 1135024762163740756) (lf 8389369885) (lf 8389369885)) (node (lf 14093884496544365527102) (lf 1071938082557067284) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 3825377289) (lf 819741997224149008) (lf 3825377289) (lf 3825377289)) (node (lf 98531217821732469624815622) (lf 123156577386536) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564517) (lf 1130512368053829652) (lf 7852564517) (lf 7852564517)) (node (lf 3506479) (lf 13288128568) (lf 3506479) (lf 3506479))) (node (node (lf 8412526037914533249156) (lf 16107044880) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 100344827939109294114947084) (lf 98967723868206) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 138003205521464) (lf 1941613) (lf 1941613)) (lf 3260777)))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 1138823) (lf 1138823)) (node (lf 31338833174565) (lf 92369446043676) (lf 31338833174565) (lf 31338833174565)) (node (lf 130856783528134) (lf 1144009971320127534) (lf 130856783528134) (lf 130856783528134)) (node (lf 139104396091597) (lf 1130537660177088582) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 109960357789828) (lf 900812295390167080) (lf 109960357789828) (lf 109960357789828)) (node (lf 1071952929991475342) (lf 6420241643651337650206) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53332287332425) (lf 123157516910646) (lf 53332287332425) (lf 53332287332425)) (node (lf 138554908754148) (lf 9076536751577721241612) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10134659219) (lf 688195) (lf 10134659219) (lf 10134659219)) (node (lf 2056371) (lf 8264916056523206393896) (lf 2056371) (lf 2056371)) (node (lf 14967038111) (lf 139652339056726) (lf 14967038111) (lf 14967038111)) (node (lf 3482023) (lf 130851950936086) (lf 3482023) (lf 3482023))) (node (node (lf 85837127663780156267462668) (lf 11543085072) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 57729259986953) (lf 8855247897879028072492) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927719) (lf 882795697320525860) (lf 7449927719) (lf 7449927719)) (node (lf 3260743) (lf 15972810832) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630618117) (lf 92369915805712) (lf 4630618117) (lf 4630618117)) (node (lf 1044928033423917192) (lf 8855220867485170778140) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12396716473473078755400) (lf 7379517383576880857140) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 69826572574767) (lf 7969660047360073564168) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 15944059559941) (lf 1144021519279570988) (lf 15944059559941) (lf 15944059559941)) (node (lf 93089501971846011145191444) (lf 8855220868584682405918) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 778267) (lf 1144024264971288648) (lf 778267) (lf 778267)) (node (lf 140204310192311) (lf 91268994875406) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 85771907383428) (lf 16107044931) (lf 85771907383428) (lf 85771907383428)) (node (lf 8523341855) (lf 98967321215016) (lf 8523341855) (lf 8523341855)) (node (lf 876645) (lf 137997836550152) (lf 876645) (lf 876645)) (node (lf 3522833) (lf 118758262374436) (lf 3522833) (lf 3522833))) (node (node (lf 15100797085) (lf 1135006070465789968) (lf 15100797085) (lf 15100797085)) (node (lf 119310502125705) (lf 112161729380396) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129453998121) (lf 1130534359494672422) (lf 62129453998121) (lf 62129453998121)) (node (lf 3162451) (lf 129749620490296) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1006706695) (lf 138551552344080) (lf 1006706695) (lf 1006706695)) (node (lf 59926403915789) (lf 918820091528314908) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327135043605) (lf 12080283700) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372026984762366017710) (lf 108860778528776) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 918828891447050372) (lf 1144013269854871604) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 30239992635415) (lf 9298059819944828796958) (lf 30239992635415) (lf 30239992635415)) (node (lf 1663131) (lf 9298122895628379537484) (lf 1663131) (lf 1663131)) (node (lf 14020088513050675347516) (lf 7305649324896429572116) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 819742003734659206) (lf 783712100156669968) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 125907840344261) (lf 112161460944936) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990819) (lf 1130511268005314572) (lf 1990819) (lf 1990819)) (node (lf 3227941) (lf 9003056033251550101540) (lf 3227941) (lf 3227941))) (node (node (lf 88255274414891845003001860) (lf 1144024264971190288) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13758980235) (lf 9298167914032467279916) (lf 13758980235) (lf 13758980235)) (node (lf 8855486620552901755048) (lf 16846225512) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3440993) (lf 1062958370958999622) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13355835527) (lf 1135014318951071772) (lf 13355835527) (lf 13355835527)) (node (lf 1433647) (lf 9371909845535072895004) (lf 1433647) (lf 1433647)) (node (lf 135804116164807) (lf 900819986669961270) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986913395) (lf 972852292208951304) (lf 7986913395) (lf 7986913395))) (node (node (lf 10671480967) (lf 13423370312) (lf 10671480967) (lf 10671480967)) (node (lf 31339772813353) (lf 9298122870339612098590) (lf 31339772813353) (lf 31339772813353)) (node (lf 16980353229) (lf 1135030259721961556) (lf 16980353229) (lf 16980353229)) (node (lf 1148555360443678942) (lf 8781623037976501747732) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1261038683465875464) (lf 10603446288) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 13490512007) (lf 9298239969427482083368) (lf 13490512007) (lf 13490512007)) (node (lf 15638241477) (lf 1130493676490096662) (lf 15638241477) (lf 15638241477)) (node (lf 3424567) (lf 15838576696) (lf 3424567) (lf 3424567))) (node (node (lf 88859811084653856798556166) (lf 17046683664) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121509793800333) (lf 819750795330633774) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727060930605) (lf 138005219033144) (lf 68727060930605) (lf 68727060930605)) (lf 3244397)))) (node (node (node (node (lf 1204363) (lf 3441021) (lf 1204363) (lf 1204363)) (node (lf 57728185999399) (lf 7379472334386467536924) (lf 57728185999399) (lf 57728185999399)) (node (lf 130856783495310) (lf 9298122879135705120814) (lf 130856783495310) (lf 130856783495310)) (node (lf 139104127590573) (lf 127553751547984) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 109962438189188) (lf 1008913530189774888) (lf 109962438189188) (lf 109962438189188)) (node (lf 12282405043) (lf 7895981169550786134046) (lf 12282405043) (lf 12282405043)) (node (lf 12691792317210438565960) (lf 9372026953419035902006) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1135041812513980596) (lf 118756651761676) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14161207443) (lf 139646433132611) (lf 14161207443) (lf 14161207443)) (node (lf 137450900242586) (lf 7379481348182792060968) (lf 137450900242586) (lf 137450900242586)) (node (lf 1843297) (lf 138553498501216) (lf 1843297) (lf 1843297)) (node (lf 3211529) (lf 1062931982679736342) (lf 3211529) (lf 3211529))) (node (node (lf 121506572181645) (lf 95663149137936) (lf 121506572181645) (lf 121506572181645)) (node (lf 57730333745221) (lf 7379517379178834346028) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040927463) (lf 1130522264732368932) (lf 16040927463) (lf 16040927463)) (node (lf 3162443) (lf 130856380121176) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9463472261) (lf 109964249595920) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 8264952078723155656732) (lf 1400875) (lf 1400875)) (node (lf 101553901350691461164236816) (lf 900818887158333492) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175194347) (lf 82472499068936) (lf 16175194347) (lf 16175194347))) (node (node (lf 42334217805837) (lf 1008913530592428078) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702322573461) (lf 7379508364282998194206) (lf 134702322573461) (lf 134702322573461)) (node (lf 1810643) (lf 131954818023496) (lf 1810643) (lf 1810643)) (node (lf 1144050111280234678) (lf 127552879132686) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1237015) (lf 1144046255204073539) (lf 1237015) (lf 1237015)) (node (lf 680003) (lf 100066832859176) (lf 680003) (lf 680003)) (node (lf 1925349) (lf 85221278613512) (lf 1925349) (lf 1925349)) (node (lf 3391773) (lf 134151425392676) (lf 3391773) (lf 3391773))) (node (node (lf 303139) (lf 100061195714576) (lf 303139) (lf 303139)) (node (lf 128106595131529) (lf 1008900880974118956) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282128667113555558440) (lf 1269816) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3359063) (lf 1071984262045827128) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1543626759) (lf 756694358065217564) (lf 1543626759) (lf 1543626759)) (node (lf 11068532865973856059404) (lf 112160655638556) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1761367) (lf 8855401024664405458996) (lf 1761367) (lf 1761367)) (node (lf 62129856913489) (lf 130851011411976) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1171471) (lf 100061195821110) (lf 1171471) (lf 1171471)) (node (lf 93694038668630720082395158) (lf 8855355976573503766558) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510321741) (lf 9371954907919625748556) (lf 6510321741) (lf 6510321741)) (node (lf 16980549869) (lf 91269397528596) (lf 16980549869) (lf 16980549869))) (node (node (lf 963870386419851398) (lf 1080949679992307728) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 918844288368394372) (lf 1080956277062533160) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7315726437) (lf 16845488142) (lf 7315726437) (lf 7315726437)) (node (lf 3227943) (lf 11140726822) (lf 3227943) (lf 3227943))) (node (node (lf 99517145063557) (lf 1135019264605519888) (lf 99517145063557) (lf 99517145063557)) (node (lf 1679437) (lf 9372026947921477763116) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 16846274670) (lf 7449976939) (lf 7449976939)) (node (lf 3539297) (lf 1062977062656868432) (lf 3539297) (lf 3539297)))) (node (node (node (lf 7305658333200028598407) (lf 878301993499017246) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11142328850567594852390) (lf 9371954881531346681884) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 135804116066455) (lf 8855355989767643299894) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880275) (lf 78074720927756) (lf 16577880275) (lf 16577880275))) (node (node (lf 9346855575561) (lf 112163272949836) (lf 9346855575561) (lf 9346855575561)) (node (lf 1405154423445291048) (lf 9298167906335885885470) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1826911) (lf 1144046255204073556) (lf 1826911) (lf 1826911)) (node (lf 2072817) (lf 7305649325995941199894) (lf 2072817) (lf 2072817))) (node (node (lf 1261056277933621256) (lf 900812289282998288) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 14430036103) (lf 9372080988917983051816) (lf 14430036103) (lf 14430036103)) (node (lf 15906676901) (lf 85222217941014) (lf 15906676901) (lf 15906676901)) (node (lf 3506491) (lf 108864805060676) (lf 3506491) (lf 3506491))) (node (node (lf 127005338443943) (lf 7526983236581629083676) (lf 127005338443943) (lf 127005338443943)) (node (lf 990904631520952460) (lf 9297978763947629002798) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 110016824881924623630630988) (lf 138001863278660) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3309935))))) (node (node (node (node (node (lf 548871) (lf 3277173) (lf 548871) (lf 548871)) (node (lf 127005338427527) (lf 6641584557038233780252) (lf 127005338427527) (lf 127005338427527)) (node (lf 16040681671) (lf 112161863598126) (lf 16040681671) (lf 16040681671)) (node (lf 132507057873069) (lf 1130537660042870852) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 4899086345) (lf 1080971123556745246) (lf 4899086345) (lf 4899086345)) (node (lf 131403384971431) (lf 9372080982320913285148) (lf 131403384971431) (lf 131403384971431)) (node (lf 9076798002144061472918) (lf 1135007169977679926) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727329415253) (lf 6125057699778824273932) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10035389073414974177288) (lf 1144026468625399884) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 516147) (lf 138549069316126) (lf 516147) (lf 516147)) (node (lf 6376054815) (lf 123159664394326) (lf 6376054815) (lf 6376054815)) (node (lf 3219847) (lf 7305658333195195957270) (lf 3219847) (lf 3219847))) (node (node (lf 1269907) (lf 1134999473395925008) (lf 1269907) (lf 1269907)) (node (lf 57729259987013) (lf 95669054717996) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 1130537656955863062) (lf 1892455) (lf 1892455)) (node (lf 3195205) (lf 13288210502) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728185999369) (lf 9297933718055750565916) (lf 57728185999369) (lf 57728185999369)) (node (lf 62128917192781) (lf 9371954891426951331886) (lf 62128917192781) (lf 62128917192781)) (node (lf 8855504637150434525356) (lf 76974940848136) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 13624254603) (lf 918841537910636588) (lf 13624254603) (lf 13624254603)) (node (lf 16308920467) (lf 9371720695450234617886) (lf 16308920467) (lf 16308920467)) (node (lf 778333) (lf 8855355999663247949896) (lf 778333) (lf 778333)) (node (lf 69826975031351) (lf 882782498147827724) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 3557007381) (lf 1135024766928781398) (lf 3557007381) (lf 3557007381)) (node (lf 8389107757) (lf 9371729708147047514152) (lf 8389107757) (lf 8389107757)) (node (lf 1585320401457315920) (lf 9372081028500401651824) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211535) (lf 747687701855387684) (lf 3211535) (lf 3211535))) (node (node (lf 10551960982613777399830) (lf 1144009971319816208) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 57729796874249) (lf 9297978762848117375020) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911047) (lf 11141341222) (lf 16040911047) (lf 16040911047)) (node (lf 3457357) (lf 130857722298476) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11074117765) (lf 123151745310736) (lf 11074117765) (lf 11074117765)) (node (lf 11745452171) (lf 819740899725983772) (lf 11745452171) (lf 11745452171)) (node (lf 16309215443) (lf 9371846808334429126708) (lf 16309215443) (lf 16309215443)) (node (lf 16175194287) (lf 8707538817509052563464) (lf 16175194287) (lf 16175194287))) (node (node (lf 112711552835723) (lf 98966985932852) (lf 112711552835723) (lf 112711552835723)) (node (lf 1098977826827436180) (lf 819741999237611550) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1827019) (lf 963882476215369804) (lf 1827019) (lf 1827019)) (node (lf 1040507) (lf 82473304375316) (lf 1040507) (lf 1040507))) (node (node (lf 100615985488019) (lf 17046683715) (lf 100615985488019) (lf 100615985488019)) (node (lf 1613893) (lf 8855337967672552390696) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 1130537656016338952) (lf 1990887) (lf 1990887)) (node (lf 3359007) (lf 7969876235535350530084) (lf 3359007) (lf 3359007))) (node (node (lf 1368227) (lf 918844280247222288) (lf 1368227) (lf 1368227)) (node (lf 8560262138234951729288) (lf 8265105209906579554348) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 128108608430249) (lf 13288824902) (lf 128108608430249) (lf 128108608430249)) (node (lf 3391835) (lf 972885277557784644) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4765048839) (lf 918841536836894748) (lf 4765048839) (lf 4765048839)) (node (lf 130303739125901) (lf 1080949679992766492) (lf 130303739125901) (lf 130303739125901)) (node (lf 103366625961301253300994070) (lf 9371954894725486215220) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1657386792527921232) (lf 7305793433487435923464) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 9961448974183116652550) (lf 918844288233209928) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 135801968418967) (lf 1080950779504394270) (lf 135801968418967) (lf 135801968418967)) (node (lf 6241820701) (lf 139651667968076) (lf 6241820701) (lf 6241820701)) (node (lf 14093884496544902529118) (lf 134150351650836) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 3825393673) (lf 774706000279355408) (lf 3825393673) (lf 3825393673)) (node (lf 12027736550504451858498) (lf 117659019165736) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7315693637) (lf 85222083723284) (lf 7315693637) (lf 7315693637)) (node (lf 3457325) (lf 891803991053746214) (lf 3457325) (lf 3457325))) (node (node (lf 6641602578041397330052) (lf 139646433132560) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 59928551661581) (lf 810743596075876398) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 138001863180344) (lf 16040943819) (lf 16040943819)) (lf 3178857)))) (node (node (node (node (lf 1204357) (lf 3277175) (lf 1204357) (lf 1204357)) (node (lf 8486322021408760414342) (lf 7895963154052764991516) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14966907023) (lf 1080959575597416494) (lf 14966907023) (lf 14966907023)) (node (lf 139104396091621) (lf 972886381565771846) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 110512261111943) (lf 1135014319085289502) (lf 110512261111943) (lf 110512261111943)) (node (lf 130853629149350) (lf 8855193846986918133790) (lf 130853629149350) (lf 130853629149350)) (node (lf 48934106603593) (lf 117659958689846) (lf 48934106603593) (lf 48934106603593)) (node (lf 13724904574675183108148) (lf 7305649320498383061004) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1204243) (lf 131948912214083) (lf 1204243) (lf 1204243)) (node (lf 94905178124558540946620442) (lf 7379472340983537303592) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 17114603743) (lf 9298239994716249522262) (lf 17114603743) (lf 17114603743)) (node (lf 3326211) (lf 118757322850326) (lf 3326211) (lf 3326211))) (node (node (lf 10478164980977407000588) (lf 918828887084204048) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 44535120453641) (lf 810742496564248620) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274535) (lf 11007123492) (lf 7047274535) (lf 7047274535)) (node (lf 3162439) (lf 14496235600) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630585349) (lf 3506559) (lf 4630585349) (lf 4630585349)) (node (lf 128104447385737) (lf 783712102706954268) (lf 128104447385737) (lf 128104447385737)) (node (lf 53331750363153) (lf 138550143057966) (lf 53331750363153) (lf 53331750363153)) (node (lf 1957999) (lf 5534689829625983565832) (lf 1957999) (lf 1957999))) (node (node (lf 7453250302387237781643) (lf 13087637548) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325255864357) (lf 783713202218582046) (lf 64325255864357) (lf 64325255864357)) (node (lf 778323) (lf 1080973869248577608) (lf 778323) (lf 778323)) (node (lf 135805995245751) (lf 90169483231246) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 99516339626131) (lf 15033172035) (lf 99516339626131) (lf 99516339626131)) (node (lf 8523341879) (lf 810740297540993064) (lf 8523341879) (lf 8523341879)) (node (lf 1843421) (lf 10402988040) (lf 1843421) (lf 1843421)) (node (lf 3408145) (lf 107763145932836) (lf 3408145) (lf 3408145))) (node (node (lf 14966579343) (lf 98961684070416) (lf 14966579343) (lf 14966579343)) (node (lf 128106595147973) (lf 9298059827641410191404) (lf 128106595147973) (lf 128106595147973)) (node (lf 15503777959) (lf 1130512369261789222) (lf 15503777959) (lf 15503777959)) (node (lf 3211601) (lf 972886377069330488) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13221798021) (lf 548880) (lf 13221798021) (lf 13221798021)) (node (lf 24741897609229) (lf 109961632350236) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327403610181) (lf 963869282075836468) (lf 64327403610181) (lf 64327403610181)) (node (lf 140203773452463) (lf 7305658325498614562824) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 112711552966797) (lf 1008913530995081268) (lf 112711552966797) (lf 112711552966797)) (node (lf 31339772698647) (lf 7527172388865490616350) (lf 31339772698647) (lf 31339772698647)) (node (lf 2056403) (lf 8265105227498765598796) (lf 2056403) (lf 2056403)) (node (lf 2056427) (lf 8707538824106122330132) (lf 2056427) (lf 2056427))) (node (node (lf 118208171532423) (lf 1144052856904466556) (lf 118208171532423) (lf 118208171532423)) (node (lf 97926681079912863791333380) (lf 918826688598081576) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925315) (lf 16845471756) (lf 1925315) (lf 1925315)) (node (lf 3490079) (lf 8560181053094384680996) (lf 3490079) (lf 3490079))) (node (node (lf 29140078370853) (lf 1080973869248479248) (lf 29140078370853) (lf 29140078370853)) (node (lf 12175328511995280900106) (lf 9371909854331165917228) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 132506789159081) (lf 14496784472) (lf 132506789159081) (lf 132506789159081)) (node (lf 3318163) (lf 9076770969544670511172) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355786375) (lf 1080971123422527516) (lf 13355786375) (lf 13355786375)) (node (lf 129753983303820) (lf 8265105201110486532124) (lf 129753983303820) (lf 129753983303820)) (node (lf 135804250415303) (lf 138550545711156) (lf 135804250415303) (lf 135804250415303)) (node (lf 16175177961) (lf 891787498379329544) (lf 16175177961) (lf 16175177961))) (node (node (lf 10671480971) (lf 1080973869248479299) (lf 10671480971) (lf 10671480971)) (node (lf 135252212596886) (lf 8265105202209998159902) (lf 135252212596886) (lf 135252212596886)) (node (lf 15101305037) (lf 1144031961552699476) (lf 15101305037) (lf 15101305037)) (node (lf 115457101795695841518534718) (lf 7969876226739257507860) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 5972860937) (lf 918821190502694928) (lf 5972860937) (lf 5972860937)) (node (lf 12027736550504384708614) (lf 9298167911833444024360) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 6778560549) (lf 1130522263658627092) (lf 6778560549) (lf 6778560549)) (node (lf 3277107) (lf 655416) (lf 3277107) (lf 3277107))) (node (node (lf 8412526040113556504708) (lf 1135039055815114768) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 130305886871749) (lf 9297969756748374245422) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930667) (lf 138004279394360) (lf 68727060930667) (lf 68727060930667)) (lf 3309929)))) (node (node (node (node (lf 1204359) (lf 3375485) (lf 1204359) (lf 1204359)) (node (lf 22542605918217) (lf 9297915703657241051164) (lf 22542605918217) (lf 22542605918217)) (node (lf 122059348295822) (lf 8265105211006091182126) (lf 122059348295822) (lf 122059348295822)) (node (lf 139104396091565) (lf 1130538759688732742) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 900812293645844612) (lf 918841537642201128) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1466419) (lf 6641602572536254922782) (lf 1466419) (lf 1466419)) (node (lf 6510288981) (lf 9298167919530025418806) (lf 6510288981) (lf 6510288981)) (node (lf 1135041812513980596) (lf 91268860657676) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12013707411) (lf 1597524) (lf 12013707411) (lf 12013707411)) (node (lf 1400987) (lf 94569274638376) (lf 1400987) (lf 1400987)) (node (lf 2089183) (lf 131956428636256) (lf 2089183) (lf 2089183)) (node (lf 3514795) (lf 135249997512726) (lf 3514795) (lf 3514795))) (node (node (lf 10537312397) (lf 1135001672419213328) (lf 10537312397) (lf 10537312397)) (node (lf 48933703852101) (lf 98967589650476) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986798663) (lf 1130511269615927332) (lf 7986798663) (lf 7986798663)) (node (lf 3293511) (lf 16375513168) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483200005) (lf 107213926793232) (lf 2483200005) (lf 2483200005)) (node (lf 1044928033423917192) (lf 95667980976156) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12396644407632368042000) (lf 100067638165556) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 69826438324271) (lf 8707529810309797806088) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 24740957921293) (lf 918841538044854318) (lf 24740957921293) (lf 24740957921293)) (node (lf 93091568025198314593337364) (lf 95668115193886) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 680011) (lf 117661166649416) (lf 680011) (lf 680011)) (node (lf 135805189939383) (lf 9529917454) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 98966516703378) (lf 16107724912) (lf 98966516703378) (lf 98966516703378)) (node (lf 565315) (lf 7379517376979811090472) (lf 565315) (lf 565315)) (node (lf 942181) (lf 882790748243132424) (lf 942181) (lf 942181)) (node (lf 3375385) (lf 127554355527716) (lf 3375385) (lf 3375385))) (node (node (lf 1843359) (lf 1144013269854748688) (lf 1843359) (lf 1843359)) (node (lf 128106595147913) (lf 9298077842039919706156) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282160193960349040712) (lf 1130537658029604902) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3375445) (lf 130849266335800) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1543577607) (lf 139646432993296) (lf 1543577607) (lf 1543577607)) (node (lf 11068316684945203691532) (lf 7896125283639350624284) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 102762974726248130400632900) (lf 1135006070466052148) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1974385) (lf 9127460872) (lf 1974385) (lf 1974385))) (node (node (lf 918828892453707914) (lf 900819991971561526) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 65424633258023) (lf 918821191039942686) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956932425629850) (lf 9371909871923351961676) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14020088513050675216444) (lf 8560027921910960783380) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 963857191810515078) (lf 810733698323546128) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 112713432342661) (lf 9298077839840896450600) (lf 112713432342661) (lf 112713432342661)) (node (lf 1597603) (lf 85221547048972) (lf 1597603) (lf 1597603)) (node (lf 3309861) (lf 9076870031144286797860) (lf 3309861) (lf 3309861))) (node (node (lf 99517413531813) (lf 112155823800336) (lf 99517413531813) (lf 99517413531813)) (node (lf 1925323) (lf 9371954890327439704108) (lf 1925323) (lf 1925323)) (node (lf 1049465172316979368) (lf 15838961772) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3473761) (lf 8560262136579375169606) (lf 3473761) (lf 3473761)))) (node (node (node (lf 11208417415) (lf 1144021518205829148) (lf 11208417415) (lf 11208417415)) (node (lf 25841409253391) (lf 8855446047466539712540) (lf 25841409253391) (lf 25841409253391)) (node (lf 118211661586583) (lf 109963377180726) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577896691) (lf 1044909887320621064) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222791) (lf 1135017070347386952) (lf 11745222791) (lf 11745222791)) (node (lf 3825655861) (lf 9371909846634584522782) (lf 3825655861) (lf 3825655861)) (node (lf 14832738461) (lf 1144037459110920276) (lf 14832738461) (lf 14832738461)) (node (lf 2089213) (lf 6125057705276382412822) (lf 2089213) (lf 2089213))) (node (node (lf 1261056275651919880) (lf 1134993975837704208) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 127008023060679) (lf 9372026945722454507560) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241445) (lf 1130494776001740822) (lf 15638241445) (lf 15638241445)) (node (lf 3277113) (lf 15972810808) (lf 3277113) (lf 3277113))) (node (node (lf 88859811120682653817520134) (lf 1144052852273938448) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130305886822541) (lf 8264961095818015064110) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722466349) (lf 891820488761327684) (lf 62129722466349) (lf 62129722466349)) (lf 3211631)))) (node (node (node (node (lf 1335435) (lf 3473789) (lf 1335435) (lf 1335435)) (node (lf 57727112241161) (lf 774704903452196892) (lf 57727112241161) (lf 57727112241161)) (node (lf 1071978770662473870) (lf 9371909855430677545006) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 130307497500845) (lf 138004279394384) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1006739467) (lf 11275624488) (lf 1006739467) (lf 1006739467)) (node (lf 12148170899) (lf 8264916051025648255006) (lf 12148170899) (lf 12148170899)) (node (lf 123709622509769) (lf 138550679928886) (lf 123709622509769) (lf 123709622509769)) (node (lf 138554908639412) (lf 129751768203276) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 14161436819) (lf 139651063988308) (lf 14161436819) (lf 14161436819)) (node (lf 4094074925) (lf 783718699776720936) (lf 4094074925) (lf 4094074925)) (node (lf 12986944728738600517712) (lf 139653010145376) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293449) (lf 1098960780235571222) (lf 3293449) (lf 3293449))) (node (node (lf 990878240020267148) (lf 963865983540641808) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 48933166948361) (lf 7527091331768779194412) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577798375) (lf 1044925283906158628) (lf 16577798375) (lf 16577798375)) (node (lf 3260747) (lf 134154915053656) (lf 3260747) (lf 3260747)))) (node (node (node (lf 10000343173) (lf 112155286593552) (lf 10000343173) (lf 10000343173)) (node (lf 3154485291) (lf 98966515908636) (lf 3154485291) (lf 3154485291)) (node (lf 1728595) (lf 7896107282434980642868) (lf 1728595) (lf 1728595)) (node (lf 132507192090799) (lf 675614714654539784) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 81000833945388945089052676) (lf 13087653934) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 134702322458773) (lf 7527082316872943042590) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810635) (lf 9372026963314640552008) (lf 1810635) (lf 1810635)) (node (lf 1112522164304265398) (lf 129751902421006) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 3691241495) (lf 1144046259834699888) (lf 3691241495) (lf 3691241495)) (node (lf 1614019) (lf 9297978760649094119464) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 137997836746760) (lf 1990885) (lf 1990885)) (node (lf 3440925) (lf 135250937036836) (lf 3440925) (lf 3440925))) (node (node (lf 319523) (lf 1080963973643681808) (lf 319523) (lf 319523)) (node (lf 128107668906121) (lf 1080958476085788716) (lf 128107668906121) (lf 128107668906121)) (node (lf 13282160193960348811304) (lf 1007672) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3490135) (lf 1071986461069115448) (lf 3490135) (lf 3490135)))) (node (node (node (lf 2617368583) (lf 878296495806578716) (lf 2617368583) (lf 2617368583)) (node (lf 90673421238057828838834188) (lf 9298077833243826683932) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 65426915254343) (lf 117659824472116) (lf 65426915254343) (lf 65426915254343)) (node (lf 62129722695761) (lf 74772159856648) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 17043571204107) (lf 963877534855512118) (lf 17043571204107) (lf 17043571204107)) (node (lf 93696104730989123407855638) (lf 112160789856286) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389402717) (lf 131955086458956) (lf 8389402717) (lf 8389402717)) (node (lf 16980549853) (lf 747678907372978196) (lf 16980549853) (lf 16980549853))) (node (node (lf 7896026205551422750854) (lf 10469212176) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8412634141899923931268) (lf 11274977320) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852597349) (lf 1130485979774369812) (lf 7852597349) (lf 7852597349)) (node (lf 3309863) (lf 118758396592166) (lf 3309863) (lf 3309863))) (node (node (lf 125906229469349) (lf 1144026463994478608) (lf 125906229469349) (lf 125906229469349)) (node (lf 42336231399437) (lf 138550008840236) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960523) (lf 16375832692) (lf 7449960523) (lf 7449960523)) (lf 3195235))) (node (node (node (lf 1122313) (lf 918841536971112478) (lf 1122313) (lf 1122313)) (node (lf 11142328842320922066958) (lf 131951865233436) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 9076798002144061571270) (lf 112162400469046) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577880243) (lf 6051198665889813790732) (lf 16577880243) (lf 16577880243))) (node (node (lf 44531361898509) (lf 1080976073842098252) (lf 44531361898509) (lf 44531361898509)) (node (lf 516157) (lf 9371954882630858309662) (lf 516157) (lf 516157)) (node (lf 6510338135) (lf 16912449620) (lf 6510338135) (lf 6510338135)) (node (lf 2072801) (lf 8560027923010472411158) (lf 2072801) (lf 2072801))) (node (node (lf 237595) (lf 918826688060915728) (lf 237595) (lf 237595)) (node (lf 8486466154191170060422) (lf 783720898799976492) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443547845) (lf 137998776074262) (lf 16443547845) (lf 16443547845)) (node (lf 3522875) (lf 13153992772) (lf 3522875) (lf 3522875))) (node (node (lf 100616656707719) (lf 711654508668895260) (lf 100616656707719) (lf 100616656707719)) (node (lf 1062962225558880396) (lf 9371765740242601426990) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 110016382146554406048989228) (lf 972885282054144068) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3375473))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309941) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6715398561535624495238) (lf 6715371533333206204444) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13624729743) (lf 9371864819434403758126) (lf 13624729743) (lf 13624729743)) (node (lf 139104127639757) (lf 1130538759554515012) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 40134926016521) (lf 10603487262) (lf 40134926016521) (lf 40134926016521)) (node (lf 131403384971407) (lf 6420223629252828135454) (lf 131403384971407) (lf 131403384971407)) (node (lf 9076798001593970114710) (lf 1144014369366638646) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329300565) (lf 90169349013516) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1225023080250851340) (lf 117653516222531) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 516139) (lf 139648580960286) (lf 516139) (lf 516139)) (node (lf 8523603999) (lf 9298167937122211463254) (lf 8523603999) (lf 8523603999)) (node (lf 3227907) (lf 7969741119849947774998) (lf 3227907) (lf 3227907))) (node (node (lf 1269899) (lf 783720896249823248) (lf 1269899) (lf 1269899)) (node (lf 40136939708425) (lf 9297942734051098345516) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449944167) (lf 1107970730551590934) (lf 7449944167) (lf 7449944167)) (node (lf 3227973) (lf 118760544075846) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1089541) (lf 3408255) (lf 1089541) (lf 1089541)) (node (lf 92919941079177) (lf 9371720694350722990108) (lf 92919941079177) (lf 92919941079177)) (node (lf 53331750395921) (lf 131953073193006) (lf 53331750395921) (lf 53331750395921)) (node (lf 9298240007368015970476) (lf 630578719991365640) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 11476787339) (lf 94563637682220) (lf 11476787339) (lf 11476787339)) (node (lf 8929043885775664726162) (lf 6641611579735509680158) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 761939) (lf 112163608428616) (lf 761939) (lf 761939)) (node (lf 13798700558169410289718) (lf 1062926485121794060) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 5704491029) (lf 1144031966183538774) (lf 5704491029) (lf 5704491029)) (node (lf 8389107741) (lf 6715425583125804515368) (lf 8389107741) (lf 8389107741)) (node (lf 1585320401323098192) (lf 139654889193596) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3244303) (lf 7231871364596804927524) (lf 3244303) (lf 3244303))) (node (node (lf 10551960982613777399822) (lf 819754091852234768) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 57730333745161) (lf 9371765739143089799212) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911015) (lf 16845684774) (lf 16040911015) (lf 16040911015)) (node (lf 3490125) (lf 135255768875116) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13221601413) (lf 123158389325840) (lf 13221601413) (lf 13221601413)) (node (lf 15772016811) (lf 100066027552796) (lf 15772016811) (lf 15772016811)) (node (lf 14430134419) (lf 8855355988668131672116) (lf 14430134419) (lf 14430134419)) (node (lf 17114718443) (lf 90169080578056) (lf 17114718443) (lf 17114718443))) (node (node (lf 95118293049477) (lf 98961684193332) (lf 95118293049477) (lf 95118293049477)) (node (lf 134152566636692) (lf 8264961087021922041886) (lf 134152566636692) (lf 134152566636692)) (node (lf 2056415) (lf 1080976068271833164) (lf 2056415) (lf 2056415)) (node (lf 2072827) (lf 675621311724306452) (lf 2072827) (lf 2072827))) (node (node (lf 118208171532435) (lf 17047249022) (lf 118208171532435) (lf 118208171532435)) (node (lf 46734412161093) (lf 109962437656616) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892547) (lf 1130538755527983112) (lf 1892547) (lf 1892547)) (node (lf 3408159) (lf 8560172045895129923620) (lf 3408159) (lf 3408159))) (node (node (lf 1400995) (lf 109956800512016) (lf 1400995) (lf 1400995)) (node (lf 1044953874296258696) (lf 8855401020266358947884) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 132506789388489) (lf 16845946950) (lf 132506789388489) (lf 132506789388489)) (node (lf 3473755) (lf 1044942872669454404) (lf 3473755) (lf 3473755)))) (node (node (node (lf 9597689991) (lf 89620667334684) (lf 9597689991) (lf 9597689991)) (node (lf 130303739076749) (lf 10469670940) (lf 130303739076749) (lf 130303739076749)) (node (lf 103367511432038939215151126) (lf 131953475846196) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507192107241) (lf 882780299124572168) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9961448981879765196810) (lf 109956800512067) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 135801968320663) (lf 10603888670) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389369933) (lf 1080981565829988436) (lf 8389369933) (lf 8389369933)) (node (lf 14093884496544902529086) (lf 81369229623316) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 5972877321) (lf 783713199668314128) (lf 5972877321) (lf 5972877321)) (node (lf 12027664485213765386246) (lf 9298122875837170237480) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7315693605) (lf 137998641856532) (lf 7315693605) (lf 7315693605)) (node (lf 3359023) (lf 972868784883367974) (lf 3359023) (lf 3359023))) (node (node (lf 8412526040113757855906) (lf 14362001424) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 100344827939109294114947140) (lf 7896017207143898185774) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943787) (lf 138001997414456) (lf 16040943787) (lf 16040943787)) (lf 3211625)))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (node (lf 8486322024707295297670) (lf 8264898035527627112476) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040648847) (lf 11677630510) (lf 16040648847) (lf 16040648847)) (node (lf 132507057823949) (lf 1130522267014070342) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 110512261111941) (lf 1144021518340046878) (lf 110512261111941) (lf 110512261111941)) (node (lf 130853629149326) (lf 92369580261406) (lf 130853629149326) (lf 130853629149326)) (node (lf 5973401685) (lf 9371909859828724056118) (lf 5973401685) (lf 5973401685)) (node (lf 139104664576181) (lf 7969732107153134878732) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1543675923) (lf 131954482479188) (lf 1543675923) (lf 1543675923)) (node (lf 1466539) (lf 7527046293573482151976) (lf 1466539) (lf 1466539)) (node (lf 1827031) (lf 9372026971011221946454) (lf 1827031) (lf 1827031)) (node (lf 3350935) (lf 127553416003606) (lf 3350935) (lf 3350935))) (node (node (lf 10478164998020038606868) (lf 94563637493776) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 57730333745223) (lf 7896017206044386557996) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986864231) (lf 16845668388) (lf 7986864231) (lf 7986864231)) (node (lf 3211591) (lf 15570108496) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1409392645) (lf 107212852920336) (lf 1409392645) (lf 1409392645)) (node (lf 92919873962120) (lf 7895990175650529263644) (lf 92919873962120) (lf 92919873962120)) (node (lf 62127843385361) (lf 139649654702126) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856929839) (lf 81372987424776) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1155085) (lf 1135014320024813612) (lf 1155085) (lf 1155085)) (node (lf 64325255864341) (lf 7895990176750040891422) (lf 64325255864341) (lf 64325255864341)) (node (lf 778315) (lf 13422461000) (lf 778315) (lf 778315)) (node (lf 140204310323415) (lf 7231862345302922264590) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 99516339626117) (lf 15033983072) (lf 99516339626117) (lf 99516339626117)) (node (lf 4228243487) (lf 7896017203845363302440) (lf 4228243487) (lf 4228243487)) (node (lf 1843417) (lf 16845438984) (lf 1843417) (lf 1843417)) (node (lf 3457297) (lf 108862657576996) (lf 3457297) (lf 3457297))) (node (node (lf 999886538786652302) (lf 1080962874132037648) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 110514274869385) (lf 7896125292435443646508) (lf 110514274869385) (lf 110514274869385)) (node (lf 9076870068535266164902) (lf 1130522264866586662) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244369) (lf 118753162035256) (lf 3244369) (lf 3244369)))) (node (node (node (lf 7231862348606289805445) (lf 1597456) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59926403964965) (lf 9298059818845317169180) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933972254741) (lf 1008905279020630068) (lf 48933972254741) (lf 48933972254741)) (node (lf 16040911023) (lf 9127264264) (lf 16040911023) (lf 16040911023))) (node (node (lf 774704907278172292) (lf 12080930868) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 65424767508519) (lf 900806792530427934) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728667) (lf 8855401037858544992332) (lf 1728667) (lf 1728667)) (node (lf 2072701) (lf 90169885884436) (lf 2072701) (lf 2072701))) (node (node (lf 118209782210711) (lf 756690501989793808) (lf 118209782210711) (lf 118209782210711)) (node (lf 97926681115941660810297348) (lf 8265060171711282511912) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925283) (lf 137998104985612) (lf 1925283) (lf 1925283)) (node (lf 3178789) (lf 8560262117887677497380) (lf 3178789) (lf 3178789))) (node (node (lf 88255274414894044227608610) (lf 13422362640) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1679563) (lf 8855446056262632734764) (lf 1679563) (lf 1679563)) (node (lf 1080992019110461640) (lf 16846094424) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3375457) (lf 972886377069412422) (lf 3375457) (lf 3375457)))) (node (node (node (lf 10134610055) (lf 10469531676) (lf 10134610055) (lf 10134610055)) (node (lf 1062944631225090188) (lf 8855401011470265925660) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311441649815) (lf 139650057355316) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507124990184) (lf 7969885227341442498568) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 11745222795) (lf 1080973874818842696) (lf 11745222795) (lf 11745222795)) (node (lf 135252212498582) (lf 8855401012569777553438) (lf 135252212498582) (lf 135252212498582)) (node (lf 16980386013) (lf 1080987063388209236) (lf 16980386013) (lf 16980386013)) (node (lf 17114783983) (lf 9002893894868871446548) (lf 17114783983) (lf 17114783983))) (node (node (lf 5973155861) (lf 86867055984656) (lf 5973155861) (lf 5973155861)) (node (lf 14430052551) (lf 9371954888128416448552) (lf 14430052551) (lf 14430052551)) (node (lf 15906709733) (lf 1130537656821645332) (lf 15906709733) (lf 15906709733)) (node (lf 3424565) (lf 14496235576) (lf 3424565) (lf 3424565))) (node (node (lf 1368103) (lf 1144046255204073488) (lf 1368103) (lf 1368103)) (node (lf 112713566560397) (lf 9371756733043346669614) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792478765) (lf 138004547862584) (lf 68726792478765) (lf 68726792478765)) (lf 3178861)))) (node (node (node (node (lf 1335431) (lf 3391869) (lf 1335431) (lf 1335431)) (node (lf 57727112241189) (lf 9371702679952213475356) (lf 57727112241189) (lf 57727112241189)) (node (lf 130855441318030) (lf 8855401021365870575662) (lf 130855441318030) (lf 130855441318030)) (node (lf 132507057627309) (lf 118757658394704) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 900812293645844612) (lf 92364614426664) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3691421747) (lf 7527046288075924013086) (lf 3691421747) (lf 3691421747)) (node (lf 5973385289) (lf 9371954895824997842998) (lf 5973385289) (lf 5973385289)) (node (lf 138554908754100) (lf 9395699724) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 14161191059) (lf 138546787287107) (lf 14161191059) (lf 14161191059)) (node (lf 2056363) (lf 9371720700947792756776) (lf 2056363) (lf 2056363)) (node (lf 1826975) (lf 9298240000213807661152) (lf 1826975) (lf 1826975)) (node (lf 3383707) (lf 82468741251094) (lf 3383707) (lf 3383707))) (node (node (lf 14832345237) (lf 1144008871808172048) (lf 14832345237) (lf 14832345237)) (node (lf 57729796874309) (lf 9297969755648862617644) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986798631) (lf 891802896575283236) (lf 7986798631) (lf 7986798631)) (node (lf 3342663) (lf 127557845188696) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630683653) (lf 107214061027344) (lf 4630683653) (lf 4630683653)) (node (lf 127554691580040) (lf 9297942725255005323292) (lf 127554691580040) (lf 127554691580040)) (node (lf 12396716465226405969936) (lf 9297978767246163886132) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 69826438291503) (lf 8781316786604770230280) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 42333143965709) (lf 95663149309998) (lf 42333143965709) (lf 42333143965709)) (node (lf 99517816152213) (lf 9297942726354516951070) (lf 99517816152213) (lf 99517816152213)) (node (lf 104576584825608356753915930) (lf 123158724870216) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1144050111280365782) (lf 9530114062) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 98966046916740) (lf 1135039055815114819) (lf 98966046916740) (lf 98966046916740)) (node (lf 581699) (lf 7527091329569755938856) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 1130511267736879112) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424537) (lf 129753378816036) (lf 3424537) (lf 3424537))) (node (node (lf 1843357) (lf 900819985864507408) (lf 1843357) (lf 1843357)) (node (lf 128107668906181) (lf 9371864818334892130348) (lf 128107668906181) (lf 128107668906181)) (node (lf 13282160193960349040680) (lf 1130538757541249062) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3391829) (lf 1071975465952673848) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2617319431) (lf 139651063988240) (lf 2617319431) (lf 2617319431)) (node (lf 11068532865973856059428) (lf 8265060165114212745244) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 102762089264516544363790356) (lf 1144013269855010868) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856946281) (lf 118756383326216) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7527046286980775231620) (lf 900827140072210486) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 65424633258007) (lf 7896125284738862252062) (lf 65424633258007) (lf 65424633258007)) (node (lf 1810525) (lf 123158993305676) (lf 1810525) (lf 1810525)) (node (lf 14020088513050138345532) (lf 9002749779680795328532) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 963870386419851410) (lf 819740897712504848) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 125907571875973) (lf 9371864816135868874792) (lf 125907571875973) (lf 125907571875973)) (node (lf 8929278100447367282850) (lf 137998105182220) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326245) (lf 11140530214) (lf 3326245) (lf 3326245))) (node (node (lf 95119098552453) (lf 1080976068271767568) (lf 95119098552453) (lf 95119098552453)) (node (lf 1663115) (lf 131952938975276) (lf 1663115) (lf 1663115)) (node (lf 1080992019110232232) (lf 16846258284) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3490145) (lf 1044953867785797712) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13355901063) (lf 878296495940796446) (lf 13355901063) (lf 13355901063)) (node (lf 61026049777679) (lf 123155772080156) (lf 61026049777679) (lf 61026049777679)) (node (lf 135804653068487) (lf 9298059833138968330294) (lf 135804653068487) (lf 135804653068487)) (node (lf 16443662547) (lf 8560262102494514708488) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745353871) (lf 1144024269602144328) (lf 11745353871) (lf 11745353871)) (node (lf 3825655849) (lf 8855446048566051340318) (lf 3825655849) (lf 3825655849)) (node (lf 16980353181) (lf 16107044948) (lf 16980353181) (lf 16980353181)) (node (lf 2089201) (lf 90170020102166) (lf 2089201) (lf 2089201))) (node (node (lf 1261056277933637652) (lf 1144001175226662928) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 118210990497927) (lf 138549740404776) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443613413) (lf 10403102742) (lf 16443613413) (lf 16443613413)) (node (lf 3359035) (lf 16375513144) (lf 3359035) (lf 3359035))) (node (node (lf 100617059377319) (lf 6198817663272125448220) (lf 100617059377319) (lf 100617059377319)) (node (lf 130306960629901) (lf 8855256906177794457646) (lf 130306960629901) (lf 130306960629901)) (node (lf 68726792429613) (lf 1130512371275055172) (lf 68726792429613) (lf 68726792429613)) (lf 3244399)))) (node (node (node (node (lf 1597579) (lf 3506557) (lf 1597579) (lf 1597579)) (node (lf 31338833158153) (lf 7895981168451274506268) (lf 31338833158153) (lf 31338833158153)) (node (lf 53331750395977) (lf 8855446057362144362542) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127393965) (lf 1130538760896692312) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5033271307) (lf 878297596391964716) (lf 5033271307) (lf 5033271307)) (node (lf 16308936883) (lf 8855211861385427648542) (lf 16308936883) (lf 16308936883)) (node (lf 15034163414) (lf 139650191573046) (lf 15034163414) (lf 15034163414)) (node (lf 2023543) (lf 134149814779916) (lf 2023543) (lf 2023543))) (node (node (lf 7748434236364146507923) (lf 1080981571400237142) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094074909) (lf 8264925063722461151272) (lf 4094074909) (lf 4094074909)) (node (lf 12986944728738600517712) (lf 9372081019704308629600) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326217) (lf 972859988790345750) (lf 3326217) (lf 3326217))) (node (node (lf 1302559) (lf 1080959575597105168) (lf 1302559) (lf 1302559)) (node (lf 57729259970569) (lf 819749695819005996) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 1130531060825522212) (lf 15638257863) (lf 15638257863)) (node (lf 3293515) (lf 135254426697816) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11074084997) (lf 112163272884240) (lf 11074084997) (lf 11074084997)) (node (lf 11745468587) (lf 9297969746852769595420) (lf 11745468587) (lf 11745468587)) (node (lf 5839167571) (lf 8265042163909842763828) (lf 5839167571) (lf 5839167571)) (node (lf 16175194343) (lf 7305586267904576503816) (lf 16175194343) (lf 16175194343))) (node (node (lf 81000834017446539126980612) (lf 1135014320159031342) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 99517749035156) (lf 8855247890182446678046) (lf 99517749035156) (lf 99517749035156)) (node (lf 2056413) (lf 138551887888456) (lf 2056413) (lf 2056413)) (node (lf 1144050110474928310) (lf 130851414065166) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 5838725143) (lf 16912769148) (lf 5838725143) (lf 5838725143)) (node (lf 1630403) (lf 7527172394363048755240) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 1130522262853320712) (lf 1876163) (lf 1876163)) (node (lf 3473693) (lf 882795691481956388) (lf 3473693) (lf 3473693))) (node (node (lf 352291) (lf 12214255632) (lf 352291) (lf 352291)) (node (lf 1044953874296258756) (lf 11543412780) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 13282160193960214593576) (lf 2056248) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3211609) (lf 891820483728162884) (lf 3211609) (lf 3211609)))) (node (node (node (lf 4764852231) (lf 878297595318222876) (lf 4764852231) (lf 4764852231)) (node (lf 11068532865973856010252) (lf 9371864809538799108124) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 48934106488855) (lf 9371909858729212428340) (lf 48934106488855) (lf 48934106488855)) (node (lf 1657386792662171752) (lf 972852292208754696) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 25839664226311) (lf 13087719478) (lf 25839664226311) (lf 25839664226311)) (node (lf 93696104730988573316399126) (lf 9371864810638310735902) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510321693) (lf 9298239989218691383372) (lf 6510321693) (lf 6510321693)) (node (lf 16980484317) (lf 9932570644) (lf 16980484317) (lf 16980484317))) (node (node (lf 1543675913) (lf 1134992876326060048) (lf 1543675913) (lf 1543675913)) (node (lf 1026930679425286276) (lf 1134999473396285480) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047258181) (lf 1130493676355878932) (lf 7047258181) (lf 7047258181)) (node (lf 3326247) (lf 127554489745446) (lf 3326247) (lf 3326247))) (node (node (lf 125905424130181) (lf 131948912214032) (lf 125905424130181) (lf 125905424130181)) (node (lf 59928820162629) (lf 139649520484396) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960235) (lf 16846323828) (lf 16040960235) (lf 16040960235)) (lf 3228003))) (node (node (node (lf 1140924423) (lf 107212987596830) (lf 1140924423) (lf 1140924423)) (node (lf 11142328850567594852366) (lf 9298239962830412316700) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8191327264458147414166) (lf 9298077847537477845046) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16309182643) (lf 8707529812508821061644) (lf 16309182643) (lf 16309182643))) (node (node (lf 44531361898505) (lf 13690830915) (lf 44531361898505) (lf 44531361898505)) (node (lf 499755) (lf 131951999451166) (lf 499755) (lf 499755)) (node (lf 8523620447) (lf 17046683732) (lf 8523620447) (lf 8523620447)) (node (lf 1974497) (lf 8781388851895389683734) (lf 1974497) (lf 1974497))) (node (node (lf 253979) (lf 963862685005709328) (lf 253979) (lf 253979)) (node (lf 1646665) (lf 7895990184446622285868) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 1130511268676403222) (lf 16443547813) (lf 16443547813)) (node (lf 3350935) (lf 118760409858116) (lf 3350935) (lf 3350935))) (node (node (lf 127005875314855) (lf 8264852999531353325596) (lf 127005875314855) (lf 127005875314855)) (node (lf 1062970472097464460) (lf 109962840309806) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 110016824868412175078228012) (lf 1130522266879852612) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3408241))))))
set_option maxRecDepth 524288 in
private def p35899 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x456e0d48156a2b3143c26a5077867e16741d89076a2af16441b45155832a010c068515380b244ba8a8c2e30635453e40987dd0a6d1e262b78211228d08360e2820c8e171c2c3c4514d8b3e0eb42b985d4a1771e3c85b45978b2e42ea8a5c6db0c55452633685cea28f19b42e85145a22218828a1c6750db61a4a8a0c247063544fe016909aa27b15c434c513b837a16640fa51398b2a429289bc8190fa2147a89ac337037a16640fa836b0592116c35e51338f2a448c0f95131832a010c06c512f866e165422e836aa25b0054099512b8a5e128a250c52f094144a6819878ea24f0f0c2515125802a4452891c7cd0eb944863c68782a23f168c37790cb223b152c329511b88d611a426a5117a22e16ea88cc369222f424c3f25115832a04ca889c6232223152c349509b866a15a4226834e86cf0cdc1b34485867e0ebc84d44838906130c242510f8cea15f42ab510d889e0d3a885c4a306de127a84ec57d21393fee19e8ffaa213010c0ca90c2a1df0b6487751078b2a11841b551058356436238ec7cd0e39440e0348096a20316a4036837ca10f06ec84350ff8d260a7c31550ef837a43ba87ec03f21f701b404b50f982b2003404950f7837a0b3c10d81f5215216f2393c80b0e4d43d6237837ca1e700340048152a1e300240aa50ef8b1a01840fa50ed877a0262818c50f06de11f234ec0792061056e01d80910026034a0abc15b002a055a34bc3cf082918ae34e853d0d2d189e315853b0c4d43ae36184e7017204e42fc825b21d320743b2c8030ec9439e20d8413015203e2872c58b0b75438e11e827ea1c316040f650df8142033a86ec0b91d4d436e2a98024a1b3044c0aa4fb58a723ece29d86529f633ec47da86571f653fde13f86c51fed295e05c8a568f1b20443c6836883a306ec018825303a1435e33a90caa1ab044c09b50d3814203e235fc0a101a51aee35d85450d7d3e4e7c88f930cae3e3a868c1c5041f16ac10750cf867a13b41b0477d861a1e043be50cd85ba20a64148773901e1dca865c5a30dde1ae2864c33d0b020d82863c26b04e2090406850c58d721adc173847ea187028406850c1830e060406850bf838e090401250bd8dde194a852c059214942ee16781f4a173005c2ab50b78b320da619b8368a16b0cdc032836a900b1fe440250b385360c6a858c04b026542be0e285a70aad42b63ac8718a157019c84150a98eb21f92853d0930f55429619b83692147022c3c688110e31428611f828a9adf37c41558d6e88ab115440d87b9901e1ee27f9c6c31fe5427e32880f90829427619e83b9213701041af50998aae1b2c33d84d4a12f0edc2e748178b361742388c8170e221f44290434d866a0d3284ac33706c9424e408878ca123130426983faa11f06ec0e846d38d861b4a846c06901251b4636186d0a1131b2c844508b866a157c1cb834ca11319dc26a50878556158401a81d2a10b157c1cd85baa10708fc05380f881b3044c09940d581aa002c06c445182fe0cac09e81a482730c942fc86d6826b05f42908451031d026e09a800d0271026604d800901311c16025835a8e07001c3828702a103148c375907f9fd61f3a83ec7d30e6f203c39b507b8ae60d622e9c5750452174a83cc56103a141de236837ca0eb0b9c82c5073814e0a0c07c507185460c6a837c29b05d541ae0d4906b01f141b60258136a0d7006c0aa419d83020672834cfe114b6419e05c8a228de71b2437947758ff21dd2832c33d0386013401248078af20fc41b0470b8e16201a831c47509a941863a887e6a0bf1604026835ca0bb1f343c4505b8352054c00d80f88ea3204c3a850598cea1af2815c11506351d5e0898049057a04da387c70f0ead02b60c380ac8f831fe43e04745a0561d127d4c5870b123ea282bc4ed20ab0f3c1fd505383ae009281fd03f0e894146316828e8e2f1d1438b87cf0a45413e364820f0b4e16ac379504d8b560832825c1c5041d412608c8152a08f044c0a95045847e410e328904181ee0a3a81fc8250f9d40f607b903b847e0a3a81cd02d0a4540de0e285ad041d1c8640587208fe7202c3f950358cea1a4a819c8130f0940c62d6820c8f7720943dd502f8e621f423b1c8190ec540b67f887d0a057209440a47bd8fb21ef2814c7890f9a1d523dfc78510261efa813c76f101e1cf2002c0050002157c1a685bb204b1e1440987e69003200433050238ede203c40d5021847e0a3280fc59d0b9d407611f861d03b209aa2ecc5390d71175e2eb85390bb1406e3a0881ea03302bc2f590129047168c35c4801904620943fe47138e262002802c3232009405e7f58814a02b071c0e4831aa02708fc136501187a61352807c6c70c3e1b827fec6c31ff91cee389872f020d1cc640c873a8e2b1c54398500d83aa09a2805c34106861352804c43f08cd401e2f9825aa00b13ac2f986d6a0070a6c800c23f06353ffe0be84eb031d3ff627586d49ff715f41af475990221d627fbcff70dd53fe613f8ff790561da640187688ecf20943b34ff5822600927f9c6610dae1ffc7f8c819102d3fbe41287449fdb20b43a6c7d90e993fae41288229fd302bc1364fe7860e096a3a0c7150e813f960be80b50322041c7f1c73b10321cb27f0cfe1176602dc4c94fe1816a02ec4ec452787a20fe2292c527094a14927efc5e9062a13527eec3d50825) (ReplayFast.packedGroup 6 0x2f4115908d042201a400681590592055476990c5007601047988f2f23663aac7a68e8d138a145c34b4ed380d202f4862908d00823cc42508f4a817b02f404c4e9180be3b4c85b40bd9d5a3ca47988069211a010401d8211001a05540cf815905923a4401e80bd1e863d3607e8e869e87084403482c91d22017c79a858b06d23b4e3c8872701c602747434e8d9d0a0f8479340bd804e3d347468f431da603f404e83e1230a1e1c39080bd024e271a794c069219208c2757d025237d3a467578e9101fa0274794917f1e9a0e5c7a14f2986fa43242c28f2900ba45b43ad872701c53a4674883971d15474e1d083951e8d47268df855f006e1f9c819834ea20b044c882802507ae10628dfc55f0b713ac62d2837c9d5f3ac41cb8eae9e533ca41cb8f26a36742dc8d3d1232275465e2b785cea30b0f84845517f87160e047a3510da21a42da381c02f0e053b560b78ed4a26b05bc76751338986132c20a510f8ae60d7a886c7970ebe07ca883cf3521f3086c79150f78b4e082a7a5d0f71e960e047a250f7872a0e247a150978972425a875c50b0d2d43262d6837ca18b167c1be5097897a105283cc065226904d626f8134a0d7402c8d3505b8b564312827c07523a5401e03790f8a00b163487b4fe586463f927efc043239120962c691b290331644899481180ca45fa407c32521d5203602690c8901701bc82d480380de41aa3fcc1c5209d1f8e3668fde8fc30c9480347df80ea46fa3ecc38f232d1f5e19e910e8f9b019488347cb80ca46120ddc1bb20f104e636181388f9315cc84b418f82fa063a0d0c17f0341069e0bf81a68db31b0c36c41cf8376073a0e9c1bb03a506460be8190832705f40c9418b82fa062a0c6c17d03190d2619a834886970cd41a54351866a0d420d2c17f0349068e0bf81a286d70cdc1b541f3837a07ca373c6c50dcd1bb636286ec8dd31b1437446e58d8a1b923e3c6c320091b5636186d486db0cdc1b646d78d861b5a375c6c50dd51e061cd910c8e871e043a147338f021cca3cec7d90f391e9e3ec87d68eff1f643d3470d8efe1c3238fc77f0e3d1db63e6876c8f2b1f343ca47298f9a1ca23d2c8030f491e6640187988e5f200c397476f901e1dba3cdc8190f351c2640c87088f4720643d1479f904a1e7a3b8c8250ee10a663fc82988f8b1fe440647af90161eba221c81108851de640887788a6f1f8c29b47c38fc214da3d9c7df0a6d12de3e584b68f431f1c25b479f8f8612da3cec7c9096d1e6e3e284b688871ecc22143cd8f420f323bdc79d07991de63cd83cc8edb1e7c1e6430d8ef60c32384c77906190a663b68298800f1c2400347078e0e001a386c70d000d444e36d85772225454e0349170a277019489d5101867e4402870c39122a5159e0e190e083a3159c0e850b780ca42da843c221210d1c1619e8704900f0cf4403507b867a41ea2e9c5a10ba541ce0389072823f061408f46818d961a02124c1c70491082e0e2820a8413071410441ed838607b20f5c1c303d5079e0e181e683d3070c0f44207838a081a1adc33d06b50d8619e83608bd31b342f4437d867e0df2153c1c9054d112e1a1844a83cb070c0f241af830606ba370c6c70dc13ff61938ffc86b30cf41ac504d80ea41328aec51522b9204e2d48812a06f01e481b505f867a417a807c4f3201d475618782eaa3a70714103814f01f10d962c58337222e0d928e8c19701b146d63918782a1530e6c8da41f58b1a06f485481f4a39f12f420c51cd80820ebc04b51cb813a0392886c037221947260ca81310036033a8e3c3b3067e11b488051c58bbe18828e1c041077d0d762bc835ca37f044c8df51c1808202423afc77f0ebd455e10d9156a37f0b9c0ac51bd87a60ffa8ddc3cf07fd46e62878696a36f019c04951a38b46468a8d2c5a30dde46928dac037210a409488651b38436165c854d0a90b7541360e282e7209946c62658486a35f145c8d6c3cf082546ae3e887b790321eda886c3350abe44328ccc337233146a61ea8620a34f422426a811b0895469688e86b6869f0cd41a7516d837a07d28abc1bd0b1a45b2899c1bd22ae09dc89951a38dde1ada8d0c0fb0115083e03a81c505ce083a8a1c5772285467e2c583688a6714cc2dc519d832a04c28cdc0ef0049466622f836a814b029426a5137a26e1eda8cbc55d21c946562c59118a2bb1944379447788ee457287ac07721e9464e20684d490270cfc03b847b06f91f7631c85370fea204c3ee508189fe42023f8c8130fe1106e1e784d4882f105c262841aa32315a4229868c8e47204439147f790161fda8c7c03d012d46360d481548eef20943bb830ca31719d435b517f88be45fa8c4c56f0bbe199c31251878a620da28bfc337043216648bf9185859a44ea34ec1c50d39460e01e8092a2f702748bd516b80ca45aa1afc33d06bd460601e8090a2f745ec897517fa2460daa8bec36922f703948bcc7270f2145de2b891758b3a174285dc4cb098a11f23c2c7851026019485d5173842245c601d8090a2df00ec049516d859a07d21aec33d008e0d728b5d12f2246165a8b4c3cf0831165e0de8596a2cf176c2fe51658cfa1ae28b1c5730ba143d62cf833f076243d28b0c5470a920092883c33705b2441c89d9123a2461e528afc33f0ade011c1d6835d87ea0d721f7c3f307de13528aec47309a9)) (q (ReplayFast.packedGroup 6 0x1604026835ea327098418d517d8ada0d3484783db04961afa3c6c78d0e9d45ee0258ffa9df308a477c5179880e464a8b9c19521bd44d61569134a2af15c42e750ad8b2600a407d90aca26b15ac0e9512f870e0da2742c56d1d0944a62c8802902024292892c3d10bd1441e14d82eca20b164c02b80ff215b09dc04590ad03e544062d6820aa1ef0f6c1b49129069941d62bf81eaa0c300e41c281d320c24392812c57503d13d5601c856d1eaa0aac3c5870f03a53d56227834e9ea700fc88b4f518b36441a7a4c03f01253d1601f82709df316842ba8ef5841a082c0f5900303d13b662c081ea9da716040f44eb1876a0262757c03f03c93a4e287916883eb0b340fa4e8f8a1e11f2745c3b501293a2601f80908807019c8e043fd87fa12f42014e818c2e19ba73ed055079e12e420947d985121c8e2d3904a8b7f0a2487b410d9d5e26da074c4490cfa047a072c0632331038e2d59074817b3ab4086806b1e6203a411591711e9a0434074822b00d645c42d0820b04e602f41dd83b5077a0dfc7988ef500be038c2df80e51d1e02741f080331d610396035822b0b42082c13991710b7e039474081691d11039602f809d00660394769872708be1e441b345bf80be1f64391917906cd038e77a805f1e620434074822b00d645c42d0820b04e602f41dd83bd06fe41340718e8f1ea202742ca917c81c7017c74585bf21b2067c07380e30e4e00cc3c8912f1d2516fe2df8e8902de39f22dfc05f013a00cc07285bf0e4e113c3c8912f1db13a2e02f8e8b22f63d2277ac0e9017a0ed479747d99e8a117c77c45bf813a0f8477a40e99e6202f41bf810d00d603a43ec83b90b7e3cd23d6c03307c21eb2755c5210f361f423d6c4370f5a1eac81990931d5516fe02f8f2d0b7e45cc25047d981d2017c7988363017a0dfc1df80410fb23d3479a858b06d2424c3f291011e6e3d1e2bc8f4187ea0d823ecc7d91e693bfe089906c8fb303a41b180bd077e3ccc0868f3101d2017c05e837f0b160da484987e5008201ac04882110b7a1f6477f845d13cd3cfe1b184169e4b196c79c4ed585360afa748c5ab0415367e0ca82c681d302f407483b31e5d03a60748f2e9b3b209c37540e981d23cca391cef91d16016c8e540e981d21c8a3c0c2470aad1c8e086806b230244d479540e9817a023c086806b075e3ccc3818211067e071479880e91e9a3cd479687230f023cf42c490a922623b3a391d1051e723b3c2c390a881d308442d6833f1e6203a4202840b0f021c8c6cf8d9d1e823d1c76a8e911ea611344f04e91a3a241aa391c7231e5a3cf42c490850fce40cc4db91311d0d1e062d682e7041e05641428651030a046436086cb06351c8e7488f3f0b123cf2074c1c5220a3c947988f55209605640ab8273051e006c0cf81ab047e10641e780d31e5a1e043c1872301cf03a400180e69eab08441738e911e7e161c2c48f549e7f42a47674e919d223cfa792ced51e813b4626484d308293a460b78ed08147179c0518248837b40942da410d9d5a3c8c05e81bd077a0dfc8eb8f311e4a04347998ef71d223d340b1803b22e244947674e91a3ae3cc405e837f1e4a043477b81bd077a3ccc22f89e68e073bdc0b48f2a837b02f41bf91d71e623cd4792810d1dee0dfc85b805f0f2e1d7c8ab8f2a821b42dc3c781bd00be0cdc03491531e9a3a44743819f013a43640aa8ecf021a1c0a8ebd1d71e4547662488d0aa3af3cc405e8f251e5e0ecc1da806d075e45c47998f351e5a3a1c2c68f35136e40cc3f38f432109474e2cd856f0cce17428dac06d012146ce1ef908aa31742dc8538434a30f0f3c1fc51858a3606e288bc069012144062ad865d0b6941662bc83609e5301848ab47818f0226dc73e4f25817a0dfc108808d04620ef41da8f231e5e3ccc795912123663bdc1648159022644d277fc65b1e723cf42998f3a9dfb065404d4efb8cf6112a250c58b06d2157c88b40bd9d5a12848bf80bc9deb03948da834a9da73bec77c8e8100be02741f08eb19da6039205ec0bd013116fe79a8f2d1e523a1a05ecf31017a16fc2508ef700b601ac86482111e5e3cac0b48f351e66162c8b783691d0e1e3c84990330fca26dc796909d1e7627262ae85ba936f00cc8c245338cea468a250c5330b7e02f42508098903315a41a744a18422206477b89b71e4a05a425049b7a2423caa40ccf011e5d14ce75680990a6616fc05e8ef700b6084479a8f2f1e4620648d990b70f9a3ce416490931e7a1f942d190591e761f64250c4a11e6514ce04c85bf017a3cc40368eb106fa1614108853322020bbc8b78f4d139205044db47f78a2e06ba299cefd1dea3bfc02e82770cb607cc3ad87590fee1f942998638a2ff08ac04c47078e0e03928b6c645082d16fe25085be9e9f0a6c16045bf9e623d3c2df804100da024a890c2cd2365441e33585ce9e9f3ccc1c48f2e9e9716748c54f43a20e3caa383c7270e0d3ca601991850b1644823c3c7af0f0d16fe7a5806d218a474c7a283971e9d16f62df85310b793c9e2bc91ba9e0301b48624e8d8a3206ba6ccc3d30159365e6cb8d9909a91c9616682cf1e0102f605e809881c7017c74880e3209a1684105827301d21c9439390330f220da429885951e923a4c742c3e10699038e02f8e851e4e3a3404e80e31da71c9439390330f223aae8c3834c817b) (q (ReplayFast.packedGroup 6 0x2d44194b27830a061c8b040bf817e08440018b27175315bc8a347ad8ade1eb432a85d0964f134c26488a38b36167c209471f8a8618a205fc0bf000615bc26983150982228c33385df0e3e34b401f826917511c7e38f8b271b99228e38f8dcd114634b4593c1711b7526ae0b68d60914702fc6e0871f1b9a00f46b0844f007e352c6e4909107c226ac5a6471f817e37040138d4b062a1c7c2c2859b0b42167c1468dc5114634b401f803d077a372484883e1070226ac59f48a391464b1238fc0bf1b82009c0018d4b062a2c9c01e80491a5a09a46c691491bb23724080839922523a146e2878b21ea1c7c6bb805501154b1e1bf83b11b8a44a46e451498ade134c26086670bbe2ea61fd8624964f02fc6e08027000615bc6a581811ac22c9c33385df17520dfc1d883bd1b8a37248488d2d009e016408083e10c4a022c0f081d70e362cac504903302560d2a593cd61017e37046a58dd9164e00fc6968dc9073244a496b8dc4964f02fc001856f009e0ef42e7866d000526ae6c68d61062a0c440c3818304560a346dd82bf01f20aac6ac80fd135502fe001856f009a01040258d8d1a5a02fc96983b7164e45225d4c56f0cce173a593cd611a5a060c2c285a10b3e36946e2805702be35dc390845b21e60b2489d875d0f2a0db2451c187030603ec9634753859e2c9a390c1850306055205fc21f1b75000e4518ba91b8201340208d8d1a5a4b4c0018211044608546e88da50ae60edc2d085d48007228c6ea8d4b17523704969804d1b1a094c0208d2d004e07443a987550e421c7496c8dd11b920f8c08083a5017e000c04552d9876e134c26083ff20f54b5e87a815f1aed4b4e0258d6100824b5c6964ba99a9637544518ba904a64b4c6c652d782da373296ac3991b914b4e0248d61007e34b4968c16b1b752ea626084d3068a10046a58dd507ca0c541368bb29437286c05b8ba8a59f1374966c50125154b2e2d0820aa5930cfc20e52c781f23562451c31504da134c2608dd51a964b1c1ff8d8d04a6228c1f18dc8a58f352c6ea831504da134c0c281810982061c0e19065004a10046e083e5114a219405a883e914706140c388a3114a00921d6c3af075a08ca962c38721494b0e09f81a29deb16b403c8ef4a58302ec0c852bf8926273a95ec6030c1e155a95dc343067e11fa8b6c36f01ee45b295cc6cd0bca135295bc1c7038a0a2a95ac4df24014ace1aa83c8a563051c0a68024a55f13fc362817d09be1e6a956c4a309054aae15e9274a553091414752a7867a0d041fc46018c1a18042ab52a58d1e1a442ab52a3a0fe1482950c08302154a7e2a285390d314a760fb82e9046e0c3c335828ca537137c9415299879e4a3c1fc529789be4a0c8178520a52b137c941902f0a454a4e81f8524a523149408387338e661f6a1bac5c106ea0efa947c57d22f60d7c946c0c90339131626584c509014a2e0d3825fa07e148212cc25f05fe0962944cfeb1fde0ccc92c81a70c5a4a1e06d841ca50b143c8d8841ca5070c8c05a8190a5030f3c200527f9f8e39d41c38fd0a4fb07dc148527b887e123c22c5279a1fe0afa93bc073090d49d62bf81eca4e71a0c22c52718a1e0dec20e520d8ca20a4209cc4db241a04e2937c61307f149b6932822ea4d707dc17752698d3e0baa933d1d5051949962ba81ec83cf3ddc0f38f2aa4c71d9c13c52618b56082292fc23d101d4976223811ea47701c4103481ba476206a92dc63324b30ccc28386eaa4af3dcc36d8f76a4ab0f5c05652418af607a290ac1212429064e19181930d121d0c4109240a4a7045409b511d8a8a4472928c4e70dad493e33e91eaa0a3036c828524d8e9a1daa925c1f70519492637782eaa48f204c20b52458afe15ec3705243847a096a920c5f909ce1b6291fc4e7027148f60fc8024a4771ee422c52398db609c291bc20105d148d630886050aad48ce19086890da91ef63de8466a463075414e82bea45f18cc375522d83aa08ba915c29b05851dfe2bc835e87cf1dfc1f3482990521ba2811c32120461b52914c5a70411489e7f586eaa44b08547af522384d248862bd81eaa43f0c9c27585eb0dad48760ea921924371b6c135521983aa0b0290bc3790aad485634182c2a42701c401252118be21b42907c0e11d51483640f87a70a39200640086eaa4170ccc37492099fda069a903d0890d3148162f5826ca4071a946855201824a063a811d023056947fe16291fd861e09aa7e6c4af07d529fe2fc8a7e891b0d1c2468fcca3f71a9437451f9852e1dda270d1f907d1064e18e84e1017604ac0c951f98f4a1cfa3dec7bd10591dfe3bf881e83cf15fc0f351f7903a1e941f551f584d247ce121862083cb01240f24f0582761a7c1764e4d83ee0a2a71fc72f0e9538e67828e3f00ca018c71c4e3f9e0a39340308e3e9e0b015402b80591e0947c62ba803f03d13c061da8f00a3cf15c48f35135807244d4814909aa3df01bc7fa51ed8b3207ca8f5c115054d47968f281eca3d3474418d47d980e21f628f3c59b0cd617423c2c4290f09206622988188b7f01c42df50858b1a42128f2c0cd0135478e02281e88f0b1e141a651e18cf20a9a77ac581009a3bd28efc20b200608328eec0490afe0af40f551dba2160f228ebc249063547462f382488a77152c29d8698a34300a402991a0a38311bc1d590c8a333) (ReplayFast.packedGroup 6 0xcfc3c692dd1b4a015c01387891baa3a146ec81f304ee1d6c39389ab2122472c6a549aba2be4b546e048d5912201cc6ac833f0f1a4b746d28057004e1e246ea88d51b9a0ec47428dd9215a352c6f491051b91235644880771355224619f878d25ba009c6ea8185030e000c012915f1b824b5444888d49357059c6bb48d59b9a20cc4d548919b4a0c4483b90f5076237841788d7705b223523c6c0090006010c9688d608e3b166488641bb8252049c4aa402780fa375438e802706fe0d7444880270e3a37541bf835d1c020e6470d4027804e3742029c1c3008a0092015c579008e3d02013cdc90e3a1e34013802b008e364c02280430f1236346e090db1ac206ec6ac805301161c6c819875121de0d3a0ddc7891baa06040dd4d938f1237540c080ff1b8235640ddc40f1bb2161c32d91bf0fce40cc3a890ed03760352015c71d004e00ac6ea8181030e033c0dd902921d900ae860871c804f1e3419f871d00fa3754013802d00564b747a38d93046e35ea3c6c78d0e39446688c89c8a1ef0a2407c50ef8252074a3c6c78d1b8943b61ed83f51b92422c6e041bb8f1237541258267037636326f4c181030e37a23c6c0591baa06040c38de90f1237540c081870f1a034406783db07ea372412582671b82422c6c6878b0e1e06ea3c6c58b0f1206040228d8d0f1a011c6e090db0b1643da3c6c0d504961e340dd4de9804e37a281ccdc5038a01c48528185030e009c0168025067a37026f4c02d005637046c683f504ce035a38ec71d1b8a37446f480291a9537a62c5839321221e2485245938bbe1bbc334865283e7164c0f982771ab11c760018073062a01e41458077002e1e246ea8da51ab237446a58d771b92163401483a5220a46846ec871b0e321c742ef85a520661d643f689b721de37046f087d71bba15742dc86552179359681c86d6914740b436b47899baa1e246b28d2c8f131e2402ac0551ba11e2626984c911461e226bdc0451af535062d085d09a63134c26484189a534aac6a08d29043634c2385c70b232135ee2bd826703d135966b280690422454c0014d65a5c24ba410890ed1aca35dc0b48dcc9acb35ec6b281631bd14bae004803b00054ba66e8821125d2369410d8dbaa5d301ac8b88002a5cf019c76852e589a6132490552e389a61324001920b80ce482a970c03d10654b7e18a8181030e034406a804504d54b760c28187038a01e40124a0984d6134c0c084c1030e0354067804707f125e64bc8b0f016a282296dc74d25b3141c0d347878f0e0d3296bc55b043a16e2969c4eb064e1b5a6c3c1430d4a361a880c07922014b167f0895ca557369410e8dd0a41701b420a5161871a44a28a4c3dd0f3d451e0c08183037120461c88810a123000c6a590911ab203f46e4509180ce424469650e1867e104a4bcc94f12fa02ec4bc50a3862a061c0c180f9081e0a32742c56f0cce166c2e74d3b8a0e482a69ac0492555224e02c90a321c12246448839f074a37e2448cd3b072e34d242dc0bb130d02fe02c836a806306140c08049026500162ef90ae8007000c6dd8e85017e37440018dbb1a960c540029147038607141348d8d1b4a08c401885610442163442d88930b7622443f387e5017640cc8a4834d1b8a0ebc6e05147817e37440018dbb000a451c2448185030e009419e833f077e02fc6e880031b7600140499147808200fc01e8dc11b1a35841108f5490b706040e1885b042e3632745c33d067e0f12002c3a11b91000e05f8dd10006001402a8d2d007e3a2a02ac2251b75001605f8dd10006001402a8d2d074a372202ac0411b820e5c6e44005817e374400190db004e352c269818109820014020803f007a37046c68d611b920fec4db83e10f161c3c0e981251412023c5254005817e374400180271b9a352c6968005228e01546dd5147a122022a86dc55f0ac237040268d8c82bb16242dd40558e361d4481980551b8226dc6e44055809a012c6c690871ac100160c2818300b2015c02a8dc51b4a35dc8e0846f02ba0b9c6e08dc91bc20f842c48004a12304046e44e8b9b1a08846dd400380063732419c185030204ca1d6c185030e154486d4003800602fc6e88187030a0eb401285410a9e0c540e18269038a36942c68d8d042e3a2c419837f06bd20ce6e48dd1038636340e28da5042e352c8488d2d0466040441950919ba2070c6c681c51b4a085c1dc823111253a2e6e48d4b09a613046e083fb072e043432a8624875b37246a584d309820cf46e083fb07c2240205fcd4b0006134c0c284c1030e02fc1d68025067a0cfc6e08dc51b920fec1f0838111ca3a2c6e683bd1a5a040441f4e8b867a37042a6856f0cda188436d8ddd089a23ea742c1711a590eb61d68dcd062a070c134854f017e000c2b784d309823a141fd866d0c493a161db835e875b352c0e18d8d00620c54134854f038a02fc001856f1d0a0844745837f0b9a18946e49091075a0eec6e28d2d00b24524080871901153a2e0e1831504d2153c2b7866d0c4a0d7c8484e85817e451c6968e851d163712742ce8507123722742d1471a5a352c0e18d8d006202fc001856f22921e0c8b08dc11d0a37228b0c3bb06bd45260e28da500ca16640e18d8d030a060c3ac909301ca0dac6bb845b02ba0b246dd82132275451e6a581c31b1a07146d2831504d2060410a889110b6)))) (q (q (ReplayFast.packedGroup 6 0x322409f8ac6a627138c36b4819853e1a02385c70b103124ae16082c3009207a2494c9291256155a988c3d50bd14c3e14e8024a61b400480a930b853e155a169c27905a606826b0c32509d6358491953098dae138c678530789ea0672982c68305894b5635892d4a6070914012530183f203c414852ff8996104a97ec28d25f20a3a1e8c3d107a6092233dc6c90de613542d4867b08e61af2149c24505251e0680a8781063502ae051824901560ffa97dc04521bd4be6038820ca5ef0a7c18d52f5867a0cfc1df52f381c2069a978cc2101c22be2977c53d0a721af2976c29f0589485690a82c4a5d70c6c80a82430aad43861a090e0a5d301d43fc52e780360562972c0671d194b8e0358206a5c3029c12452dd83c209c296bc5190de54b563558556a5a3090c89252c78b9a19ba961c505034d4b06066826ca55707546e682bea543050c28281a4a4a317c4928528f83ba08e2919c4eb2505160e1a98582a45f1f1c275901b250547ee8fd86d6a42b0c3c13746858d0a453a909c195057d480631d863f0aad47ee2718cf4a3e3075411c51ed8a1e10628f2c1e3239708fc135464181724a8231ec63d0c82155a3c2c42f0f09470602191e4a1031b14840434f870a0d3a3d6c3a70f5941862c692d68adb15b4830410d872e0432250c385094140a62be9028a37f0cc49174e85879e3a126e8c4fd1ba146862ae815ca25f016489751918a0a4b0a8c6c31f2401421610d9084a31301bc8c644438676110a87cc22121f10a660e08298879b0ce41e6476d86721db23bcc3390ef11dee19c877aa2fb0c8c85650a58a0e429281cc32d2071457e285916883230c9c0c8514589da46ea2c9c5a30b2544fe03291eca273138c9194819806e2062894c06921b1443603b91c09e4f145c79348918af622423c4c57d0f11441619f92dc9da7013476950f7845a47c2864c0792191159e0268566a1df1b1c0c086e10c32181c26a84450aad43b61998fef1fd6141c85281a50d3e04ec24050db83f6408285cc4db084a148a856c4e92581429619986e8a1470c9c27587311fe2063c90a8ffca0f3138c0938327031d41de0fb82e8a073140c8fd502986b213d49474f4789ca4a0a7a0c5071fde3fac0d282d10dd125fe274897e9e4f03dc0d74e859e4e0fea706ce0d0aae1b2c14f90009c370a746e44e0d83f619048104e0989fa137c2904e01829e1fda259cfeb0dd61b9c25982d50eed37f60d38e3f021137d6282813f034937a624885249bc31404362852321021f3c3168fef2076036c0d34ddd879e13cc30f83fe9bb314846ead07f0dd1374624590089b9b0c3c0ea826a9b930a3414780a1242537168fe82c0832313ac0c84dc192c60ffa6d2c429020d364e09e81a09aef06446b0c74310421b5a6acc07121a1258e4b184189a97012c3bf49ab8e2e069a4bfc0b70321258e86980730825235615f8893825a42fa165c2cb04f12246022826703d90fb61f683f109a91e862bb8004869f162c2af90e5005a1f9c3f2903321260d3c24780be86030c0c18087a08f5b157c0de913e8f13012c1b0475b8ae61212393c13f02822b22029c185030e014a1aec5772289009e013835d1a590eb61d68e0d1c120e546fa43ad875a37f41c48df8875b0e0c1c08e1686bb4bac6ea872706fe0d741d6800286bb1c9c1bf92eb06ba1e246ea84c9099e01b4046806908fe1d6c84883ada1820fd41d6475b8306258c4bf813f1aed0eb66ea83ad0eb51c9e97592e501251c6e2b6871a86bb1c9c1ae806d07661eb21aec72706ba4b9c3d6d16f00050d7639383b925d61eb46ea8181030e0d7497147ada5c60dfc3ad478d80ce105238dc0390e351d6e6c68dc100721d6a393c0271a591c8630b80d08e3b01cc85143ad8302061c1aec267019d07ce00c90b8804f009c3c48dd503e637143938dc90e3a1c846ec835d000623543d6435d9baa0eb438e878d03e63714393835d1b821d6e3c48dd50302061c06880cf07b6092c1338d8d0ada1c6a390cdd50e3a0eb46e4878d03e6371439380590f1206040c38591225242941b48d4b01fe1e3c1ae80cf1ab240cc3a88dc104ce45f46c6471d805237a46a543ad9b921e340f98dc50e4e009c3c4875b076e370401683ad0b3a1eb459343ad83e6134c2648721075a104c4488dd48e370d34814908e875b009c3ad87210e360edc6e0802d0f1a07cc6e2872700b21e2426984c9075a1c7404587190eb2424c83c8da5082a1e240f98dc50e4e1c744498dd90b2240e2449c187030643da38ecdc91b8a016426984c9030603fc6ac90d3082609cc144871d1b491c860f984d30992104c3c481f31b8a0164393875b1b92009c1db8dc1005a1eb43908de10b2a1c6c852818301fe356414490d28e4337842ca8185030636943e68d770e42116c1b581530f2e0b243af913a8f5b37843d680ff1ab201c40378da50f9a35da3d6d1391bc11c6e013875b076e37040168dc91baa07cc6e2872700b215bc3c484d3062a130400190911a960fec00c801701164b1c1f0871b0e32376481987590bbe166c8c4834d0aae1eb41348569045237746dd8da50cea165c6f0475b9b9237540f98dc50e4e009c03e87891b9a0f043ad80032122352c0149129112637646f088d58b36224626984c90b2603d420a475b9baa1e341fa90c08e4f0e346e441f391aa0dfc44880731ab2) (ReplayFast.packedGroup 6 0x1a0c0908ffd20363ffa99cc4eb064e0c3c6e6900d0bd64da28d2d3c503aa4ce490c82bf0ae20654096900d04e21a4c0e382410cda15142a891a4a6734f140e4830f053a3734806856f0cda033406086210a9a150c8d2c025011a173a33bc06902a50fde44c81d5045e4f1411881b1234a0fdc90c82bf225a19da8d4c5c30aad19de09085710d06060c1fb85b100fa075468d8093076a17341de87010d921464746831b0d26036c11d86750cee1bcc241862d0812135426b91a90bd609c405794050206298c53693fb0e5946a63688815103a1d9c389827f0cbe0ca464843f7830607241878313053a3734806866d0e02146474680670142430c01283f7201546960ea822f278a08c403481a90356024c1da85cb0b9a469406c82bea34b3734759c4150d2e46a244ccc2128420a6c17493af05d650ac0dc86b126524e8c44c806f02a23acc8d28e4f27da03ec74b51a5a85e4ce48d24eb39c923acc07d8e94a673086410d93bf285d4ca6a168dbe91330a6c0c0936727ea405418d88990d5a1ad40a48479217e14fc99c489982aa43649d682c303c640d2358c29b03024d9c34f889b11324dec5458d3b16de1b2496a86b10d561bc49d181e328464ca2a17c2191c5209dc72d542d9b4e0864697542b85360ba40c181a9028a052c9d78b6b053650ac7278dbf1eae3ad410a80fb06363cac1308e96a8570a6c9ac54238aee09c29acc92f01063924697821306364d647235421a842508aa14c59d0de5509e84190d304d9508ea118b1f17ea509604182f71c9d508e649941916d55086a0d941700d2019c9788c931d6a3aa41668eb2a83f0dbca0ec50f0825506ea0b8069278150660f882f71ead505e8c0917101220784a0ac2bf28270c3c13453c583aa00f401d93c4a723143c9c854118a261aeaa07c1e30ae20b02a06c5ab00e2082aa05c067280e0242a04c59d0d71501e00580f8a80350045fa540583223f8c081540383e250020a1c505066640e40a19374a80332445638c9727ff0cbc9eb53fd856e0c6a725c0831c954fee3db927aa75f01a49d78090a7f30bb42d5820b00e21fda9d7c1e1275d4fde103923b00ea1fda9fac1e1025e0afa725c1f105ee392a7d4c0c71f514fce9d6806902b14fc601d82688ddb1a7c37653efa0064d340c38027212200942f580cb25bd36ee6dd8eb520e60c6a9f6cdbb1d6a0c6c9f5c06f21054fa692c882d0e9a4ef29eac23f0516408406d862d27aa4b629f3c1e31b894f969eb8d16a7c701a403381aea6b70a6c7278dbf26b60ba4176806b1d214d6e14d8183029605149ad53e180d60832820c23f20821c029add18126b53ea60ca80c1261e0afa7c5c0e11d693e0e74d8e5701f63ae232bcf9b1f2e195c7cc41cf842208c481b806b0e4643447c58fa31e723ea42b685611f06073c020875101261f9c706c37f0b7518168f286051c194f7e3658556a7bb036479353db847208c4868c06b21a14f66118872380d61c8a331c5b10cc54f5e31992f327ab3fb492c478580721e129e9c5eb0cc94f4628191bea79f43cc88b53cd847e41028f2c61123c94f2e0638268a013123c80453c9829e0bb29e3c13d05b94f1680693c3861e0afa24bc49719e14f0603387f6a77f19ac72c53bd8a0e11429ddc4e707c61b5a9dcc07525094ede0048206a76b033427a91baa76744cc23f53b1a4c240dc103807509054c167ff8ffd02424c129d7c03d057d4c7e28c931ea75b0a7408982bea7570c3c16253a98d661bca9d3c1ef05dd4e9661092f315f14e8e0c09213063541063229040a7432a747a38ae2a6fb18b49be539f89e646ea9a3d34704a94e760ea82708c9b1934379539b8bd6096a9ccc42919994e5e15f831b039608ec12a53958dc24a949c9c24726214e4697f847ea71f0dbc1e044b19fde038416984b1034d4e366108af9258634129c5c6dd20164a929c4c1db057d4e1e0ed82c6a70b072c16053238c9a0a342d592d699df2f3c7a38ceea63f4c8c98f92d6a7071b6c1635381a29a0ff29bfc1ef01b609e29bec0db22d14dee58f80e115154d869b0819ca6f30dbc20b4e1b861e386a9bbd0a526eb3fb40d24f05a14a3c140d2536d8a2e19149b65373a3324dc625d84cb08014dbe0e582c6a6db03dc8b4536b83924c3a828d25920a24b629b4c0af1aed4d9e366824306350b4e0bf8fef0ece0b4c3bb53658c5a4d8e06d8e92a6c313d466b52f38a0e4bca259c4b304f54d7e316866ea6bb17cc11e8256a60f0334983535b86360afc9acc1e1217d1cee39d874aa64b03cc992535783aa08c29aac067045d4d4e27586d6a6a30a543bb534f865e069a8cdc0f523354d360c2829d200103c62758327268a063a075c0f101d54d2e35982eca51b04bc94653499d6a48ec7ab534783960afa961c0e1065e4b0a9a2d01b1ff94d0e3b2873ea68312f40ce533f83c2430a99ed0d300121afa99dc69305814ce63499328a4270984909533780ea082a99ac48f19e14cce34982c2a66304b40978024a65f138c93d532d861e0a328e4c45323914cae18782b704d14ca616082c303c6065c8058556a64f112c26a532581da0092991c20f0ff201c4746532183de41ba98fc7d90ff201d40d7403185860b04018831aa63b08ec18d531b9a2a2f449178a76a6330c3c18a8780a62f0c3c16040eb81d60092964c34125911f7e3ef82c2a62b)) (q (ReplayFast.packedGroup 6 0x6ac9fd86fb284a0a6c53a89ff15fa4e8457b87390c663fac3b3827b0dce07bc9344a7594ea038411e8323016a50a468c8cf509ca3d1c7f287390e7e1d9c3b2827f0cb2096aa14d2f30e8e1cc49ff8ceea84b4fec57c8a75047a0c8ca1187391e8e33bc9ff8cf4a8473fbc25892f3192d2f3e0d58a9d17021bec5e793ff0dea2f52a10c5ab0d7129ee3a0882c94eb29ec9ff8a74a7cb347c9f28afaa8332f5454e93ff179d4fe69bb92f303de4fe29a2d3452465505e16592f2a80b4d0c12a42cb8e8e1d2c38487690595500e1108f5ea7f70cbc1988afca3af134405483d523ad4fe69268278a7ef106431f8557257a4fbe2be83f8a7db1ce41988fef25e54f5628c900aa78b166ca1452878f461cbc1f5810707964a1a9d7c4e5275d4b7e86980092185489696f8f35244a39629e0c447090d4b7e96f821d04463c8a9d7c127031d4876033806b051524a628b900a91770c3c15c826a898309c415e819c839f03ec72741ab835613040ea81cf047e4874806826b053e186c30f86db058e44248aa828f0516007c00241cf835613040ea86fb0d8e1bd40e7829b24320afc90e868f0d221b7436d8315038e090c13891311d6e0bb40ff855712521adc45d893120160cc428993d71105073e0d584c10dea075437d86c704960aa48a39015275e186c304861f0db6486498b82c7053e403402191550026007c0e753af83561b1c2609147202a1bd40ea86fb04960aa46e6826b1b8a09c415f93670d1e1a4490980430266008c00a81cf8aae4dec2d08d151a3a08e46108633039d4dee118822f0b8a024a971d1172782024296fce47042e3922434c12724f513060d586c710d2451c80184c116d534a609d8f26898306ac43486f50df608fc36384c103920a7c69492df03624b8c14485a7041a006403a937b035e001425c93af04d54b8e363934d047e40ec97e854725c54b7e43481ab0df61bd469486c709820a7c0e4934d047e06e427b935b25be169c1068019275e09ac30d8004a75f0a7c0f182b9000a1b829adc1e1279534a611f828b01ee34a2971c0eb03c209a413580cb22124e0a96fc23f20764bf42a3919aa25b07849f84d299a3a4b9457c44c1a69a08fc18d8027212217ac96f826b0196070c0f184c11a524f1402a4d29a042205c69444c1898201ac593820c8983009c2f584c1030e08fc1458067254e0092434c1ab0dea21a272dc011004604ca434c86916d528c68c0803d2259226617b8c9290d306ac43481830df6226414d936718424b8c72d93591a3a28c468a53598b4e194a971c89905363adc9d7814b028a060c497935901064d6a44ccc2119264fdca0c486983561b1c37d81b90302226414d831b25c6396c83993c510d14b8e68e937715f12266a0082f71842500c7ab92e311314f162d093eca77f004c10353778a0e0ccc14d82eb1d6e1a7c09d9376a6eb02dc0c65339864e25fa991c62d24b13ffe1938ffea60b0dc420b52f9a46a3ea698885569a5b0f3ca0f46058666141c9ba925883574c140e281ab047e181469681d5201a07e40dc892f1f5134b630281ab260a07140dc818125f2080410190030d921c048f2892f1a594be60d58605260a396c11f91df0e022dac322903b25fa01c42d08af919260bdc09e80831c7a4d249a681529a5b4fbc36586cd0aad015602a8d2ca3bf19448ae85ab25f9410604182f71cb921ae3528d3a8c0b06ac98281c5047e346c0c181b12082075499c826b10d618148228700a08306ac9829041030608fc36493232006477c97c80751d194e8e1c28e6ca60b06ac9829020a6f7002400981e304d609a430e80d0a60b19443228700a5cb0ccc9ea514380ce505a75dc40f09053ade14d82e89d6712ec0ce4d77827a38ea46ac06925c91d1619393048e43420c18d46b1864e13ac6bb43f78e4209a21aed3250fed06ae68d83f703560754358835d053607f490c82bf0d0606e40c093f5032a065c096900d04e20c5c85f85eb228622ec441900b12160bb407084fb09c604ec0d187450da10d760ea903711aa08e42d0904b00e206e41ae82bf281e0654138866d0e021454759435d83aa235411c81b9061e3734806866d019a06541ae82c691ab07540e2806b278a412c2a381b91f52403418788d48d63346c0d59339036229da0d5c3f7220206ac72d889905361ac42d0940f041601c49df4e7b9c5239ec0808eb68d6306ac1fb8c210372396c44c829b1d7601c403a82ed0d6221a697888689d7706e472d889905364fd40c091010416151c2d585a705da3aec9a493a3063641cc85f812d033a12e425e841c9d7704ec0dc818103de4dec545832f03421d2c3b48ebb1ab64c7413c4ebb8416169c88088030a1e439a44cc1ef04124984103923b0b4201d444c8b1f17ea2ac404182f7027a38f244ccebb11320384a128ac6a7db503c2e853bf8ba24da6335841690d338a44348eb4a69334bc761cdbf044a374a75dcb3926f63aa49a482d11d8538967148e2501fa39520d5c3f727ee0a6c9fc83f727ee0a6c0c1910100ea06a40d58145041615142a385390b4e3aec18d90bf03c24cea8d2c3cf08393aee268841c9cb701aca0b4a31810618cc72d48999c524d24434c2251d750fde68d889903aa08bc11891a50372060c99c886b10d228c41fb829b05d648649b3859d0cea15c42ab533983aa0c9c99c9219057e) (q (ReplayFast.packedGroup 6 0x34c9639298a71b0604782828d03f6155a9c4c13d1e2148f68cd828b24aa48f298ec083027a4c7439a8172a70f393c9e78f08a70b4e14187829d051e466c0979386a70b0604252914105860b0409681dd2336155c989c1fb052129ee53d86ea849f093c68d51418d9a45025d8c7010d921bbc18d8b4f850a0baa127cb4f05a61914a02824f1762084416981b9053606ac9c2868305860b0449581c3009214fc9895385a70a50129aec28305d1093e1278d1aa637057c78451e38c92193c2ab424f849e2d3e0d5931a849f346c1698645280a06e45a7935d14ee1bdc16981ab268a478c1278bf521bd478e10886f70306478a9aed38928092d3ea0282d3037206ac9c4935d14ee02d46b08e970bf222649b68b4ea7131a0c9c2d34514ed4c767f593230d8a0cac0bf8fef1fd64b6416b80db0eee08ec147424fa1221a0c19286c305a605f405a92331ac235343a085eb263a0a54187866f051a08a4743824f23a20c329aecbf514ad4d2ea108290a6430b0c160804927b94c4e07b8f2725524c260a5814500494c0618792f781ee3c9c978c20d00ea0a2a931c30f051d2ec6169829b03722ec416182c10092498c5b552b785224aa41008024a4c7036483b4bb18d062ec40fb907724c60bac0a78532a51b07dc9bb5263a0ee06a493e521781ee3c9c95492b085af0cb428390a505ae06928fdcd1d23a21b9a8f1d2b7051e0a44954830f062e4c5c161804916d64c040fd81dd125e00943c08113022e06bca088680a3a334741968c929e0b1b2c97b4bf5808601141634bb197ea2db2106c20d051d295e86f80cf00260914954820d8516169c1064a2194ae288405b8bb09cf7029c8e84a0f8106283a589c0831625389628c86f31d1a11ec20b4d199c4a39ec07d80ff1d31295e05a8a5691ab23540494cf589ea4a3260fd18122e206725fad345141d2f3e33a85d90d252e060a7934a9563111c26a44a5825e4e22169c4a5184206ac16986fb0dea506411e8ab095ef143c8d24ae383de0ba2558d3fb285e2be23fec7490e6e05da169c2d31a3512c616194490953422434942d3895206c4a028325184208f436182d30ffa34542f984b1102a4c22258caf9065e05fc9788fef09621ddc0d0938d19260a5409d934a8ffb1bdc16946d98d06048493d44b38832105c1ea9216894b06c425442d5a892478c15f42d3895206c40d582d317022ac49fd84a5064a0b5414d84b315fa346467a85f309c61b5c40a881d1fde1d9436c935d0d064e12259c2d5064a08f49fd8bcf15ee2b8c2f9863309c64c8440a86d685ab0b54a0044a5a7f64f9216ac23d27f60c9416a8afd1a32508c2f9881523f50b5619286c3047a0b5457b85f30c6612cc3fe881504fe1b5c3b484a5105646fa16ac17f01c24bcc69d87470e961c243b482d504f12ac60d582d31702308c5588c25183e0c942f98bf5053621ac605881526252fd61698c1f03562e0461185f3064a498c5588c25277a2fd2169c2d318424feca02823d15f234745e7c0e127f121ae28383331e090b4e68d81ab17a2308411e880f19ae0f3c25484f505a646ec0ce90550cd204bc3bf941f1a3a4bc457c8c9310d63412169c3250d8612a40578195047a4fec25481811a3a4bc49d28af919260b4c3a3817f179e1d843848dbf272d3c167f78feb1e09512615f857f0585511e34f8486a88b145c20b91d70825510e1ea8628a68f02bc0ca9346a7ef0f3c20c863b27ed5106a1e92f2a85f038468e942f249a4bcaa1fcfef2321095e160831b039608ec12b5321a7f61b0c7f5876709661b9c13d94010d3e4c82931c7471fe21b5c2718c0a8db30c94070823d25e6069c0d08d19094a04ec2f98eb70db207bc9318814970350645c0543d8e9a0c32a1ac2c10af624aa9e4c231047201ac82543d187a20c6a9b7ce3f020512a62548a7694eb01244ffc117026500c6160803103ba178c31247e189e6184c37044a982fa1f844ff943518421bd4a028323016a08f49b793c9052a0a6c53a87770d8a12a468c92830e7e1d9492185eb0bea1b842798cdaa877006c09954399eda3dd432d8f70a63b4c749e45437905a1d346fa54358df61f82a18d34304b550a60f782ea8ffb17cc3b087fd285112ce198876709651f8653b8d1b184250c44ff9405016a08f43f0829b279150ce0378152a86350c468d536f86461ce43b0818b26de09529e4c32305820b0c0e58121279150c6610817d13fe1b0c1939405016a08f491987390e7e1d9412a81cb05820a5414d87770dee29d2a02c1ab17a11f8611e80b5064605f436192330e721cfc3b282550fc2072c64882c106524d429e4d40503154dbe090936ea503019c0485269808e437a7fcc513035d27fe4ff86f524d127fe4ff8a7699df0a6c9e449ffa4d227fc0d58c2125022f4411e86fb28623d1c9418cef19ea129431983311ff246faa18c23d0e721d9ca17cd1d1a2a50b6198863304fd4a060d580db17a21bec0c192810fed4e5e14a9396a50302d4191823d02fa1b1c68e8d1519e21b141988f470e721cfc3bb8765052a096c9cb85eb0bea03648988cd7009613cc940542b885e042aa14c7e101fa1982934d26914ed509628b9168a4d349a434193451a35505e2d486b8a4d31a0c0d5926917a54e861bc8412a4d33ff440f874120f22eea5e7c6c5282d29d61948331192d27fe5e78c21047a) (ReplayFast.packedGroup 6 0x451c80a819517ea372416381dd23c500c6127824d09ee094437085eb035606c45e8815b05a61b1c8a3901527120c6c16182c1094a00c41228195025a072c02882bb1d2e0f3c1fd8f6d067a419407e81012336023471540519a2a24bc012805103f2197c31683d28cbf197c36e8ac7192e141c1999259100220b407e92da8dbb2be49f48d1c8cbf3a5474f82590ec21d8c7f587ff0cc2197c217855d104a47ea128c24f049a056c3639147202a094412784f7061e1b6c169892f272d094612786db0d221a3c0d5824d03622f4427b815b05a61b1c8a390152712450418d84a5048a094468a8a5701a63dcc9538f6d23c619647ba42bb8946125c7b74251849e1a4427b82d3035624bc95281fb04a2067469a937b046208bc874808d1ea109460578195049e1a4434782d3125e478c169824f125e4a940fd829101b6324c57c8d1d23a234ec09e82cf176205ac76d424d82b6093c8a3938905a606ac0dc824d04a20c3c14f829d05761b7c363901501ee145c145828f2016001430c81dd0ade03541638239007a48f215dc6e109e603545108d1517a23a742fa8cd684a3093499082d2849b093c16986db0dba093418786c7202a145c8059396849b093c36e86910d1e1b1c169901501ee145c80593130f01056e12782d30d8e451c80a81ab113236f46dc8a0f09ee06c415d815b0dc250d414a830f053e0a74980819d1d2e0adc09780b91e5609441268c790c322c4a63ccad918f2336c195943d27794c060ca8d7b058d056e0d5824f1132283c0d882bb09ee0b4c3639147202a1a3c34886db14ae065416a8edf061e0a740ad8cf516274f94147820d0032478a0adc15b2766393c0a9931a94af067469a8e7e85ab065416a4a0f837206ac44c82d326024e147278b13141e02d474b8a5700860b529f2c92f23354ece009800901a54e165189384a74b007c00880cea72f1b84348868f23c60a340fd9394a627478c989538d8a0e0ccc0d24f4186663d0296cc33325b14e2637d824ea70f17041b883c2a70b1b4c01f82be892f125c65b5361a1e6423244cc89916d54c0e287900a85270bac0d4814f028a0a4c2a985490d6d0a4e14986b70aa24c0c78242938a8e168c1498024a6ab04ec0d1531d8a260dbc07b8696a58f146407b83cf0ca2106295bc24501863662931c5750ae20b1a924c36f244b143c9d952098c5a0a4271fc141027a2bb26ddc62d01b60a425d8c1030d7b38fc0d045438a96150c35e4b4f829648da40ec5770c45203e2d586bc84bb1bbc5a7424f849e346a12bc24524a9093e169824f0302095c14d880f05860b04097812d0386097438086c9063609144978025040249245d0425d85360b040e182c3032a04b409782d3036206040d586f7103a09743358bb103ee41dc0ee82eb046e18f4356912897632dac5d89181222e48da5d8cd1926920a1c18d425d85360b040e1825c901f095c14d82d3049e06044078bb105a6093c0c08257101e36ec335869305360b4ca24857f025e065490481f7046148261698b6b2412080414480911a31482675b9117244936ee14d8675169e3c12407c2d31d0636ec4074e83838e07141464dbb8aa214fc349480f849e095ca02829b03020b4c0d58dbb025e33d4a2486931e0a08ec4078cd69b770a6c12e812d28921b4c34981f70cea0baa648c57b1bad2e86100923700de0a4240ec29b0a7e220c498928d125509768cd92b684af346c169825d0e021944127825d0e022e84a0281810d9206c419282d31926345457c8cf10be60cac09e84e30dae205440e8fef0eca068412b80db24c52e86169825d0e021944127825d036250145d082d3061e0a3c1468071209206ac8898e8319252e86a0282d3049e060412e87010d9240540d881ab22820c6c1228dbb1742188c3498c910cea3a8e28886f2974314fc5d04c9182ae3a0c5638c91191217cc09f8f109d07345457c85f3271136ee8898dba9cff3dcc79582531d2d36ee68a8b6b0be622647b94ba1894a51242bf812d21d2009215dca9d174204f4589938684bb0b4c127825d0c8a06c449782d305760724187829f051e0a340389049270a2dac44c8f09192604f457c42bb83621bdc49782d30302450416182c1025e04b40e182bb03ba4e34122802503f20f4e8cd829085770b0c09081ab17a20c941698b6b11323474649931d15f10976169864504b90ae692c83330a0e482212ec24f036224bc0d58bd105a609740e4830f053e0a7415d82b9051e0a349b08071209236ec1e992c721fe15dc7518e7f02c23a0a963cdc9007608e42e4869287a70c3c147828d00e20a740e4892f0bd617e466b84f519ea449470d83d29b770a3c146807116d64bf444c85a11d2e3cac7b891710447088c727425d849e24bc0d58bd105a636ec252825d025a065c0ca8d3521d24b1c9aa85530a821a4a9aac18122820094122831b271a15dc6eb52c78bd617e48dd8cd687a7009412283d3271a15f420050e983f24d541484dbb835606c45e8818116d622646df831b0476203c66b8cf50da6065469a8e971e56094c7b9866d1eda3dc407e82171b763d5a369c2bf289207a212ec24f03562f449b082bf0396070ca2482d3030245043418325271a4b1c11d86d321d209729b0c0af01724d82963c2d3049e06048a09449057e070c9c68245094a06ac5e885eb0bf2335c27a819d0332))))) (q (q (q (ReplayFast.packedGroup 6 0x25e405b80b9140552f62bc866e942b1b5c4c28b5512fe28529c0d3810cdd12a625482c091e3137426f84d914d1124e4788493122152ee0e2822ea9734e1c82554b78b9a0f244068238a96b3f3c7eb83931ce552ce28a8e910de552c63c482c0a95f15e41ac410d9f2e3e347ae8f7f1cae3a6c10e810c8d571aac98954ada07e0692a55c50104be0692a54d2d50de507d636490b280c301840fa497d885a107c4be54a789322d1aa52c047009648527afc5870b713926a528f571ebe089472454a5a94a396410d8e4ea94b087410c8f7088e701cc2d4800308e60df2a51c5571d064d1a38ec71d22f14eae863827104d6010c9d5447388e645e2a50c495093232baa4fc06f00e23adaa4ec42d1951526e0c0930fa02a4c3c18d5499a57e2782a4bd169083212f41eb819d01a62fd61278bf521fe15dc2b8866ea92b151429c8692a9270deca34533b8386072499d54918c2e4ed2a47cf0525f1523624a8ae6a677154c2a0933aa9173e3472b83991efd2eb624c8baca9133e6474d82531e65521e7cb8e5707263e1aa42c1810a964b847825483865e4b32a40d23f12e951fe2138b3ea8fb4afc4c74ccb89ba136c26c8ccaa8f70f7c38d54798c86145403390e1004951de0ce80250976047aa3ac4cb083951ce24f946928e3519472b816b1dc551be16186752665491e2e69246a8db3c3472b815f1dc551ae3d38524a8d31244a33c49519d151967b78e4f02da3b7a1d4c499010a10b41d454638b9a41eaa30c4bd0825517e4f889d9247e264aa2ec42d084e329a999d4492665516605c9377884e4a42973c01325cd09d6197817f04e94d4e2a8853f0d313b6e05d85f51db549460c19459035d3ece40b859b1f65405e19387311fe206449a980af26ed0b6e8df901724a109d67f787710eee068413a82daa62b493c18d4e3f9c7e4c523b9c32b0ee5513e8399150a68f4d1ca278556a80f019ca038092a8b715ec0f645678ace07b42bd83f8a8b350f418d5457a8a250ca8f4c01b054247a2a2ac56f04614f2e0eb93caa87b0b94a1e54538076430aa28c01b002a03e2a27c1f3003e03e2a26c40f077d512e153831aa87b0464a17c67d054d39ee09e8e7aa85301d48245423833a47741344dfd81c237f25e9c33125e50a060928280941f283c5e953f9a30200f49fc5419809209a2a08c14f1e4d501622284d4a13316a484c53c78846042a3b9c7490ee64f1aa00c61725814f1e14b82f5278d4fe600a8136a7d314e42bd93c8856b0bd415a42958e8e1d2c3848769052a50a413c532d83ae4cb29f2c57d0d314f760ec8230a35317248d4539780e2434a9c4c2690bbe4e162bd8620a68f007400b80f895c714549a386470de50c2e185829515c609e2832d06505dd4dee32892da85bb0bd416e53778bd609c28fcc32923f14d1e28a855725aa192c3794931864e24c29a1c04302614cb60658268a64319fc22382a6a637187c128900ea6270a8c17552f783ee4b928e7c4b9239d4b6e0fb9020a54311243404ccd999a02dc536448d8d4a123293ac6cb054a0c6a933c01b001a0342921cfef1fd62882811c68909c604a4811523d8c5a1b92159c2f5056547ee11d9204a3c31cc452b51d186424942874ca57203644e2832c0db20c943360eb80cb04e142b601d80d0992f050464b507585420bb2832c1ef04f936f61188dbd046d409e813818aa0a3167c2ab501989e6184c8dd4f759fd646fa76dd243268642b276cc1f71c9a0a4412ec30f04b93abe0fb8eaf0e9a20b485292590d3e18b49334eaf8666141c96c81a501b604ec715ce2b1c993a560d1813b24d641dc377932c9cf70cac3b88fef05b606840f780db051538ae1879076850f0a1c73d4dbd807e49d213dc1ef04f536e60fb91d524d606a47264c97865a1a94866903896270be40e68b1298f308041454bbb85c20a2a5d8cfef1fd621ac1878a2094c708fc41288270e8e2882140c12914c509f6140830704f92d3e2ba82709627393c7578f2a958f13ac8c64a57863e1394095818e904b0c9c27587311fe22092510c33320a1283e89c8bba910708fc4414931a672406c928489986564a82441d1df0ca24082412c19120321b5a3b0c23f25ed1b76398818e8cbf013476c42d3a3c2046479342bb8ae21a52149c00d002a0242128c26d04d6011483a424f808a010c15f41cf992634743528d0483573a5c0e78eb480a3178420e4031849e1bd4169824f0d8e451c80a81ab00620a6c18d824500a213dc0d8825120ee07dc252829305760674096802500de0f4e0348d1885770b4c0fb829305360bac34f9077027612948a3824f0d8e0c6c122823b228240540d580af032a034c1619405254a16742d485a3046e0a4403e80db079e104c27d81030e561cb47f78feb0ec6068c9a38afd05fa1ba2128c0310536093c0d582d300a2451c363831b048a450480a82d504a10a4e44193771261094612781ab053613dc12894350dc1094612784f7033a04b4097829b05a624bc01292a504022e842d182ea82b703643694051853606e45a7914722821b1c80a815b04a2014483b81f70525094600892a5049b0b0c02482c082b70a6c1018eb705d606a42d1829080a30a6c9ee86d2806300c414e830f049a093c27b815b05a61b1c8a39015125e01440ce812f24790146127824d125e00c414e829f061e09440ad82d30d8e) (ReplayFast.packedGroup 6 0x4afc40f895913aa1d048be4a4b8a4a1f543978109010e3f94a2c8a4aa0c70ccc966497da5fe121a4b2cf3104323df47b68e551f2a0e7489a471f89624acc18990628e3b25f4a3f897a8e0b0594786460fa902259214ed4a70539180e7ad829c86b3417c1ac87050afa0b1a239c19720164cc214ecf6f1e1a39247ae948722423e1a086c11f0a36451c14e81b90df6145c07b80f303524cec870860f021a11cc1e784130e3a19b4301823725c216b478292bc8e3b19bc1fe85c30b924664309904b045d11ce307851721c24cec0d480f301da03dc27c84730cda170c2e48613209608bc0ed932526d61c74a224473835203cc07b866f046e08e438f904b03ba0a6c1768629288a1b34239461385363adc1768229206a0b02086c29d0a361bec30781b901e603dc28b9147023e128c30983cf082644049c0810d0cda3d6e72494a68c1f2fd486f410d879e104c88090e1267619549c0866d0c1e180c9708f05257a1a4c2c28379286a18341f8810c8c27476c30994a7293233ac7b68e550432089410585a11f1d08667b68e5504323d6a309c51b094649e42f4c51b094641ea14ec6fb023e184ca34850f21c24c44a5d851b228e06c42f48cf5079e13d414e84130cde08dc1bc92bd20e63c122f4c6130a361bdc0d8948d0a02047ca4c9311228e036c6758ccb0a461f3c3e88fef1fe24b640d385c105fa0cac36b85eb0bd24c32309d3110a36451c08f84a3251633d41e784f5053a19bc11b86130efe01c482a81b1032a434c83981f71e0a4ccc824946ca3af170c82545e98cde17242e194bb0536527c2f480ef253a07dc175828d102651bc18b937726624c0c86c45e9a90a4d1c8eb80f9014e17a2988c11f01b61bdc0f4928b293233ac37d8ccb0362523428085230f9e1f447f78ff125b2069c2e082fd06561b5c2f5866f20820a6c986c495190d07a667a83cf09ea0a7433786130c1e1dfc0f4819520a94a2e28d811f09461bec8ed907b24f352bc6ec51118aee4444314507b8cde41ec6ec51db97ea1afa820ce4b0baa24ac2a286929c9715c42ba82c09bb33e347bf948b1cae3a6c1f08101138933ae213842d194712546514829a99e273a14ec66d221e0fe208fc11f0b9a47c414e42df90520b7a5fec4951825294e24a849119d5170624a8d00853b047c2e6851b053a0f0c1e38239101a0f3ca0f849e853b047c2e6866f0bd6009c28d833f06e252ec11b829d0c064af4782828325c10a7611c880d23b5085626f84db09b2294a099c04d2949047e10a92790266047c1e1866f1d02416208fc6fb026649e410a86f70cda17042e3829d0a3606e499d88f10a2e03dc07680f3035243842098fdd26d6082c01284cb079e155c75b811f06c2431c1e082bd0912206434f8a2b106627ca515c4ff1bb21484198832d0fa22fec8518a2a90672de46178e4b193d0a762e385c10cda04cc93c82150a364ed41b083c10912127ca0f84cb09a2143c7ee90e10df619b49da8ccb0302036c37b81b12622527c9869457090e1a7c4198aa9053a2694a41897695532c94a418a90906713fc6ec8d3b06620cb4554429d853a1404945832b065e2ff214ecadf1596109c8204133a4f2085428d9395053a0f0ca5e8132853b49e49ca82150a36171c099c6fb03d220cc0dc813301ee0a74a225395a4f2085428d939507860f1c337849f0af2507c1e78360a72b171c2e0866d24f208549bb851b0df607a499d812d032a46ec1b083c1093e143c8708fdd233652142ab5279842a49e40f093950786011c0259414a72b49e40f0866d04e24c2e1358043278549e610a930b07860d5c025804d0df649e2985c2150a3617042e39395261603dc0dc5395801e0044a6081830a2e104c7ee8557053e475a9c3d2a50dc14c2e007801126ee0604097819d018e011c9c383c30cda171c985939517e94c2e00780112982145ca228fdd26154dde25c9460a64f0fcc27c52b38c1a12c287fc4ff1bb1201e9bb8b5283d307a487f47e389e60fe2306c29d264d1036306861306c10856a3d836f06e201cc2068407067e146c0dc91470df603b40d4910b28d24cec10a866f079215e4254880726d60d8474092bd211250d2254c00d2566012c02684f9264e0afa10ac0f722024cec88580ed06de0dc4039840d080e0cfc1bf866d0b8e4534254936b06ba1c7425f84f9261e0ff486f824b04c2085238ed33b081a101c19f84b1022e1c743f193de895300345fa938109f24c9c258804909514c9e189829f264d534e7868e5702ca3dbaa3dc51b221651eaa51d36b05860b040e19330a8f7534c1b8833f28f619bc1e488070af20d843098e810c060fd40ce812d0362528c99d919b290951eea69837100e60cfc2e39310842b3e347cc8f5d1e663dfc72b821528f5523e27a83f8a6231bec336818103624cec9889083291d4c4699d902521fe04b4998919b014e521498850ff8da643fc16354d38a36442ca695279a4f20b1aa69c36f28d204bca38543f8a024b34290833306561f3ca1f8c8e841f083c23e4bad86460c9c5d654bb838652eaa68c5010e2e068aa67c41f13b14c4698894a281af093c06b471f8a721c7a12fc50104be068aa66c27104d6431c187824e933b266444c899ca997093c06854c989ba137c26d8a5ca98f01c4a5954c589ba136c4ed54c38922126465a54c18016002407c54bfa522)) (q (ReplayFast.packedGroup 6 0xbec7b7414b810e105c2cf866d067e473c027851b03721bec99d814b091a17241f184a506be12a40ca82c3292e4a6428793b3218912a68dd8dd8891b021c20b859f229a07a42ea9263032a37620a5c51b0372105c8e7836f06e6171c2e6814b02ae534a1f1c30f053e3ea20a5c29b12560b5481a819d21b20bb2073c4db09b22d32027c04f0296146c251404f81ce19ac027851b010e052c334851722161a5c1e1880d03625332099c133101a4eac135889323fd052e073866b010e191431f804f23e2052c72483e3294e0d6a1f1c0e70cd6146c043804f0c7e0f241e384050c8a47c40a58e4906de145c0c186fb0fee06c42549469130603647c19327256509de7cb8e57044a3dba0edc55704864be2073c51b07c6128c0438417010e145c8b486fb009e06c41f183590fee40ec0ed848d23e2039c13b448d80ee4cec28b9169259219b48628419028e0f5c012930325b9103635d8b6516ba2d1c5bc8b3b091a2d4a1f1c0870a36105c88586f7010e013c28b9169260a105c20c83d7036240ec37d837306de5324a5b930328d2082c7c189831c9219b4136830f12ba27cc27f85210fa2428c4f8404f810e146c02786010a36021c027840d0cd2145c8b486fb03620f8a206c6690a2e10641ea9169259219b4982840d0792180633485e9a216105a206c5790c521b6c206880d001e012c97686008b83375429144bda44e1f3a258d04d0fed0df61eb841486b73e347cb8e571d720e9407f897a829748a4105814b0fed0a760cc860d05a9076e81b8e012191039ea5394691c9238049d8404f810e146c073804f0cd6191431f82370472076c3fb81b100ea03648258e0128e5013e07394bb0a2e060c04386f70a364b248b48419082e19bc26584bd09a20f541eb859f0b9a1724a318557053a332c3fb8f05221606c4923807704924c0c40c837d05221a0c90b8229009e04846ec907b257e389c5d6818f0e621d0c3e888210a463ff427f85c081cf145c0c180870a36039c33586450c761bec99d87f703620d6c251910b093e10541e1814d028e0d041eb8249004a3c141ab920086b7191428b851b06b60f8c34b91011c92529c4c18f83226251c21f1c0d506b2376468c907a86b7145c0c183c9078e3b4c202836f06e64eb425481590536056a073c517010e45a420b866f0b3e453437d87f7036201dc87a80d501ce41042ea85e906fa0a6c97e85710aea41ec67593b112c9039e28b916901aa19bc20b87f721ea4cec8a6859f08320f5c1ea92c9033e060c2e3836f0aae51a4338829f1e0a24ac124903504e634647cd8e9b1f3e3dfc7c68f991d72039c1f1858f066a15942ed8729107a14da14ed38b0dc109de1488f9b1cae3dfc7cb8eb91eba0e7c13b821d1635043600d800d01a5021e08686f70cd219ac322863f0c76021c37d91f10b7e0d6c208840f0812146c0dc8e4923e249e428d818301da06a44c184b10c06128c14e46039d6e23c428d83c7100e122424f829f088a121c34f8a2b106512c672d84f923ca0c3c18b84d5096229d4138435b8822103c20493b5199647c42df8e4923e24ed406d81b12982292c1ad860306c1292e72483c3294e292a4b5d2590dd6259c194896aa4f3070c97d4e5b84d64cfc1364a8989ee1b82043c10d0c7618fc322866b0cd21bdc28d86fb010e06e499d840f081252149a3928f1512523c27a88071d0a3b4c8148d9e9513332c99e8411081e102406d851b0b7e392430183590946529c6ec460383020f1c1e18489068a20342be8aa9058e0b0427f8121032e0c4c29084d50f9e1f4421e92890f6e115c54440878df64cec08682870c7618fc20784090cd619a40c181a903623c14043880724f208e428d84a30b7e180a403c3c3067a0d4c2ab4087821a0a1c782933b0822103c204866b0a3613e40438237047207743ec92010536396c258408781b616fc7248983100e1c74a538086900f0f1c2448806a62320341e14a1b80e2286a986c4c709a2104a985c4dd09b62d5297ec30f05364bf297fd037046d021ea64808692f3070c0e38268900f52fc403842712f1479606881e126153a961b885ae97eb0e7c7e24613830642ca08fc83f083e20ea086c10d023e146c7528617276a1bec0dc8e81079e145c07b80ed01e606a4870841317ea07542e4822f0c2640da5face810b3e185c9c085d517ea4daca074f5b868615442a386b908f9292e28d84a314953a967ad851b0372451c37d8ccb021a047c06d86f71d4a420c78292ff26b603bc8f2869329464384263850f2006530ca1f888aa5ff146c8a3810d1eb61bdc08f86fb19963a948418f0509460d6499d942721a603e400f80a9246a3764a34850f27413a9628d84a301b601bc0398a4b272251a2525cf8d14963a9420f89ce9eb7043437d811f01ee03b407981b103524c0c98691f106b2286c7ad92fea61b19b413881e3273a0d6428d85d525fe167c2ce92ad28d14c0e5fa80d0a5ff146c2518dd8a5f7071c13552bf99d6526294ecf6f1cae087c799528b89ba136448c5279a332523c97d83fc93a7277420f89d2a3b74cc49b594769f5f39cc78f81651f5d3a9e2f580269d4b25b483189dc9c4f296c51180b91c4e3a9c75285f9073a293a525c42d084e2b348318caa943748ec7489106810f14943ea872f297e4a440848a4b010e286a4eac4db09b2275283dd45f28fa) (q (ReplayFast.packedGroup 6 0x23ac6ba8dad1b5e36dc22e82d111b923ae19f858d11d636246c1916b1b0123ae16688de91af131c266833f090e0c4c17486c911ae23ac47b87598d4a37cc6db82cd1b1116362c68d3f1c1e0e1c6ff458d8b1a34dc1c88df68b1b0e0c1ce8d38857b1b2c364940880bb373c1cd8dc280030af4000837f00ba46642c6838b072e37da2c6ce0b070a37ea1a4c349070a0e3c6ff43499c1e0e6c6fb42bd845a374a02ec06d00020dfc7a44001845a374c4e4822704221d641898da71b7e16347948d791b3e1f9c819834905d6378c1678597227601746e38d5b00020ecc23790068003373c0008dc30b021212000c001007e42a484d8d631bbe0af486a43498eb236fc6cf87e72066424c36684d10632131c25f81c31f32373c85b8dc7067e16a484c87870af615fc6e18dcb1bae0d246ef4f99a126471c85b8dc69b3f3ca46bc86c903863e646f18fa91b9e471c2388dc71b3e1aea4e4c227045a084436387e51ba6369c6df858d1392377c2bf8f99206a378a7d4c58d1392377c36690851b8616f43eb85a31f37376c32d8dca9f3316344e48ddf0b7a16ec2af8dc30f0e42746e78dcb22d6196c6e38e8b8b4a376a3c3c6cd0d96070c19e85810aad0d262b1844d07be0d2221dc3df0aca1e1c21d409580d600fc113809493b710942f8860293af276c4f685f913ad276e2fa85f313b53a0e2af838521c9396e22e85950d4d389e15b91ea86db16342dd406380c611841b6470b855e1c2a5ddc30f1775386e31990809bc310c40708dd49bb30c942f986029bab140426e89aa9b931cc47f887a7026a3ff2652c1271ffe40bc65247fd827a114417a87fc9b8b01a48c74d9f859244ea6b2c2c90eb244ea698c599216932962458e08992f1404291907f21492eb60e682f91e5527365d689cd083e275a5d6c42d084e32922e0c4ff0b812716215843113892d7e0c6902f0a3d2cee26c84fd226e49ea591c13d065652aa57ac1d524292aa614b8c9694eb0a7c8f18e1a9497198438987d49457137c26c8958942b496483f8524933b192c28a841292f7181c892481ba2721a2440d497980e24b2a258d40d096125ae19890fe92cb136426e8b5e925713a49ba48e9863e4ad212bc0ef04ad224e15292a0907b19249c94833862a481401347b1866637823bac4f721dd1ca67418dc88e3f141c944460389ba3592300d10b224d17a60c2927489a715c49f344c389862304a41888e898712f4199833110f112f627f84bd0a41130673483971ced12a62488bc889270c9436a448d89ba137c439429d89fe1404548420991d6122c47440a38b3a25f2043c4ff0a0213f457a404f8926082431d863f0c8a19ac051804f010e1bdc28d86fb053a442c8dc849e853b122428d829d05361232252c4c70829123688584a307862034a5882be853b18b414e94c509190a760c0862d053a48a4825928f002607cc78291f104910a76724823726160a72249c04f2309123621b89730a421f3c7f78feb12d611444e1429d951e140429087cf1fd6496414e8aa888e70384a41443789fe14044bb440da03648fa205c731214606441878fe886b726744b3435981c24d3a1a9cbe12672289a14ec0e11649082628d80a3010e17a2099d4bb0ba902ae287847e814702ac051804f010e146c1ac86690c8a18fc09981b923e206049da829d2202082c104807505360bb491285332346530c6e28f05233209846ec429d9c920a72099c0a306b219a4055804f0a360f1c74583c906e606e49da8133117615f41a943598156028c8f886fb009e021c37b84170cde3a0481d91010bd63924013930b06b60d64205871d14262de427f85230f9e1f447f787311fe2285417e8327130a2c149798b228817105c19f9305079248d414f8f0504c60afc1f1c789262d0d6605180ab1d020d6c8f880872076105c8808e490cde0d6414ed4a705390d6620b833f260a0d641e4435b803a070c0e4897922aa0afa1acc611246a0a7c1a9d3f506c102ae051804f010e146c335866d082e473c93c833f0b3e0d4c1ac81b9030206540554359a73a09c40f185d48157498c0ce81db0156484c78243538a36013c05180870cd6473c20b833f0b3e19b493c83730b8e34c40ed80ab1e0a06e412093f524261304a5142fb898651d214ece4906b507a6a568522829716b42ab40ab83920f8a051c14b0c7618fc322866b0cd218b402780870dee146c0dc86fb015607a466580a3291a0bec95f8333210107a61e784f525320fe48dd91991b3d028e13b851b0372451c1ac81e9053a028c0ca93b31e0a4ccc14d90492096489411b840c853b0d646ec41e98a3606e48a3840b080a07a40cc81950e3e51b20f4c33f04ee146c0dc91471f06260c11b928f215e4324365844509aa065ca3840ab809e146c0dc86fb2676451c0a5863b0c8a19ac3348087078e3a2c1e4840b080a0dbca34827703d213d405583531e0a48020f4d4b7053a3e0c4c1414b83d2052a17dc499198107a604394690a1e013c28d841723da524c1b784d309a20f5c24981b908e61beca4b414b8df6052c0438417009e195428d81b90cde0bec0f48237251e432428791ed22d2510a0f4c66f03d20d6488893011bb10bee28d81b904ee4cec20b833f239e0aa41bf8373079215e4015819d1f0604bc998836125520f6c4c18237206e0b2417d84371f190bee13b87b10eea) (ReplayFast.packedGroup 6 0x372a02bcda7043636fa000c5311a5e0004031878700ae16b46e340578002015c2cb8dc680af00046e380630f0e160419e81dd0d9a134418c84c7097e070c84c85a51a6236fc6d38057200a378a000c3630d9a018c19e86cb0b021eb469787190002195410e81dd1bae34fc1ed8da70caa1b1c364918b0053146c3804001843a018c3c380010052022c6eb8dd31af6166c6a68ddb26524582045c36311ae350a014c55b1a5e16c41b180630f0e16bc10e800103ba1b2402c8ec30d0a02fc38c808b00521e3238cc21d000204043c640bf8e32359405f4685843a00046d88db31af645846a4455b9a5e369c03180590f0e168c0ee8de3200a36fa10ec21d1a5e14c66b68063000201343ab446d884e33721b6c47f0d7508761b6807d00c61e1c236859711ae0f1c10e446d86da01f403187870b6208741b883c686db018c3c3836d0b4e08741d583b70b0a0774236865d0ab63b0c2dc87e52126371c85b8da688db018c10e83b71ba50db6031821d07564c3210ed19900c71a140318dd303861a141b6814b0afe000410e80631aea01f46e5853103ba370c1ef87f120661f9c6ef9349167e46841e4846d1bc50db66e18dcb043a07746ba868500c6374c32e87f120661f9c6a3421d9bae08746e580011af6370c1f08d4c843b370c34280631ba635d4016807d0d0a018c6e58d89079214c40ee855f211640cc3f3821d06da34fc6c086551ebd0db62af821d03ba34f41b68db09a7b087434281dd0386052c2bf8e21234234f26c4c53103ba000459f821d8d0a018c6ba81c31ba6375c10e857b0296369a342c6851b8d35d634280011aea34e401f87569b030cfc36686cb038615ec74585569aeb34bc6b6c001007e46d26a3d0611b4d34f62368fa68e1701ac04846859b96370c298836300021b3426886cb098e1b240e1870b0d0a15d42cd85570022409469e866b0ca610542df80f71bae1b241ef890525ca21f269ec6cd0d8e199c31046859ba61c2c1b184d1098e105400085bf1b4e1a14000821d1a7a34ba69fc6cd0d8e4e12252c4d1094934f60338e889923017c8cf48d78b364c32342c6851b852046335930c8f5b42bc98646859b961a141ef83e100021e366a68d7b1bad1d5e26884c70f1a0242385c36326191a16000853116a512860db80d483bb0dfc250868520be0774385838d070e37ea385cd3d070234da0eec4a106fe1a1482f81dd1a7237dc1cc8e0a8d0b0dfc8cc85318002134425f83fb1af60fe2250c37f000202620efc1df0942383c1c08e1889430e541c18e0a83bf37dc6fd83891bfd07761bf81dd03be12820eec1dd00c60dfc29891991c05165e0318dd28a6307741bf83a511ad12860ee837f0b2d077e00090fc83bb07741cb839f06fe000487e8d3c83bb000403185311a860dfc87e4063838615d46bc40018002018c11481dd192216b43c381df0942350c298c3991c3912861cf881083bf34dc6b68e0283bb372c6c480630942070c0ee857f0296379c0b28d8102d61d5c6b541dd9b12018c1148211038614c43428c910b5a052c3c3855903be07743858dd30cba16e43f390330fe237940b28d7e8e17084486a87ad1a7e1c2c6f68de51be2359c32e91c88e17370c6f18ddf1ac619cc38547ada1aa351c6f68de51be237ac32e87ac992312846e347f1805a46ca342cc910942018c0e18dc702971b34365833f029514c60318229094236242c287870a62128436684d10632131c25f81c30d0a16246e38de31bae0cfc2bd90988d0b018c1148dd28a6314c432e8dd28a6308442988de51c0637dc2c48e0702ca35fc23d86c08a6314c401683df069a40cc3f385bd1ba517ee3f886850bf512860008d2f00c608a46e9806304221b34365839309420cf42c090af1aea3e6c2de4d318cb6376a250cdbf00b208442508d309a7f11c46954d319a6238140b581651ad21d5c6bf46c18d961b242d582e70d8134c610883930b16016488c4d2b8d961b242d586b688db1b2c364846c8b531b2c36494168b1b34f41d08d3e88db16a423686b6817f1c648498d3108b61aea031c063000208da031c063098e0c4c26681c30aea35e405f85c30b3a0bac69586c70d921c040da8156817f070c2ba8d791b1236fc03180010d9a1b2c3c385571b8e02fc1c3858d1bc6367c2e688f29b3f1b246cf8947098e13343528d2b1241367e1898d9e9a57356c23e48df859e237a2c6c0bf070e084436586c90d6e1ae422d8471059234ac8d38d30817f084436586c91b5616646d48e070d6e1ae422d84710592163489d9123017d36a66d583130d3e0b3c6cfc2eb11bd36260008d2e9af31b34365833f20a135d61c98059232935b61d28dfa9a8f05c40b58d6c9a5705c46d748eb8b3e08da46bd1991bf520461cb8d3c8b2f466469b406386260ba40008211098e133411b82bd11ae16142e1859b0b3e121c0318d471be636dc6c48e151022356c70f40639c720c4c1748dbf1b8e0c5c14686c900c635d46d982d108c22fe464786331915018e2cb875d0f2a018c6bc48d783860c4c1748001046e15d415e86cd0d961e1c2ab823711d60cfc18982e91b3e235c6958da91a8e38541c38e069b53237c16782d91af934ae6958dad070e36aa6cfc5cd1ab71b1c364852f0e0127266d48d7d1bce1f346f948eb86260ba410888eb1a6635f40b38dea91d7131c266833f090e)))) (q (q (ReplayFast.packedGroup 6 0x210c2924de390be0eb445f4de18a2a0cfc00c8341003e427c20949cd939a212c21688ee939b10c4215883a8f171e2c43649c5939a10944e24ddb867e0cf46ed927f070a0e4e1c98e669bb70cfc19e8fbf073e3f426d9c491027e52aa3c6c5150f19354e0c18d529b6321c46d6c3ad128536a624a851f205e4eba6b6c731275d21666b688589b4f137426d89028ffb04a43fe4d9f8a3e362681788e89b0340fc28f4d75830213d48054d6d875a22326b2c4df09b621926abc32f1bf9355628a8653082d354e36493d4857313cc15c4d51826e0672490c341067a185c4904d478d8e060427b900a9a87373490c4d3fa2fa34c6817852496bf10c441f4919875a049c48c41a381b6068a59fc3310979248627a80cd080123ee2138522919b049c5af48c18276057c0d780db0209155683f851c85730d0419e926e845b0ae4460866b0aa907ae11681ea8a5b0eb443a42b98dfa1554285833f068210542a3854d0df2194c07b862d01b60d440db89430a5a21d415c88589193151c29f85ce8a1b006400890c1000513c60c084f10a1922ce482923f1165230619f833d077e0d440db88630dfa14b447a48ab911e038446048a5914a23f42fc88aa914b17c42f988a48ab7156c7c348c3905e0eb4429435180220dfc00c809306a1226ea35881e912b46ac22b468b900a1a2a440c13d028222021c3c51109a90d461a88386908f114c15888c890830cfc1a18e8e870f0cfc19e83871cd239bc1c08e72870f0cfc19e8387071a0e647e04387867e0cf47e283871f9d1e2e218882e83d3140419581e88e1f24e421888528b2f13b495345558a1643821d6c555011214bc19f833d0b2e0eb46a34597867e0cf40ef40898112165c2aa870f108e10b4427470f867e3e122cbc555067a0e241c18f7c86a3165c19f833d112902262aa833f113602241cc83811082394a044c89b01120d44497439f873e4e8a1a8c211067a14943e887311fe223347ff81911ffa4b4c01780af0ad217ac1fe83510f161c3c0e88f31158e230c0ea88a5246620fa44dc33d1efa0cfc19e8f7b0aaa0e34420833d1ca121061bf87f0811315541bf80190022025c2aa80891081225644a8e650712399a44ac395070639b2420c37f0a8e14fc19f833d112a399c7368385108122561bf85470a7e0cfc44a8381072e1754738489586fe151c29f833f067a39941c585d51cd502262aa837f0a8e14fc19f833d113602243e885970a4a0e641c683a50baa3f0a2cbc39d0b2d02262aa833d0e623fc447d819125a602bc2f583fd0112225244dc5550112226a47dc55506fe151c29f833f067a28144668fbf072621062ea927e8f5b1eb47ff440d881a45f2270c4e126711fc600c801101251c663e885248e1306fc0e087088de31f4439890788d0b0cbc6f043e789d60f9c96945558fe2211c296c52f0a5a1bc42aa87190d0a386470b89208e3300440c4801f0e3203442aa88fb108202dc6aa8d57124314a4805491d8782235c1df490b8536428a16ec29705b91fc637885550fe2149434289148fe31fc4480833d0fa21cc47f8819125a602bc2f583fc8fe31bc43f887d1119b1cc47f8819107ca4b4a3f8c55509d61494291848909f6140427e84ff119a1fc43c6c33f06821e32466cd43124d1fc649a8931109d138605b84e08de3155437884eb108e1fc40c887310fa21494291848909f6140427e833f0682222c490841503524aea3f8c33f0aaa0cf419384eb015e1fc448083fd1cfa17ac31686691fe624d23f8c0b7109d1bc619e8dfb1bf2351a321c5470aa21bc435b455591e6190c3c38555167e242a2aac5550f0e1fc4244832709d6248421f93af024e21fe39e87b908ad1fc624e88468f0f155424484eb0f0e0f6c50287d10a4213fc69889468f0f233419e87311fe234fa321c8f30aaa13ac19e87f10f0e354448586430fa21cc47f8819125a602bc2f583fd11f5190e244833f0a42140427f887f123a23ec8d78643121e10c44204d518e3223ea3c3c7f111e61e1c466c7d1119a155424484eb067e24bc48085210a0213fc4458947235e190c49a8d498862213a421c8430a41233638c89008aab155442780110312007c38c80d112020cf44664b3f8022062400f871901a20cf442088fb119b02dc3f88d510a522cfa2aac555108f211c874890a8e3313b438c4847908e00c44664b3f867a354c59f4d478a522cfe296900a8aab0cf42aa8b3f0fa21cc47f88a051a7f064496980af0bd60ff483c88fa8aab0cf419f83c109f6140427f88431a7e350c2aa833f004600441a0801f28f210526a1d2bb067e3d6c0a7888e9a7f13ec42185011a7e0cfc95d8341106206a420a4d3f886224d2421c4ff09fa13ec19f8341124e104c321891f0862210a69ec491124134c619f83411202109428a878d12692cfe27585211417125448a4a05864e1cc47f893bb0321235e2e6809090fb20c4213887c8fe30f841ef86b08f5b406c969478d8c86104a3c3c7311fe23ffc2298ffc8eaf1a0c09080f08a1b1b24286900a8e330d0419e92a707f617ac05786b08d0b113422780f08b2f0cfc19e83a307223efa1a8c45306a1156e7cf846188c23c320dec9b7072e06f2298d43b22a90c6609481251415087659681271409077619285f309ba1b5a05fca8f0b662bfa045cf8f04423db2031c04d0002441477a40018002) (q (ReplayFast.packedGroup 6 0x3cc423c9353067a1e1c7be4479a2260b1a1a8c5eb011224bc0e583510fa21d8c12c43518a3e136448a43438112282c497401191e60d0c0088089125e151c29f89cd0b9e376a1a1c0d30022082400c916e84130d0419e83fb0a560ff2008c20901a6008c19f8011067a007c0678e7c8413034c42e8d7509f60d0419e948f0bd608241a884890df602244978479085a1fc41a14479906a1e2c42943438cda376a104c089125e1e3406986fb10ba0d0419e88a111ee23d427f84dd064a0eb4431948f1aea17ac36b881f0f4e137419f83430a421224104884108f202aa069c089125e213c08f84f11f22153429f86250cda153429f80d30c521bec31240d389e2213c19f833d1fa63f247ed838511ca2284008801f01a6437441d44f1909e1ffc27886fb0c4621d2278c7ff10e613c23ffc84f011224bc43b86fb0ffe0d44244886490ef213c4644875914223942fa88ee90cb008c19f834112862404456813909f6104a427c011003e034c4278865115a3a6405c890090cb0cfc011841701b60d0420985170a2a13ec4328489011224bc5af887d0df6369c966852106661f444a68ff1116521ce011854d0a7e19bc37d862890cb0cf419f83c1077e022449780190022235c5af485d80460cfc9864859867e006419e92f5078217348b848478002366c6ca844d1b411ffe47288a10bf223d23c5c4dd064a1c3e38886d687cb0e2c1d28e64845b138c21f81291035085e7ab82171ee1008e011892f011314bc11640238e1e0f9404480230c5a1bec6d39081066636c40d8888a8f0f3e544238ee08e1f18b41f2870f0046022441f8645106e0cc426d84bd023e0cfc00c8011067a122448e470f884e02241f280230c8a22d431684ff06621bac416874d17a621f40d884270112008c43283ad0df61c3a08fc11f084e10b4472470f90a6109c48146238fe2376a1f2c0230f1a0224482866b0cd21e3419f833d0e1e23dc1df83c30912188c03e833d1f223df429283e50faa1cbc08588568e1f0cfc19e841f1f1e3df41c28f848c47109c42b459789fe1b92277c32d2101130e69888e88823125446642b989fe367a044c02306820cf40448669291d022601182b90112008c3c6862d0a5a13fc43884df2102148c17e87d10e6224640c7408980460d0419e82b90112523c6d840898112008c33386170bd60ae43c6862d067e0cf4208894d10ae137421688f7077e191424488ab098510460118411105a1d34277888d10a62f4c32288be89df1044416874d104e3fc401184dd0dae0c9443b883517a6191444f441189fe008c31692590dd60cc432288788113008c15c85eb0c2e02240d880230f1a18b443a887310ba13fc26e83250c8a1b5c42f88150662489a044c0230cce185c15c851b0112008c3c6894d115e13fc19f833d082223d41df8489252e214a208c42d10a5008e2088623004613cc6a98de0804713bc49780230e1e188c277892f0046104436487870a32165a3c3cde10821188e277892f16be008a2cbcd750f1514ae2a6853f1bda1892278c8a5127222bc2fa8902804714ac0d88023082214ac27886c90a2a35d44978d4709ae194419f83430dde127c243813b0b2e22fc446885301c253422cbc935109e22f4342888a8a57104443886f51b5913be20880231bc214ac6a944118c5a15342a386531bfa13bc3ff8623082237fc3c3892f0a1613b42cb85eb1b96009c805478790da221449e833309be4202208c6230a8e15343298dfd0ffe221449e8023091218b419f8341082210542858a15125d188e2a6854706820cfc3c38411082a1ffc287891f0ca637f4442893d066618b4a1b9258882313bc2a6853f06820cf42088df9291e351c31147878a8e15343298dfd0ffe221449e84ef0f0e0a2497247879bfe21b419f8341067a425c20a83f90a16187c49789390f0e27323ffc4ef0a8e15343298dfd0a7e0cfc1a087ff0a1613b42cb84150bd60a24013900b0d8e188c6ff885925ca14b23ffc84f09de151c2a686531bfa008c244862d06820cf449784310ffe223ca4788df8bd6200652585248fff10c427f8e03142a0cf41a084f507f602bca4785eb1bfe237c43b87ff0ec62004702c30705fa096a701c341067a37e429287cf1fd649646fd885891bf0d0419e948f0bd61982447c341067a37e46fd852c89df008c29784ee8a1b0ccc25e44ef8e0213bc285850f093e008a277c5470a9a194c363850d201613bc6a38dfd0371135e26b86c71b4d21ee1918eda8a5b14b44a647cd89fe1404447464380020c5c135402380460cfc1a183410a2e10540d480ab045a24bc19e8d3d0c860f044e68f8c8c8708b4497833f0686008c1a08517082a06a40558d3d0032004419e809301220efc108822b00460d0419f8517082a06a42a3854d1bfa194c116892f06a206c437786f50c861e2c387c3ad0e1d190e7ec8fcf1ece1f3478f4023845a24bc2a685470a7e0cfc0118019067a380c1e083bf0ba208ac6f081b90ca61c046a3850f0822190c0aa8d3d1c5621ec7908f0711be3c62701c35111e537fe1a0833d09ea03341fd4dfd867e0d0428b80f7082937ee30f87e29bf3153429f8341067a4e941fd83fd1bdb13cc3114b5f96be37b26b2c16b1d952d7e2128b5e91bb137c6cf488189222c8a43dc88111ba04fc43d44d789ae35940c0900a9bdb23f4213884a9087) (ReplayFast.packedGroup 6 0x5746a2419380020c4c160805d188100e66e7805d00ae04cc0c983470ac200e46f28df70442162c87287e70fca1d44849908701ca05c46b48d7f1a6e00f40aec075012500e66df85610d96131c36484cd044244d41a482bd069e384c0ae80390ac21b2c36390330ea2074c154869b0aee38448d98e0a857b1b1c69c8d45057a15b20aec7e702ba416c70a434980d608847aa91831ac50d1e0008d8e832700040c98d8e857b0aa431541939b7e04cc1108057038a052c2ac805d00020c5c36386c90326370c01c82bd03a61d543a8905d0fce0d342de83db0caa377c2bb826b17561c042508252857b01740c982a9057a377a0c9c00106261a0c15682c1188101760998dcf0742372a02bc13300ba163409980570b62000402e8235168d017609985b100020c4c02b823103260ba402e836d06920d1a1b6c0010b6208c402085b121f6154202ec3130266064c17480010b6208c402b834900ba0d1a1a4c4c70d9213342d4836c868f1b245a5831305d22cd426384cd09021d645a14193800216c411880570626371415f848d068e0abc5948b2d0692204c0c943479b8a12fc246800106260afc18b84d10d961b1c34d857704d6440c01d8253080206745858b11161e2c345018347025635a215ec6c70c550aee0b48d72843f384c1568de683270c4c17580010582211c10f82bb089a37c46da81931c450aee18982eb1bd636bc0c98e1e843f0c4c1758de51b56064c70342138426087c5c585f11725087e2fc85f3188d084e6258b970bea31a20c9c2130ea504ce6e986cd0d961b1c0c98419057604cc6ad84d7000236fc6c782bd1a5e372c10f841c89af0044a5d91a8883b2ca41cc838d1b8645346e341338d8e1b2c20c82bb026615cc6e78ddf1b960af46e18d2f089a0e8c61d41338022000436686cb0265106600880010d9a1b2c1898e4b026704cc6bc85570b42106411785d68833170c26b41338a9204ca15ec0011b7e363c1568dde855f000415e8d911b420abc6af42bd9ade0ab41588d6684a700046c78d4d04a6375a0c9cdd322fe064a0efccc314a231148748cb28327064c89586c70d920c4c15e82eb0d3e204c20e814f083218a47a884a50ae6392c0db80db03be19d469d8cc08ceb2b4c4fc8abb21d22b3a314c193057a0c4c1758813261910660c982bd06260bac40984d1098e1b1c36487010cd6104a15ec31709a2131c36386c9057a1c04335828d1016106215ed08d036a43ca0c9d12b0626064c15e917f05d1064e18982ed0326168411593e08327133426384811e020c5c000862904d219d403380990126084401e8041097e13440ce800106260afc17686c707f6077c0c989c90d6e1c946c546b78d6e0b341688db6832730cc5208b9b18e231cc0c98c768d6f360c6ae8f551afd19d626384cd09023c04252462989a2131c01d920b012518960008da3055635c2311c093007a06722c6c58d074a0e9c70c45519ba6372c1c58dc689af20442eb448d8082440a20ec6cb0d92167435b43ad824e06321a0c01104da09ac0509052867f047c135433d802208fc14d9003269a061c419824f004a527c63c431986f24a1210ec319043906f601593e50dc106b6008857b0009047e00880530005022600690f0804719d4989401f8d3e374200cc55f037900460d680190022215c37a81b111850046044892f035a007c41f84db0032123408f884b0022008c27f85230f9e3fac8df903d106d007e0d68019036220bc0c183ad10a61b1c2798928803306b40088341067a006400f882f075a37ec429401f803237fc0084019811224bc0d6883f09b6047c5af88310022006400f833f01f237843d88856867f022449781ad107e136c08f8b5f10960044011833f068240ec20e88370a2a0cbc70d8856835b135c04481ad002237fc0dc452d866637d4248929289af06b4044892f023e2d7c26b811f0022022449789351116251c480833327ae136c3d888bc89af37840d6c1ad0dea06c46d841ad835a123608f8089125e008c19f91af16bd06b64a384d7002206c42968023035a40f424641ad802206c4044892f09fe060c01186c709e621c480584df035a148c81d87cf1eea22f2296c11f1269135e044892f09fe047c26b88fd09b6148c3e887310a5a06c4436452d823e24ac093890e89af022449784ff1bfa135c31988b521721f4439881b110be24ac09388b889af37f4044892f0a2e135c840833111791236044892f0862123429684fb1bc50b7e14b82de8a9b020c084454789fe46fa29fc43109f70cc470d411f8112047c27d81b8823f1e344a38011011224bc37d81b10c4624843c687cd023e1f3c7f58fef0a7e08fc510888a8a7f008c2a685470a7e0cfc2a89347082d047e01183410a42148c69e941f023d188e0088089125e369c490848c8a5713fc47d44fb80460cfc1a08517082513c619193ae8973143c2434479866637d21a1cf351cb2087c7b842179e86085c10994028413038496740d382fe1b141999440802322b40698023067e0cf473e8023067e4ddc19e80d3230e17ac20b80db0682104c28a91af0022507c1048089125e24d437d885909120d0c44684dd064a228c421434389120d0c492892706a313748314343827e1224945825e841302244978d4900460cfc1a0841301a6195410480af09f60cf41a084b907f20d0c6fc819506a2))) (q (ReplayFast.packedGroup 6 0x26442f8899480a70af441980d7269a08fc188824f05be088c16182bf03aa479c029921d04a6070c19e80552892194486b862d0302132426781830f6a2de486b8183151e18b426484cf0c0a298c09d8487106a361c4128b3c906b2d9c412c68f08991ed650b89f7140e18140a1813b090e28322c6c58d1c823c5c0b58ec88b1b163471881651dcd16360b0815f1cb9131e147800505150af615e8223098e163413393828b1b131c15e80d72006400411f826b1b9a22ec3708045201e13dc3da44c7857a035c8009015047e131c13581e3008a16323dad0c300260832263c223057a099c1638577047e3c1434942bd81ae400c800823f201a09a40f082bd0aae03bc10644bf904a1f421fcc61f0e010d0e08487330a450c4e01889ca857b08fc13480d7202615ec7829015089a40ec0389020844708fc06b8223265620cc18d425380e601e4145422381ae010c9a6911484430d0c12982210445094e72382251e55035e18986c70d96000416080d70c8615dc34940d78626000416086cb0d8e1a4c366831300020b0436382bd0dfe207429781b5036e0afc0908683006a0c5c26884c7097e1b24266857d1c960f241fc8835011e035c11881f701b2094c5e7848117be2a8492187b5106e03c45ee4837943a28949978a1e857b0c4c00082bf05821b3418b84d10d9612fc41b819500ae0354147828b03260af49f748378d8e1b24380831300020afc16086cb0d8e20ec01e86931c9615dc9a48239106d20ee1898001057e0b0436584c70d8e20ec096811303721a4c0d78e4b0aee094c41f82890cdd20fe1188217162920ee189800105821b2c363869306260004160831709a21504725857704a620ec90e802501de02b241dc001269208e458a483784a62c5206bc0d7049e50ea41ac0351ab628c41e440138026002406848318a1e0dbc34b482f848e25ea40dc42d0a49204e9128417027618b430248118ae240d23ffc65120751fc639981088f9b124429047b189fa18f23d0c447028e120200ac01b002a15b23c6c6af0d5205723c5c4911c111e1e28083588f0302d4a18929a8eeb13dc30f80cd23751c4627f84d90e2244e23acc36f01551d568d58458835b08fc1459013035a09a23a9c23f018203bc92a47518c96191c0ae472984c60c6a392c59d0cfa0572166c2d1059a3d8a387cf15059e3c0a360d13320611ade1c58433214e467a34dc0a1008600422d2c5df0b4a057233acdd505fa180a31ec4d90a4116ee28385ba8c4b1ce440a86248c530d5406483fa8c4b064496980af0bd645122ddc3331fde3fac96c86eb01b618b48af45b7887e13f423245ab8a0252b428f45a9808e00ac1b0857d0dc1004600891ee8b1b004453a4585802252a22b6c0112945158600892ea83b700440ed455980224e1a2abc01126d5154600891da8a07004498744d78022526a259c011266112860089308891b0044571444d8022478a20ec01127ed106600884b288030044900435d80220d721b6c01123350d96008932481d70044075434f80221e021a4c01126310bce00892d485bf004439440538022014a002c01100090af600887a08577004491a42af80221dd2155c0110c79087e00892b083d7004495e41d380224a920e8c011217d064e00890ae82bb00442ab402580220092099c5890aba16da072c03f03d5017626e84ff0e1d015e0219172806b44ac01a403989c6206a01ac03900021b2c3638313006a15f48bd82bf0d2900d6008803900ba000418982c118820abc0258057038a039401a80751fe900d602e800106260b0462086c9198200d426384cd026612041768cb518ea1a941798df282670174263800106260b0462086c7197e1b2466080350422015c36584cd20b634ac8808f2715a243b440a9139195d0396008803900ba000418982c118820abc02581210d8e32fc3648cc1006a084402b81c50266131c2668013003603941ae8ad10296095c0ae8d2b21da1ce47ff81951499057602e84c70d92330418984cd09020bb465a814318e9052e74882ed040d039610885b11b8a4d2201ac03900ae071401a814b0afa017400083130582039462082af0096133486484c721aa1202072c03900ae071401a814b0afa000418982c11b9e01746208813038a052c2be8079055e012c072815d1b0a0ab46be415d82d2059c0498d3281cb000415d8d90806b015c6e78035099a134400084c7097e365c072805d02ba1a7c23e8cb482bb004402b8dcf006a13342688001098e12fc6cb80e5026601740e286cd0d96368c2d585570ab20d92072c00108b6117422f8da30d8235ca01ac0110266015c01c805d038a000436686cb098e1b2418984cd0ac203942be917b0aae0afc2c285ab0b7611f43f3875102ba2ca46228c3d03a607fc01a8c330d4a35c20aec0110266158402b805d0d961b340e2803901ca15f42ab917b0b56373c0ae819308ba0d920c9cde7055635aa0aec6251be5039600881330ac2015c6e7803900ba07140f780010d9a1b2c26386c906261334160815d0af2155c2c285ab0b7611f43f28cb5168e330462090930a0607fc10f80e518ea117419682de82bb000418982c100ba05746f78e21055a31020aec00106260b04099856100ae373c01c805d0326087c157858b21ca012c3f387e50ea2424c0e880e502ba353c6be81132339057615681711b0a) (q (ReplayFast.packedGroup 6 0x1dfe0b1842109be23bc181877f0f3523be477877f8dea1dfa477c1630842137c28085210fa21cc447181630dea4ebc48d477f91c61dfc210484390861082476c1ad2075239624488c891c7108427f816309be0cec19c86c502fa210c75548d7824e20e2469c24d0839108e30d86e082c7058c211892c919f3fac45948cd888e0aea465c51303a606ba427c84f1d19232626291ec91670dbc37586e90c5a1a7c45948af8ae217423bfc495123500ae3bf902900561c3a061c0c3019200922b8c5710ade2a22437c37b0155211624a89168847108c421c4951225108e211842110de06c444486c50f3613644894839866a0cec26c84568eff012c8bd877f151100ae0158a888d1345e424344558d6611549d4442390de108c4a086f51289115620284868847115434484228f531acc677445582c6211401888cb08aa24223cdc33b067205fc2808eaa8d1314040bf833906761b0c26e879b0fa2210a22ac4e308a913ae27b85a90e1e012c3c483610af22a22211c1b1111110860b1892c87d30dec0494301865204f43444163836e20e40b184eb10de0f9c18086fd10a10c06274833506760ce405b83e90f521e943a1897f060206d444485070df225120b1c4eb02c6108445784230dfe23b2457c4eb02c6108437f884889c30cd419c84e090731bfc49944eb8df225140db88ff0d8a1be437e833b067206d44378941107205f42754839915e222235ec5bb0c4913ae31284eb0f3d1a2607086bd0211115619a833b22721a2422a4421884210a441c43e7866a0ce41f348c586de02ac9c89225088a111c335944d06ca0d5c15d487f89d60cd419d812710fe41e2461c7312671058e0da8163111122fe37d893a82c71bf40b148bd866622e640988b581b6069c69d874d0d3e20b4991836f116742eca0f416392821be40b188af8a0e25120b1c6f902c606dc43741638d8614bc0bf833b067213ac193879f0f361ce440a87471ffe463436a84510d0604840b1938d11a648ac471416382c6057c0b08335066e3eb47d583af1cbd22b62f892d287cf17c41f3481386de204a0bdc08305f205ea455c195283204da451c1d90b9208e244ec23f054209ac809804500492166a4e8cd8907f07549ed452b89ce14aa41dc33906761e6a412c495227200e440f84ad0f4e2102403c07321891f5e6308cf10d12346a3c6c0410776443a298c0430a611d4683b926b03ee0c3c34f923d05191c6e83c869b892a34c234ac4db0a550c4e1898c3e8b4b05bc7174585a7a62a222acc50b2359154e218929480a3177c028400f801e1a6a2a8c00f0b49153e00787508a93003c3c642df801e0b7a1a0c00f0681004600780108a83003c2c241db801e076a259c00f0ab112860078806891b003c2a8444d801e12ca20ec00f09411066007848c8803003c22643f7801e10721b6c00f08310d96007840086bb003c1ae42f3801e0db215dc00f06c903ae00780ea855f003c17942ab801e0aea10fc00f055d07ae00782aa83a7003c10f41c7801e07aa0e2c00f03a5070e00787d682bb003c0ae4025801e009200bc5eb26bd003e2a48541038a003c0e182170422174433681c7038609ac00b41c982c605bc784401d82c605b471d400f801e227400b81c5038e07240e192790bd6009c41d87b5046219b4380400f803a005c00781b707ed003e0e281c3113a08bc44e85490a8207140e182310b9e0eec1da88590a92150444e81c5038608c42e7837f002e153c0e38553001e1884135400f802e092c1ed80cd001d154e2a485410386005c2a781c70aa609ac31081b500a64d1c451402186623fda007c5410aa61a5400780210262070c412883f1dae1c6c77748a5847a50b2451c54f0a92355434b48a1826e1c3a44fc501111f10c46ec488d8276511a445c1d923951c1e27986e08c074b042f586028abb08dc01f8230813b0b8418d40618aba018202dc05b013a1c1a442c2a124b921d603c887490fb09848a84879801a00240ac485390a623a2394c2710cbe0ff2045c08b1e6116de24585b68c53000439444e589ea18a21d6c4e507590e7e1cb839e90ef0bd4554487580023be2392c1c90e4921ce01e91168f43144c3d04015801a0052438c38b192103962ba80e490db182c96842cb86520b2a185c305061518360c291e88833143c20c41db8802076a188c3110c19219e2b793e889a715bc2694349862e0d22432c42d08622d12431c13b2509218611f94009077071c0e486c906351ed6363831a803b1b1c41d800f003a21643da80ce90bf013c018485d863e25fa360c36f0d8121660e381c304d2005a42bc4dd1b65214e39887d10f15213e75d92d68eaf0b043ab82be8feb1fd431c484b8a021142423d2d91b764962421c4dd0a41210624a863c906b20c42254825904a20d2387c4f703390b6642082cd0e1e3c22166c2d9059a3d5a420cf79059a3c5200bc8410a82154c00b86c70d2a20fc6ef4841802e1b1c99d4017838e072400b831a907f24fc46786891221005e0078017003a060406780029077071c0e492791d4e0c6a1fbc00f038e070c00e83f724f10b7635282dc906f0a5c811483590ce04944624825824e04a443047b583021b1c80a44c9a11a0bba19ec6b322b90b7e11f828f03020c6c15082a3035a03040638024857b075c117425383ee41ba111c0b9016e289a06bc9d7131a) (ReplayFast.packedGroup 6 0x46608c828a87ef0f3c84483f6866f1a5419b8524909b031c012484989b22982422c12902ed096e05c85f504b5210e0428e569077137c26d8a549073020c17c8178901f186c304815c9013090492a47f39a1e480c64547dda042454433e880e826b158c09a452ba67240bc2954135826a459a3e1c6c9079e457428a8efb09a91ece3b685368f3f1374291902d247d1e76537873b14e51dce9f693388e2f140438b87868e8310c49cc473b94da14fc517430d861a34422fec6cb20e109be0c080cd260e0c6c713826e8bb717f409ac7f30bb5016e09a805a8bf704d42fd4007826a001a386c1350e19176e09a87b28a6f04d429b4443826a1f0a186c73b01a60c3453881b50df2189457885bb1a250c3606986ff13ce29c40698443036a1e7437c87dd026a0c9c0be86c314c60ccc3b987390e861d047f78feb10424ef485292591ffa4b4c2c785db0ac619cc3538809229e06fc0e0830c8887279c53880d30f3e110c41c81b50f3920e65e993ff0e8e230c667444394e2110c06947dd9a1e24c466a444393ce06d43ce86f9088602dc66a479f982e24c4600479d95de24c456b479b810a4f1a3ccc6cb08011dfe042942a8e7706dc06944439a1e33542148d0f183a335427385f108851cb639d92d886030214217830088870384083872b0e5a3fbc3d18fcd06b10cde24a8cc484f309e429240d39a0a034c6888337088606c482286f713ce4b1c5388d0b245e24c45d744438e020cdc68880d303624db49e6844314e11dce9199339175d110e5e4840d19a10cde68880d3066e06c437b8a7113ce110c301c4311a15110e38d8ce8866f344406989e70e0206c468984ff0886109c3b9833714e2137430187310fa251a4290433794e2306466894690c2e0cc419384ff09ba148425e83370fa218b439890170322075405783fd229a46ba3b9ca7109fe2f24a34929688871dcc60c824b09ba13fc29187d11fe21cc43e78feb0caa1b0c19890810dd218d4538817d2672064483c8fff1ffa4b4c05881230ac619cc2fe87ef0ef2110c3cf477389ba13fc29187d10e6229c494a907917711d5e2188427199d19d619089da8c2b13fc29187d10e6219d427d86148ceb316c4748a6e8c2b28bc4748be68c0741e44748c4c895313fc6874421826a0c9419984dd0a4642043e787d11fd63fc485284930dae19cc2c785630bde1f72104c0cd2025034e68280d3228e06e44f382090952344457886030c2a13742108d0b191a140426e84310a461f54397888f0d922f2411f831b05462d94041810b021202bc06d88ec8c2b140426e84211a1610c429187cf1fde3234270c1f709c1180e28084dd1a1e10c44478523179a1f3c3ea823f1fde1cbc2288c8f0c062da404181090216036c057903b202609a40d682a30c51180e11f84310a02393402980db18be19d419085f10c063352270ced901b63a52254c20913ce34445788d0b0d0a3062210c13d164607a41f3c43123b10ea609e85aa84f31254676420981a61bdc68940d39a0a034c4f3820904f208fc1d48af124861f3c21043a9847e2bcc686924308621f3c529852484f309e426e83a907ce108626e84ff0a4621042188ce687532abc29f8aee8413034c0dc89e7041208fc2108af124860ea2210c861047e2bcc66992430f9e1a52104c0d30372279c104842115e10ea63e783a888430ea41f3c7cf1fde2f4c60c43a98a56524466842cb844e0afa104c9e715e6306c5e98fef0f9e1a54a488cd281a7082468389e70062316457680d3059632240ab8e3f05ea3c22165c03118b22f147578b6301062c4a069cbc5064a2bb44f3803118b2305411e80d3052e0dc4644427995e6306c9ff8d0c841309e41048af11a2213741d48c8d28d22c8a104c9e715e20ccc10483e71a220c940bf86c5183232345e980e1047a0b2a1f3cd11064a30641b8c33302fe1b145e980e1047a34ec34f8294841308245bf427984f22bc41d4815706e23c221d4c4ff17621f3c4208ce884f3306413c81571e122bc41b8c13d191909e64f38331041208f45788bd301c21d2c69d8eb50ed21a7c40193a704f108265e584a904122a6a1afc2ab11390cee3b984508673075414d875682b307d415781e3262d046608c8158866f137402e801709790cd608c90a11776056603a81588613185428b8183201e13cc80c83cf0fc642242be80cb06ca076c1af8371235d0b5e19986c502fe3fbc7f582d70eed07c68518747104e42949c6869f02c704ec883413590861dfc18484e1026a0f9c0b14135826a22220b1c4e10efe0c2442686f70842058c26f833b06721b0c0be8eab09fa0c9c19a833710fe241c47c890d258e10c491788b70986149445388c70fa21f543988ff10f3206447ff8ffd0dae0ea405781210d0617ac4738af5245620c41b788972476236c0f88f6489c3058c3bf830911c621fc48d43e78842058c27086f7109210941f344e182c6108426f842709c11dfe37a884311c6058c210891b024e20e43db87d10a4a215421888be8613108442288e3129610840b188510dee24dc21885250fa21edc46b8916826b058c21084df0a021dfc09a88430f36148436183090f9e1f44a558fef0e6204ec09f918d08a2248c46888e1096f1acc88341358efe108428088e302c6137c0be833b0672252c3618327096e1e7441d8743103e1f447fe81351235)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28567718f6f02c23c321ecc243004a0f6405640518af609b40288620941b4ae43294a0b8a8a0db2503ca91150e13ec5464a03853a1b945488717164927e64e2858c93ef434c037837b0905275ea2894c1026d15ee136857b04d1273609b884920e9272e2fe860a93934474329860b120111f64d5850f206211f401a831a93571334990831a931b1344a0f8034815b009430180ac87d31d641f480aa92f72adc4448aa6929b1114990936702b9252e0a481d10139251e06394c11a3111f6990847d09020dec82449458862109c5a845c98b924f7215ac297024a0ad2430c129092a218428f4943874e0e6c733494189be36a249fc327127d0dd61ba82aa927f209c6e4882c8de31bc4420493d920a0bca424c1510292212249dc50f03b60d941bc91ac927341e44f2493786de013c8e18910926b0dbc9c849298dde24a2499c34507f924be1b28962925b13cc259492990da1522493c6b305dd24966378cff14ae2a0a427c6b3109d114e77184531efd248e9b98270924315d42e7491f847e1ed248ec5c90cdd246e02290c29233278452b895c922f32a4527885d1885242648489e4922b11140ed491395d62b0c4448b088e53032c866872892230dbc28788c503a603b41be490f9fde3fac96c937d24b1243624a8ace921325844da90e913e9241e15d8848920b06145584413879e104c742854e9207125457248499092031401241bb8376256409289ac9203090c13648ff8d9240021ffc3ff260d23f64f889e1111226c247dd3670a9123e6037904691ef14044d543ff89ea03341e783fe88ab144422a46098c1214ec54447eb892a303a236c43108d904ce3f5813291eb05440a4802491e7109c477cce31892222466442f18b7e0bc2476c26d04e209040f181e102ba074c0e888cb088a49da137c60b04dd239e2a282a691c712544f248e1892a278a46dc5390b3a0d841e248d7892a2782466c8cd090d20964f289b5025227d44f2882513690bc614d82f08c171874305815c9093212401248d19082277a464c4dd09b2278a0f9c6b50d5a07ca463c23f04d10ffe1fd8d4b07fd158614d86b50ac116be35a85ae8fe31fc429248c380024ff21c9d27f073e0e4c7df48bf829a074c0e880ac916f0aec22391790155229e21684271955225e25d84471aa1101622388930d121354243840506d922260948824909b1494399810a909307446cc483b89b2136c6644837847e4f2a3f9c0c70f3b00f43874757826e0094060870e8e83203c5444681888a1a0239dd10b1191185692a80248c0703044264555892a33fa254c4d909b62b521f3c4db12e225bc2128547092a155219bc9d9084a27aa169c26904e215bc8f942b785ea20da156c51b025e06e212bc30d0dfa06f668289e7025e0c3437a86fb037a29c45e4860309be4a0c39887d1252a13fc13c41bd837a014c18686fb0dea1bf409789e70372451c682823f0d8e0c6c15685fd056e4c6c12b42b79b72468c96d42ad84ae0b4c80742578e8229c46898337111233420dec30d0df61bd437e812f13ce06e48a38257095206f468282ad0e7506f6807861f09e606f444b42ad89be185212bc30d0dfa04bc37d86f513ce095c4f3812f061a1bf437a86fb055a0adc8a381b90d8e0a6c859824129961d5c34f83e7220d1d5e14d81e51d4212c417483e7883a078491c824c856f0c3437e8d0513ce04bc18686f50df629c437e91470eae12a415b83e6837b145c1e79187211206f215bc7f308620ada1f3ca7109be344c60c861507ce25aa15bc4df056d185630a8d128953403c30f86c7006222ec42a831b1bba02bc130887f02421cec26f818d0e621f442928521086212a239dca7314de212439d4757861a1bec37a86fd025e279c3ab82579a0a1d0441d879d04ae222434a827891131f44398885d18b91d5e09789e7061a1d5c00986fd111221fc0ea8e89093e2154a384889825e14c243fd3c324360b1a3abc6fb0dea1bf468282ad0e8220ec35d8ea1056f1fcc60c84fb1a250ab6666874110761e7405b8257999e335427d8c0083cb075480682710db64c5a097c30d0df606dc4f38d050c06279c186812f036e341438780af093e215429287d50e5e042c771816b1edd04be3ab8195036e0c3427b82b7025e1b6c444849f23ba21fa097c2b70eae06dc18688a7025e079424f885527f23dbc7ce8f33253a0ab4597412f861a1d5c15b8a89114e06540db812d025e127c42a924104ad229e02982d8856f0adc18681b7032a1d5c36d849f202634d443fc85510fd225e8dd874090ff52245e442b7861a2a2443f8757032a06dc0d884f703021b1c4f382b705b2229c35d88970e82415430c802b20da0454449834f080207ec2e28ea4914f07dc4538237045e15c402481ec914f44a401e925305d1225e42a849f1a0a14943e78af11ede344c7a08c8c85b3060411f88ab022a1ed215bc1b710aa127c186887f0eae06540d881810d8e279c096812f04ae0adc18d82450ada07e416c9077293e01a47c142d982ae1aec16c8c8c84af279c98b825705e615b490e8f82911308fca11487f8dea0c323abc1b1061a279c37a81b7032a127c42a81b70eae3a6c43f843101fa2bbc6878ce706661364966487f8a4a1f3c7f78af10f0e3062430d07d02f51d5e6848d03182a4ffc57647418e821d5c6814855a8d23412428c0af2735) (ReplayFast.packedGroup 6 0x1c046ac86af046e172c47d437586de1d642418d5911b608dc1ba822e922b21bc05688eb901623aa47dc701148207544a68487285e23ea475c1b10a26245c1b7835d01e6111c25c848703aa07646ac911f013608dc92e8fdd0e49028e287869911d601c40378aa915e6028c49048eb8d32287c87385a715e521be01a80ad0a36451c25188eb114627dc576891510de06e4287885f1622132c222892f112d21be4518aed122a1bec437491583ae08e458885c312292bb603781a92106509c04e866d046d27de47586fb0a36128c8a38035015a202c576872110df06c427c88b68e43228ca28885f0e4225344d585c31552420a390c50f090221bca17872091d7146c25180ad138a2cf44758b41114206e4861884f0e02079404d8885057522862518b3d036251445a1870113ee079445049f7a1a627dc03886b512412d0e28793a90d663aea5a0c1d7298208e411781b10b42173c269894781361632475d147006a29c403781a9128e03e44a580a911d62bcca0e4b3d8d32202c2418b359ab208dc2ce8920965b1acc38047f9807600240eb87f904e251545204b118a1e02ac24083790d5a076a586c15115192bb600481d70472475c1174ae38012075c50f82390b4208ba536d3c51241273600582bd21e523ce30f90cd201e380423881b9260e07943048271253e27340ec88f2922f00240eb84b892270c3c12182ed11e71ab40ae44b9847208bc2e2904a86eb172c0ea894c857b0af446540ad8a360dd425c80ac9127076411c480983aa21fa34cd03711d512e641884a288e3032c588446f85de0bb411491fc88d30ecc398891687671cc40c88a4c815b0dd428d84a308d2173423880ad07662bbc0468a8d08de1ab435a82ab04e207640ed446f85de0bb4113941287670ddc1d98a8d1a3102b670081b908de05440a48aef151a023c0e8900d11564d04056447186ea146c25184690b9a1bec37b848908e2295c0d88699097206544498aef011a2022449c3b325fd12e628d84a31a320ecc046808f09721234120900c8973225c25c469999961a7c41f88f3122511c61ba851b094611a42e686fb08de11c4577808d0d322b8c89888098c0648c43158893082e1c8c2e483648d330dd428d84a308d217342378aef011e1a64404446986ea146c2518b0d08d22a340fe8151011a0ddc03d446986ea146c234846ba2162ca2234cb0d06ea146c251914708de29b4571851b06ea451c5868a6d037211bc234846b1ab6128c57686f50b512bbe98882388b532c4c20b85a9141a166c1e14aed8e02029415ed31f057929b6237846908d6356c28d84a3091206c40cc8a6d077a0234824831b04c24f6420b4a6d94da1bd42d483c30b8a283420b4a6d8276146c3808b2d00ea08bc0ea8ccb14da10c42138c9915da331c15b8cde94db332c53685250fa23fc4572913915dd2cb682487f9063609841174b0d86ea356c28d84a3228e34641d9808d011e2c3470081b9165a1152597c5110d66121c883889688ab143c5898417082a44cc24384550d6a2832596c4710292252c83791d50eae0f64136857b0c412c361ba851b094634641d98b0d1653143c20b9133223e121a586c3750a36128c68c808f161a20264048a4a961b346434cc08d16510dd628d869906ea185c8668b0d162303140668a4a961b185c13883fd106246621bac3750d32146c5868a8d03fa054417786b516592c361ba8699161a00ec5889249012601b49124b11961a00ec03480930b9a1b041b793db101a0efa586cb110b9a4bfc5864b2d8b920ba4488c2a303b50dd68488d190d322c44046808f12220dd418781d102920bb417486ad0d6a089c155827086eb09a413685fd101a0dd2488cb1124923464588808f011a1a6428d8b29122206e2594c1b1208e0674589c36f212d2c46a2e8b0a961b0f041e3804715af172c1b04a8d9c0206e43018195149f05244424a2183ae2a9c8cb8270943f412c49048eb91d6248234cc51b0a1e0f541b7837b161a0ffc8b48a4f151a45bc81b8a1f10ce3d4451043d58a1e105c20a90bb07aa2b5a04ac2710dc2076404a80230d312c3e43385df0c421bd43294a1f943e09c2490c237124208ba586c9c5161752847c64af3846e08bc2ba8f5095e307441a04aef993a2c8c5824aed99322c8c55f4ae597d6285c5604a6d94da285c5734ae38a1e20c420a83d721592b5e2d190bc925309c4134861d061e24a4340854f1d4525ee22381d11355029627c80d121820292489c97b0e2e25ac489491ba026246c1354acf892a2992229c4531f392aee365860b0c852ac61df83c700824b8a49fc93f1165133e267894c955f445c23d91c28ec350443b0437d8a2603dc7938a4b08de0df2556d1011c912aa60388067046d2a9e0eb8230953717a40ae4a1194222d6c38d8b728b4b51c4a3281710b490d5e023835714812a3670081b8950f133c4d54a759cae05a471d4a71835206e2537c495195929b655681e917e5231e18782412995210ea538842835b08fc46381ad1b32075c2f4802494af3fe40dc4a51830a40aa527cd1901960314525c8cb037129068fa82709463075498b900c945f152c1539366944308c450fc1d70125081e81b923b2452081c93093b892f714943e78fef12f614042288be317e622245fd497b92f62ab250bc5011b021e1a421c84316522d2c5a487111681)) (q (ReplayFast.packedGroup 6 0x1ca42b882ef0d6a1742025c36f0a1e060c07980ed036206a4025858d0136134c2e888170b3a0d568d8941e80970f0c2c6809b00960d542814351815a1bdc1a8835788622dc21a8c51b044a02b437b91470d9201541b7850f06a206e41ab84f5019a4ed42099055088a0fb21f1c36f0a1e0f1c9c793c522c50d5e364836f0a1e146c8a381b90e3a16340ca89d726560c6c1aa83c3278a134c2e84355901a0f8a1a8c6f50dee015406d822506de143c05681b103520d5c1a88d2d06aa1bbc466435787820f0c24493c50ba214942b785750faa09c439780af020d0d46406835720b2431a02ac22506de143c056851b1062105420b91331a3213441a880550cd6166c26686ef090e4cdc236821886a308941b7850f082a0f5c68c8831015a146c1a884cd0df6217c9b483c3078e011c24488cb0b5e109c5aa8b5716561c445a644cd86de44cc76888310a1e16a43804351844a0dbc20b862d0a1e10541eb8d19106202b437b86f507aa251424485250b5e1f540d888cb0e2628440238663078508961a886fb044a271430f8ddd201e13cc8c380cb1ff5089605682250bb20d4437d873309991ca6503871711ee2c941968b18899b0264287887d0432133238ed4c110164fac03790b3284e434c91145d986a21ccc056822501321bec28d81a910ca133628d94a70a4a1f3c7f584cd010a128c73944cd968a2c6c2a38b4a86a31c7428d80ad044a02643998701099a10b421380db0a3621bc42c88a7159a33ac1a844cd8a36217c0d881a928ba185c39482bb0136128c266888524ba0a942ec87a08e3b02b411280990a1e1c742d7821910fb44042df807121cd1c7628d81a90e3a219610c9101281a4ab2399c0ad01321bd4056822510861bdc2eb87331c922192399c0ad044a210c39982190b5d210e2df94c68e6706a4079871d043216fca59471d8a36529c2518fae87ff38049db88ca844b02b404c82248767284c2618b32844b146c39986fb0dee00d40568d19015e0894213842d076601543358e93194d015628780551c920884880820722662c3443e848687671c7458d8b4916960ffc7498331076613fc3168d9c844b1ccc0568f6d10860864112910126d23e3a421c51b0e66217c37d86f7015a146c25188428e6702b42eb850f0e6602b42eb8f8f1eda089428d94a7107f128c7c64733938a21945568696844b089472a45af92ca2c8438b8a8e86eb024c0368b2886cb075c9f840e9960e1c5c61740ad815a0dd4033851b228e03a4a60940728a206e4855942721a6143c1b7857b201a09a411380e50c521ccc2fe875705ca0aac1b285ae8e67202c4d588da81d3146c0568375036206a447580e9107e0d7604786fb0dee144c1b7835d118a111c15088850912121c090809b11e21a7c35686b52432076c1558683123a18b439984ff25461b92399cd2701e22a0a082c5250e66041241fc0670126075c01d82710c22225a074c8eb0df61bdc05681a90362146c1ba806711461734047851306de0d7446284470912121c478869f21a220fc2e4809b01d224ec4a690ff12d60cb45fc494d99ca24be21385250fa2245639889249147024c0eb803b04e219b455393db114523ae05681a90362146c8a3837500ce23ac47d891183ca024a463c6b505dd079647d851306de0d7422382a1110a0fa42438b8126ce0ba46ad91510e024d6404d91af118e079247dc1d7007609a4138830f17020ba438081ff0c36244a475c3750a3602b428981a91142023c03e80db06de0d7422383e9090e122488f91af08da1fc2450c0670126075c01d827110ce228486888a3a06e4ab2450ca21154e0de480f92ac912f225c35686b503b5225e95682ed06f22442449c5250a46126427f8cc08e431a6459a92ac86eb02b428d872106e9213ea288a1f21a6420c2a2900d28951c868a383c50c2e190c866872115da21bc0d8884f0b9a2aa48f88af101362212437d4910371213e25183c50c2e190c8a3872115da4334451884e8e430f1439084a30b9a3a043ec82368e43202c1e28617219a190c45191470e42213e0d884cc8f93111435c44cd81e6241c42f893b0f42026c07443c5a28e0f143e4884f03721dd41b782e585ca1334380484f8f9212e41e247c9878a451c25187c9298206e417288a08f9300d40a7884f0e0213cc30f90cd116d0f1640583c50ac206e469683cf0eea0dbc06684f50fb2447c380899d07f608dc3e484828ac323ac1e2c4a316790dd643780ad0a36451c1ba88a30b9a2aa411c823700020f1457681ff122617f418d82ab05420d021e2c86f06ea173411c880d046e02b455494b886eb146c8a3886f015a0dd425c94c128a206e41b782e5078a356c26687010ac2224c2e289130bfa42cc304934691272aa48f887568ac315c444944cda9821acc597939705dd0f161b78b430eb2120c38084cd09d6513c1e28eb705d2172c304872485cb5144a60806f27d6434ca1385fd0af609a480686290eae0b9420c87008973451c0a781b10a260dbc079800d06ba111c44280ab090e026c6ad86ad23e2134c2b0400d829e144c00681d7047208bc2e285cb12260d042fe880f000a4ea438043758a36451c43780ad1016245c48a81b904c207541178071097109861ba8d5b06de143ca2889d7112e434c0388aa9045e17142e58261129a0c6c46dd42f090d225e44b870f090e) (q (ReplayFast.packedGroup 6 0x23ec00689c516810a76052851303060844025851b036206a414e90c3057a019c049837f07ae09b4134857b201a26ac0008629044e13e436f84d50152101c0128a5103760cdc298456193de10944ee45319d923bc477391211db913e6310854b0bc20a9c27c890487af019c049830f03a2111c92e836f090e0fa404d8d59077a4d5a15ec51b0ac2029214ec29d011e228214ec9170e4108760eb8701263e1fe411740a58a36087428981b11c020af452581af028e060c05286f50f6a0a741eb91ed223a14c440482a6857b0d942d440a58a2606bc0d88e0103061c04364831b057a292c14e83d723da192c5878dcd1356029215ec3651399087628981af029a051c700851b0486074415e86f5043916a648b8ae2843b075c2d78aa7045e00ec138821d0b5116be81b9359082d16a60eb8aa7045e15240478a0b0b9d0af628981af028e05340e882411c021c043fc82bc8b3b3ae407f8e568b2f33946939339150515d634c84168ae71f2424144b18a1e12c4880897c8a93177c2cd86670ca514f684190d304d10ae65408c6d0572349a281c495199113ae3568b0d090d102611f901d265a07ec54d82f286bf143c204893c840308041af811f0635133619e870087f31444377848685bf428410082de86fb080c463426f847e246a0d6c23f207611c40d7814d035a0832082c61707f1012e082804b047e146c16c87611e4e09bc0a68147265a241a16cc053228e06e43a9837d06de133416c8700899b0dbc287823f0c8a4ddca0f903b2042263426580f506360d7c82485030cfa1a2216cc23f0d8e1ed427b82d90e1e031c266850f047e26ac26a84eb01ea1024179853d204113ae287903b2142193ca149165090d0df63a98053047e00d418d84eb0e02191481d902101ea0d7c251837c8a7b17a4281435f8546080c1af44eb80a613aa281d0492842121a275c23f006a0c6c16c84a30e1e031c1be84cd85420bcc301847d840242821bec50f08fa26ac33e943d0d720de423f426f8096014c28d9147020a143c11f81b1279a03dca08903d0e0226ac31686c724a209bc8188489042a11b429287d10e62249427f84bd09de0bf46418941148d09be0258f27028e5044029823f0a36451c08293cd0e021ed4153853d207a1d840d889c51ea22c2c1be81d706ca08e2082c04b22ba1abc35487ff01ea036c19e88830ca208fc82186f50dee1b2428d91470372014c18d826f1356412492784cd0eb2332c24484eb06de143c9bb8fdd033a152405785cb020a01f457744eb8862109c64c8b2315b51336029833d22ba1b2411f851b228e0c6c92787ff01ea410c8248883037220dc35786a904de024c4fc44558d6641ba211cb7116ee284c4988b52870f1b241c34411892a320a1f7d48d0e2e1faa1d9c4df08210b1e407826c853b1fdc0a388cb07ae22fa112c49516b9086688089791436086210ec56f169d03b62ce917708461742074d1811d120b1a073d117279e0a6c9fa40ad8a224ea2045c573102d01561b78ed10439012e11280ad0a36012c02a808b00ce45c4744814b062e09a2045c08b0df61bdc025822506de143c0568831082e44cc9b4862d0cd2039c07684890fee121c665869f01d2109c14e8c0708e62b7a14ec4bd12d60ccc55540e98a4a1f3c7f5859701d1022e02a804b044a02b428d808b06ae1c04363814b80ce451c8b883e31d120d441de8269042e0c3c0a5408b8a3602b4112804b00aa022c418846c81170a741ab87010d8e019c74483e3077a022a1abc8430d92019c74483e3077a085a14ec36f1da20f541de808b1d1201a410ec4551651015602580ad00aa019c10e91711d1209c430b829d084e2d4a14ec21d009602b402a8067230208948b880911d12530413481b1035223149e1829c843b02b41ab821d0096015411280ad0a361c0436383b3077a0f8e033836f228e0d448b88e89126a120c2c982708767012c02a8225015a146c380806723020dbc8b880911d121c3ca60887f15620a7624483b2843b012c02a80670a1e0894056821d278a17442b7857522e209c210ec06701b601f41b7809129822ac424487f080ab012c112836f0a1e02b44188417226618b402a86f70df64da4334896501ce122407687f7090e0a7434f85210f9e3fac50186e5084e2d5a076d1531e8a445a073d249155e1b0202ac22506de44cc20b8ed1162620c4025807d0a1e02b428d83d5128a122429287d30e6e015450687010b46121c09d911710e605d401f87f310fe087202ac0ad044a20c44a2836f07aa12240259133082e2c4c28786f50dde121c8a9911710e6014401f819d27860eca025c22506de02b428d80550096039c37d885f01da109c10c866b1a5a23ba1a8c1a90e3908661e1865f044103b61b7821906a216fc69640e781da012c02a822506de02b428d870101ce11b41a8c21912f20f0c406808a81db012c02a822506de143c056851b0dee210c1f182191c924f141db85d10ade11b469693b5230e1bbc53884bb090d012e02a822506de143c056851b0096217c076842716a6185c69686430c7619ac31f83c30942197c2228271228e0fba076c51b10be1bec2d781b10352251a025c35100aa0894056851b0e02039c4a2804a81cf1b1c28783cf0eea377427980cb120a0aec0dc404b8a1e1b1c025887d01b60dbc28d914703721c7427580e70786) (ReplayFast.packedGroup 6 0x412c9bc930d26ee14e4a4a880b080a0aea0fec00b029e0d720a5c04b0295076e37d804b11fa075402781db00d608ac49b809303cb00f49e1912c83b7012c37d81b111fa013c0a585c90cda170c0ed8445273a4aac01d80d907d1052e11881d511f9041637b800a812b014404a8333065e269207cc633097903b64de8b2312e1015690f840a801b38049df83fe80170414006836f00aa03b4035820b0122169c0058417209e12c407c40ed80aa146c0fe87010d8e04140f29147001a03b41a8821881db451c25c40558a3607f438086c703ca04148a3800d01da081c1de814b00a9081e006851b228e04140f281fd0e0203b436383e3020a0dbc1ea40ed8d8e0dbc2878e491f66507420b937709960d44076868883fb143c025800d0dea07f410393a90d66169c99b910711f907f637a850f03ca0414025800d0a3607f411483bd06ae015602a82179ea6085a114c36f06ae0f520fece49278a174426988fc83cb012c0068982820b012c46b851b001a175c04c84a304ee260a054c633167d028e4e188e31645025647b805192e2259c27d8976801b146c006809500a2028c1e28067228e02a4a1381b906de187c17240a9878a451c0d881a903c9028e0288095001a146c1e280670152514485590d30372403405140a9878a202c04785131a5a0aec1b7911f2781014604a800d0a36014405494c1236e0f12054c1a9078a019c47d8092814722ac9834051812a014428d880b1141014601a8095001a146c34c8ae300a201c46ac8a1f164e168442791f10a2606a44bd848680a3014411789210e02075494f900e812b0034418800d0a36025405181ff015223cc38040a99c02451c23881b9079e13d41c384450c16248a051c095001a40dc14e872315ed0256006851b01463804054822908e206e435a86b3139213d4082870110da12cc04a40a9845e08dc0ec81d7203e212417740a593da25d492d89f480a3144402840a38a1e003428d80a9014600fc0ea80a506f246942d1908d090e12ec22384711aa2295a052c51b001a02a4051803f014a0f3c2388093139249c2052c0a9014600fc46a80a48147143c11880a322ae403c380915708e224a2054c50f046e2484051c3790b364692028ca6d046d003628d800d0146014405481fd03fe01c4839942721a614f408f857b0bfa001440780ad0e0107f6a2894c103fa019c85590d30af640340dc80c70eae1c020fec2c7045e08dc0ec81d50b8a031c0ae8701054e182496f40a9801a014405189c5006a02a403890730a7a047c04e90b3044e275c2c640a980a2028c006851b0152019c855822921a615ec35a86b3054e1c02054c9c5001a0144a2894c101b6028c025851b045e08dc0ec81d5203e031c1778437027601bc53889d50eae2094a6883e680a3028c28d80a903fa023c0469147151a01440ff822704d209c418783171296244c176861b165901460468a8d011e0b1c13081d906de014435a82eb23aa0a8430a40518a1e0b1c153815d04860142130c23104e20b4c2e2880e845347541778365211907f605480a30a3608a40ff81fd044e0984170916f07b22902170d16f04e2186c3804261815208a4051800d0dea1acc0fe826105da0c3c1b2809284c3012c28d82e1012606e49fa88fc8453146c05480a30452076401f82c706da098435a84c8858f1ab498942618146146c11481d9018e02a428786530bbe1794121826d082a0dec8b740c78a1e031c9d442298a1e08c411482610d6a407c8ab83d684c347541778b0d04d108a69e282c68153028c28d80a9045209821ecc26904e20c3c48986db101e0b9c340422983fe0dbc1ec85cb0452101c1b78ed108d5101e28786f52752153c169844509d50f661b78aee84c3146c05180a903fe09842e99157058e173c1ebc56f1f6a1c048e786e0858f1bd435985cf05a615bc586846e84c300d428d80a3015207f40ff800d047207640eb811f1296244c2fe831b02ba0a841ec81b88153028c117823703b2075c13080a8854f0a9c356815d101e2402153d31323aa0b1a130c2370b8a08bc0ec836f0a1e2c4c9bc91331da22834063c6ef0d561062054c51b203e0bac8ea82ef05422c340a88614814700340639451014601c4839942721a614f4825811f201a0982051c0a3018e0034855806721a6403429e942710ce047c287945101520f5c130c545054e18a2054c0f9015214f408f942728a20de42038a2f0c41028e11781d504c2028a203c0010a1e509c08f880f0dbe5012130c00d018e146c13043e792ce0f9c4b64261a8ae53048a3826103710f5ea138b0f21cd028e00680a3018f0f5c06390370e46105a063c3d7018e003428d914703720dbc252836f011a2c4c1ea8055077a411c82484070461133e2b885ce818f0f5c00680c726c22ca2063c51b07ae00341bd83790372024c0638a2089734de42d3846b86de143c9bc8b13226628321ebc29d0a360f5c1b7850f26f22c4c768913307aa169c50692e908d5101e8c9819c87af08bc0ea81d9053a08dc2e284cf06de143c025937916263b4450683758dea23f215ecf7702d63b9214ec50f053a40dc76890972266105c95c935925d20fe214ecaf30ae902969b08374801b146c0c180a5053a053c0d8800d057a019c48842bd80960a740a780a50a3612e446b84a3138a3eba006c29d029e02940c1851b0012)))) (q (q (ReplayFast.packedGroup 6 0x2c12264c05103b6129425c925f1a4221ec54044b9894a002c25c8bdc897712545df44b9897206c426d8717154112e6511893117ad1296005847113e2123e3cf850112e606c420244718016264a1f3c9ed247e26420edc1db0016014423886f717fa226c1f3447183b6002c02884db09fe148c3e88ff1082b30b491f8b84880f0eb45e0420b8a4a1f44398820a87df262c09c89c083b7002c02886f703b60fbc20388d70aaa136c27f83310d2a1f3c3e88feb0e6222cc0d8847109322eaa203c3ef0dee014420a43ef89b6101c1f788d6880f076c37b800b00a2136c29287cf0fa21f547f58ff10e5e123c38b840709fe0cc44598aa124be02e43cd8ad2891f002c0288437132604e44f841db8dee014424481db082b06c429287d10e62002c26d8415091e0d4c941925f1509123e29287d10e62136c20f8471a50611be92f8a8088d71cc499c8a22883f288c2958bdc882b002c202420ba2fa04e44af41db891214943e88ff10dee002c02884db03b61c5c2038331210218b424484db00a2002c37b85250fa23fc40ed8717080e25ac34f91850302146c10541dba30a122429287d11fe21f3c7f586f70016014426d841703b618b420a441993e248fc4c5441793ea48fc4cb44158302122428d896b0d3e082a203cb09247e2a92202c99313e210344ae43ff960248fc54f43e7986248fc5c443d986de088a1ebc48924910f5691f8b7286db17c42fa8aa2841f1154883864b266d014637d8050825b1264537405180a25284096414b883e1094537412d80a2271428d883e8157083c05540958912155445e948c80a31bec19b836f0296136c27f85230f9e088c096948d09b60dbc0a584ff0a461f3c11186f500a2002c04a83d5156504b600581b106da04b2111cfeb1fde143c38f938d044642921eac4db09fe148c287837707b22a4a1bbc4ff0a461f3c7f7850f0e3e325c9c682238996223204ac4db02960dbc37a833109f625ac840869f0c5a025438b8afe812b13fc29187cf1fde025402880db10c64e32096c4db029613fc29187d10e62002c1b7850f03620f9c1bb812d04460f542fa83d687cf136c0a586c7066225ac840869f0c5a0f9a1f4c95b22fa26421f3c18306de143c9bc941f26ee132c0d4868882971bd40a584270ac1052e37a855500160dbc28786f509b614940a589a518562e241ecc5f501720f5e1ec880082971bd41eb852500160dbc28784db0296285c4f9414b8faa1c4c0a543e38bea02e4702414b92ee2c0c552814b0bea02e41ecc62d02910f5e00586f5036202ec06a8e9887ab28641d68b7c825b04b44a943c592c2265c4718d3e8447088c05b80b91431088e42d89528177088c4b080bb132d0dde4cf8a33252e2e0a0f6c1ed181d0dd65598b2317ed0db624a8c0f14ce2efc43d8cf686cb1374671435d8932328a1abc8a713a50cde2368336859b1a7c16642b5863e0ad21a8c48b0f61018610d8060845b123c116429d865a0a72172c00b04ad0b86033917085bb08fc72642d9a20a21d2169c5630bf50a9e2488b3a853b050416e427786461e02010c0db004109867f688b28487109421389ea8453140441387470fa2429492c938d25b2148434f862d0276036c472421986660dbc2878fef1fd6069c0d280db02764de4899862d0dda121a10bd2cd097a036c10c41e989b61364663410f827a13640f4405b821e016a100c49519f507f624a8cfc83e71e7c91f85f9095e47da0f6ccf709f633fa0f2c49514cd06b605783ac829717d433041498fa24a1c3ea412da2fa261a082c44d0e1d03a693185d0814707b402480450e1d026601d879c80d7143c903404b847e0802005c04b00161bdc28d93cd05b1012e00580530016146c03582d90096235c035850f0016146c0d880f7282240f40d68a2b13e618b419b852509de1f444d389bb23c2255a035c04b06e901567f88054801b2c8c4e1400b801a07f4005851b228e06e4035866d09a6190c04c829b27ea03a40a4812d11090266005800d03fa052c02588d70df6232408289a1014625ac027869f01320ef4a0586c081d30a6c859936703a205440f9406b8a3600340dc81fd0296002c37d810501d2085c073940b0132143c1b78b132266307c243806b1d6e2f3a074c51b001a06e4025800b11ae1bec4648105086e14843e78feb03fa052c0f284a3042e039ca0580e900d63adc05181db043318b49bc421783fa013c00541f383e6441a0f2c51b03ca00340dc81fd0296012c00588d70df6232408282770132039c074837700d6120c75b869f134225ac051c0a312ed0796025814b13050036289818303fa052c00586fb0096260c006866d09a6190c0f29495102222ec34985d526ce0c6c2228241042e0ec424381d3028e093c47642178c86060c18d824126ce144c3d0848111da093c0e941e58016052c0fe85130432013a006c00b009e450c006403f807e0792006c513035e003410b4219a7c603a2105c4a30a1e442c873898d283e4de49bb806f09961a220a5c14b00161bec28d81b903fa082c336939d032a4aaa105c1d5037247c4118806b0a7a081ca4a93c905362a3415f900d04821132103c1d523e20794118806b0ada030451841fd8096002c37d88fc83b712f492c833112cd052e00586fb0a36076c251910b0b9a052c2898183009606c447e804f00d6023c0fe872321a2) (ReplayFast.packedGroup 6 0x1fc406d87f7027605e417c8a3d2836013a15cc4ff0922136c28e87d10f9e3fac2d4873112fe24ac29582fd02421ba415c869f0536013c17682bf00d2075474445a98b5227c402a895c8b53124427f85a792ba23744d8456180a2095a29ccc9b1a1e22045814531970648fc61445039606085c61544eb960a2b9c1168ac0802f1f3c3e88feb1fe21bac00b86d688a30ccc6d94405a0722b221e2cb07185e344c10bc32f1b6507ce2158524812b020c17b817880a3014410b809503e6114204ac217078a025428181b119ba10c427f800b0809085e04a8add042e002c1e280950a0233742758503812a2762275cbb319ca223c37a8ce2842f025456e8095078a140c29884eb086227144ea82168a6313ac4e281e9042d13ae28d852509d61f3a264d02d03b9131654b84f115a90f161e286f708a10f1626281b1078a02544ec883b012a2b7410b945c898b0f140288095230a27648b6945c842f0ccc10b44af93f6463455e4451812a3392210ca5b231a31221e2c6f7012a33941e281b109fe002c04a89d9080b2ecc94a8a5a878b1bdc04a8ce5012a1bec27f83c50f9e3fbc005865500a209cc2108add08a21012210c7cf012a01445d88adc880b31fc46c842117390f161b28522820f0bd44224095812a014408381f38ca207ca19bc8ad267226420f9c0f71c49041e005809500a207cc0838425084e15844e284ff01ee50440d89379137a0fa4316832d14f5041e19b81f3078a10140838a8308e302e426d929522fa12bc39f87310f4a1f441f585250bea0802083c0b909b613fc34a92950fa21f543d1872f0e26041c53e4405878a002c2028bde883f0eb45e144058016035451186950faa1cbc3e88731016e24ac085816b1d2d0f16238800b09b60f1427f85230fa21cc48be895c86a702e42648e9c83e707cc213809500a245b441441f383e60cde0d8809483e71bec04a81f300a108664a8918d131107ce00584db043213fc05d916d11261f443988ff103e6131491f8a848433136c29187d10e6207cc3cf917d150107ce0f98353078907ce20f840482974ce45ee40958432109c0a580950dea0cdc05c81f316090cde005814b154108664b9814b8a02136c0a584270a461f54389872f0fa21e8c04a8051043214e4028800b012a052c28084db084e148c3e78fef08a20cf45d142198dee136c28084270a460cf41d4414b812a052c37b83368297025428084710f3e1bd44f840958296086404a85308433169c21387d50e261cbc3e887a309b616a429c800b04322a822d4c14b04322bfa2d3c973043308640a5800b08321f4421387d50e261cbc3d184db1a462f7c29cc0b9020f17d41f58107079719841e580db0c5a47b227cc0db0c5a49f2275cfeb214a1a7c92c862d1fde4b6406d938d027614e220cc7cf04533fac852869f24b218b47f792d901b64e3409d851b0a7108660a587cf045214042b08219138908a63e784db045227ca0d1c1f724d60bac09d81a3177508a67f78feb0a3608a220bc84112dd052e26d85a702961f447f886fb001613e209cc4ff154204e4582414b8f9e3fbc28084510296109c20b414b8df6106402887cf1fde1404228800b029613ac650879f174d13ae3e88ff10a021f5439787cf1fde13ac5f0864116f607dc322828d24fa0c3c06d935505d1052e02887cf1fde140422887d11fe2002c1998bb1029510663e78fef0a02114420bc6fb00a21f447f887cf001610645d884168b4f16a42808437084e169a2d4c4db0a42148c21388d68a63136c29885a709fe109458145a78a4615d627f8b06809700040254545916652820a5c4db029648fc64e453d89d6349a29cc73b044514c626d8530812b140426d8095217208042904531a172240c29044f9960a48fc55044ef892a314a275d23f17bd12e628084b889a746348be8b9687531f3c7f784511931052e25d83a8812b140426d85210a4602540a542b796122bac56182b7159513262fa8a7e898b06448be8be087530ea45d144b9892a1ff2252c73109e1123e09e89c086ef0a1c7ee92e084534b649c690a524b2036c09d869f0c5a47b41bb910b09890146028822918090f5e26f8a5a845320ec028822907ae276419b81b10e2e2b72236c431113607721ebc0510a060144005822907ae2764236848f094a297c37a8a5c894b4a0c39887d10a4a10c467086f519bd123e5da86f5176d11b60058bb3091e1f442368524891f1cc47f8928303ba29621f3d22f14b50f5e66e833709f50d7641688b28453014437b822919ca276428184ff0a421f3c7f7835906af06c456e422980a2002c37b89d919ca0cc45d98a5b09fe4a5c941848906ba076e467873880a3136c02881db084a109c247824b045227144f6899f07ce103440a881f12b63fbc3d383d7036225c2114c48f03b6109c02884db06ae268c206923f0dee254c7f889a5045206c44b34357891e092c0ed842700a2136c25286f713ea105c1ab840d102a207c4b08fef0f4e0f5c0d88976894b123c0ed842700a20cc44f884ff064a48fc2fc881500ba3fac24488b329310f5e280832f034e069429080db02760f5a10bc095042d123e0ed842708e1025627f86e30129076e02881db094a123c05c8c2d03e7136c0f9448f894a076c0058051091e268a252c1db00162e120edc4db00a2076c25287170972497c26484cb8362)) (q (ReplayFast.packedGroup 6 0x1bd402880170dee461426d89e7092213f429087d30e6e1f447f8851b13ce078c0a0931f0a3203a40ea821d218e08c443393c50c422c3c2a192d681d3146412c82f702ee05e4090807d1c924f140744259930a2604456894e83c7255c4e088ad137904c637b801681db030400b8299003e04c437a81b10922136c37b80ed09b613f424885210fa23fc40f1896923a225d20f1c49109fa136c6d98b2305fa276c4e04131802e41148c240c18262014c06041e19fe21cc43a2415983aa1b2430982410536060c9b381e303c20abc20e92d705e23a32060c131002e007c37b80c100ea1a0c0d886f509b6124427e85210fa23fc412c8971242225d203ac6c90536060418d824126ce4fd40ac856d220e01d483740c1802e04c400f86f512ba136c24884fd0a421f443db87310f9e015406089e284b313f426d8db3042e0bf44d189db133d04c600b84db00a20a6412c86c905be279c06d84fd092214843e78fef232204c214cc25909b606c402889e712e609e610b89a084b3005c02889e70dea136c27e84910a421f447f8873104b225544d988ad0dee26ba12cc8e912b903060be843f275e0eb409380c081cf0a6c0ea82bf0db2486205dc2990885007e02889e6802f005c05d81b104f20ecc26d8051017604bc24884fd13e6109c28f87d50e5e039c19a8029078a007c29c8b0709b6124427e84270a3e1f443b18db316460c1c17e825b174d007e36384db092213f4213851f0fa21edc3b18181053642cc11d801f154a2c0c57580b90bea09640e593170db20afa00fc4db092213f4213851f0fa21d8c3e787bb1fde4b0c6d9813f05fa0f7412d8bc3003e2e221eec13f09fa140c67d801f803e068a1e2c4db092213f4213851f0fa21d8c5ba8a91078a2c5a1d9c051017604bc4f980e704f206c41d984db092213f4213851f0fa21d8c5cc8c6b15860f161f18db28767136c24884fd084e147c3e8876317be2c1c69185f501720c747f38db284f302ec028812f01ce27cc37d8278866b19045ef427989b6124427e84270a3e1f447f8853c81cf039c05d84db00a2014c0d883c481cf014405d812f04f2136c27e84911a4631bc33a8d270d8e039a13cc4db04f206c426d8053078902560a0809484f31bec27e84910a421f447f88d2718de0c8436b85eb0c86039e0738c9f164607b60d88b0681cf13f424885210f9e3fbc0d88b07078a464406d82de817701444f980e7017607b4541842708e22f3427e83b3178507b605d842703da29cc51384fd0f3e09e20f6c1ed22fa107a13cc6fb150907b639887d10f1609e2073c4db13e60b94248842709fa147c3ea872f0fa21cc4073833503da2a0c5bc892b024220220f6c08303da2a0a19ac491125d07b605b810a81cf136c4f982e50922109c27e851f0fa21cc42cb40c188ae0c0c8a44017802e06c419a81ed0182014409786950f9e3fac81c84db08a22b24028812f09b6114434a80e7156a1f54389872f0922109c57f8aa1017219042fa9291151e13e433040c1866a01440f680c1025e1a543e78feb0faa1cbc21384db08a21014363812f08a2060427f83dd047e0b7c3da80db054246243a8854d151d0f7622880e715690cd637d80c085971a943de42439932151c4cc40c18362030209cca930f3e2ada060c4db00a204bc228849103da109c09c81b1018200a2073c53f15fd0306028812f09b613fc24885210f9e3fac81c845101ce2b24029823f0fa23fc40c084db160a2b0419086d70bd6404c32180c105be0c6c07a889c81cf136c097849108a213fc29087cf1fd6101455a896b0d3e090c14d804f220e41bc07391290595090e22884ea83db014409784db08a204c60d88972802f04c400b8561092213fc26d85210fa21cc40f68425084e1bec1f441ed8ac2136c27f84910a421f3c7f59039002e461412181ed148e090c26d84ff092214843ea872f0df6288c32084db14fa284c27d85f5146a20040fb80f7241107b624884db09fe148494a87d103da2efa121c4db09fe124429087d112ba1cc48be898f03db1edc398849109b610fc09383ad255e0f7422b4131802e158424884ff09b614843e88ff10262109c0f68951247e257a0f6c731140a45f44ca41318ac2136c27f84910a421f3c7f59039002e04c40f6824285730d4c5124243802e2a0427f879f144508662378a2283db136c27f84910a421f4439880b70a564a54203413189b614843e8873107de082c10c89511216265200bc017048604c48c2818300a207b411f87b504df03dc19a8f2683db158400b826f09b607b453e84fb146907b627f849109b614743e88731016e0eb40f6426f89b609bc27f849100a6169a137c9eb09f62682098c029002f1bec00b85610922109c27f84db0a421f444f88a0512b9005e37d8561002e13fc24884db0a3a1f3c7f581310f9e3fac81c8a470f9e3fac81c852b193904c681c89be802f46140c18051002e08fc2fe81310c220aac0f58203204104c6029823f0306404c321826f04d6004c933831b05ba01148b883350262163200bc56109b6461415c84ff092214743e885a909fe124428e87d30e6e1f5439787d11fe2146c5408a35066225ac34f85af0b8602bc085807d010a217c54087d1147a0c8423485cd002d170e2e185eb0dae1b441908683146228f22e1c26d04e20c3c12081d7083a0bb22d7ca130106) (q (ReplayFast.packedGroup 6 0x40643f0804f07ee00ec86f433789be136453340e78f6e039a19acbc3246629aa185cbdd25362a02183c0ed193909de11e827685ef2a145f0929b13e90bc6420899a81d303a40ba42cb81b61fc215cc29f09fe1bac420862d1a5a32b2157c62d1a590a7e24c881a85334d44435427b81b60c2a10ec21d04b7096c4a1812284b70e541d083a31cd5096673a94b5071e39b210ec4c11ce5086610c821d02de05c471b421d9de605ac73c42199f6e3bac0b68e62803b51b400e8ec502ce38ba10ad33510a906be31681ae842704fc302420b89aa11d434b4207a49a438a051c4f7248a028a0f4c30f053e131a0f1c6451e7d078636d9434838308ec13d91d4837f06fc0e08776835f036c87141598b36133a0a5ce01029e4192098c47f09061114865934a82473f1c7eb839d1ce9037e05b8da51fc62172059c18111fd001e0ac814b0362005c671801714b6005c05c8131035e146c02880d3000e532403087d11fe23ff434192d30bd61cc47ff8121032202bc0598af51fc102ce24894c900c21f4c39b89d9012a2d4a003d4c900c21f447f88731092213f41548c7f11b2290c4dc86c302fa329494b81911ffe4b4c7fe8b9d015e02c40598121024617ac2b1868320262bd45f88b37010607841a180df000e1c3437b880518f61a342f68441079a3aaa0f0c4310dee31ea0a5c51b00a2052c06941af82b2005c477414b8262005c2488add18fa0d945914131829606c4098414b82b2014400b80b90262052c186836500c21f447f887cf1fde1b2456e82172322036c6718cdd180a077416f8bb2826302e437a813082b31bd405c414b8dee02e209cc29b02b20782098d4c9002e014418680610fa204c452d82c9027104c6a648051002e04c418640b98172005c67240ed892213fc19686a503c6129c87f40b981da02e40a581b1002e0f5c00b8cdd00c21f3c3e88feb0e62151c09881af13b233245d98f4714b506be00b8053180903b60288017017206c427f8a55198a12544f382e5252e2eba05cc14b0172005c07681af092212a44ea847908624a4a0d7c017040d03b656d81e908a102e60d7814b002e02e4105821501da114403087cf0fa23fac3988547095e2aac02984c484172b6c52c84df08a1081e2288adc829720ec0a541e3a072050416541af80a204ba0a5c017029633920bcc491087e01843e887b708ae1f4c39b87cf0f7625ac34f86a3220e14dc09d87950b6e44bc0ba414b8296005c028812f08a20d5a0a5c215029502ee362833112d61df435086a30175052e00b85610df604c40a58a5a82ef0914012414b80c21f443e78feb19ca40e409ccce3121631f2098c0610fa21cc421040ed94be11444fd40e9827606ba071c13f066616aa030c4fd0f99007e5d0844c802f01840d880170dea136c00b801f00c203b42b08491084e13f428f87d10dee0144074813101ee3c9c8ae9043241a0c3c07187de8263007c00b86f701da158427e84db0922109c28f87d101aa189c0988427252a0d4a098cff10e6210540a5821881d3189c06a8ff10e62109c26d80e905721e7c23540ed802e1bd400b8061208a01840d880170dee007c030805101da04c409c8a7d1502136c1728491084e13f428f87d30e6e1f5438987d11fe217c436886610d0618b496b854325de188452380951a86284a0a4c07d245904e637b84db05ca124421384fd0a3e1f447f880bf01821a0c09082a714d21b442f88a7c82631bdc26d82e50922109c27e851f0fa23fc453e8a8123a228f2076c0170dee136c00f82e50922109c27e851f0faa1cbc3e8873100c2014405b892b2672048407680c1263e34846d2884d01b6020c746842303aa05da076c4db05ca124421384fd0a3e1f44398885d267231b2060c1591da902fe0ac8f4e80c3007c00b86f500c102e602882ac80c304c426d8051061a124421384fd0a3e1f447f887a30f9e1eec03080170a2a02fc1ff836d018204e4328915d0d3e02e421384fd0f3e2a82060c36d0a2a136c248842709fa147c3ea87130fa21e8c3e787bb0cc218b4379869f018202e655180b907d6052425a836308c5030692f8aa0817f136c248842709fa147c3e88ff10ec61f3c7f792c31b660c1c17e80bf0182096c4ed8bdc81831f5439787d11fe21f3c7f783a909c22f5c32083d4817f14c412d89db170d018600b86f50182014c0608017230a1bdc0768b05002e461402886f7018203b426d82e50922109c27e851f0faa1c4c3e88ff115fe17c4368868300ea055c34180750a2a2004332862d0b621bcc2a192ef040e188493080bf1e223d840308f7281db136c1728491084e13f428f87d11fe21f3c7f792c31b660bf461684db13b61b541ba80d78d0601d2060d1850302005c3648051018208fc47f86510fba4572060c6f701822c1426d82e50922109c27e851f0fa23fc457f91d115c9030626d82e50922109c27e851f0f9e3fbc9618db305fa30b44ed8c26803f030400b80d70dea06c400b801f092213f437b84db0a421f447f8873107d210941058951066e265206bc0170182007c37a84db092213f429087d11fe2183c00b86f709b6124427e85210fa23fc46d982fd01ae1b5c4f840e989a6463410992d28183030407480ec82ef4fcc11740e980a203a40d884db13ce124427e85210f9e3fbc0bb805306b505de10b897281d3005c8c29045002e) (ReplayFast.packedGroup 6 0x1374010803f05ca124427e85210fa21cc47f880b1027232940c88fff1ffa4b4c05781210d0617ac57a84fd09ba124429087d30e6e320c04a8b5c816300fc17284fd09ba124429087d10f6e00840d880b1018202fc090868324f6299a058c2e50dee06c4005931f09fa137424885210f9e1eec28d849f14fa10c47b68f5d148e299c0a082cf201100fe010803f03621bd44f886f71326039c4ae403f80421bd437b81b10a3602c43d480d3007e146c0698491017500fe37b84910536137403087d1214600fa058c1b10dea1bdc28d80e901a603e426e80610fa21cc424881b10dee02c401f40e983621bd437b80e901f307f405d40e983621bdc07484bb092a33dc9178a6681d306c400386f7007e02c439c87310ece1f4414f852508622f5c64c8cbb065206ba073c32313c227ac1b693ae81770c2c690873108621c62058d29b20f22efa01fca2308da29f201dc33109be43fc25e86a10d4618d401d4021804202c401f81b112ba1bec19b853f14f9013e198849109ba12f431a896b0d421a0c343922b024205e201fc0b1005206c401f895d03ca0cc400380bb009e23c403e84bd0c5a0b2ca12403f800e0c34074830d01da2a04523804f09ba00fc533806125c6039c3e840e989220cc40768a231502291c11e84dd00c212f44b587cf0c5a1a7c3b3942526fe41ba05dc331085a0f3c47884bd0c5a507c52640b183622a0a04fc4d107a101562788be08043008405c403b89fe137c29087d10e624a5c99c84ff09be14843e88ff1097a1b140be832700ba1b543848134804300ec010851707b6027ca34805504ae0084a3484df1c121f4439880b106464a6c0c7812713c902c601094691c121f4439880e9016233ec05d8bda81d3265c4f280bb835a3772058c4311c121f5439787d10e62145c1e7818309e61b1c26a843d07b6137c28d80b11bba403c24f80af20d606344608f0c816310c470487d50e261f443db87310f9e1eec27e86cf09be05f45e188b1024e0eb49d782a708ae00cc05883030d063aac370811111bd01561868e090fa21cc402a893913e9015626f8e090fa21cc47f887d30e6e02ec07c84311c121f4c39b87d50e261f443db87310f9e1eec3b384fd09be05f402a89491a0210fc09383ad275e0a9c22b803301620bfc17e83031d56044413f80db01f603a2088c569087e18c431787790eda1fbc3c187e50a6e17fc1a686730cca118c2d98e8280ab38243e88731031241e402a833481f327bc5ed8d25064e06447ff86d50dae02bc09086830bd648ac57a8c9b012a2dd205dc111253607744f7409f879e145c1ed84df02fa060c36284ff066202ec07c86cf0d8e13cca3484d5097a25ac290843d0c6a18cc3e88eab0e621edc0b186a119ee049c1d6927b08ae027c2b4868b0ef5058e1728bc681f30cc427f84df061a124425e85210c661f443988d2120f233da05dc33109fe137ca3481ca8043145c0c1800b079e02ec36384f309aa10f40108bdf0aaa08f419184f3079e137c07c89e509e2049c39f873d0eca1ee422b8459068a1a0c370885107f503e6279800b079e062413b929b0bd61cc43e88525053e10c465e91bb0fc649a4418402180160f6c26f817d0d8a13fc198802104aa125425e896b0a423aac31a86370c661f444c888a90e621edc09383ad08b2115c05886730ad21eca010c33109fe137c1918021097a4a5c29086330fa235b44ef402181f2125401040bb8016062405d816305722f6c5e1899708621c6a15cc189001602ec0b182b913de27940ee901b09e10ae69178d2282c727d469282f71a0210c434d40bb8016137c27f80bb02c61bc412acbbd0a7e263a0b1c33109fe137c0b181cb8a424a5c25e87d10c661cc427889de82c70cc427f848901f2526449f8021847a13fca4c89df106218cc01040f989120cc427f84df0a7e4a6c0ed812c8177002c26f80f90a7e02ec5ec40f9866227b447080f881770cc426f929b0a7e1ce43988feb0fa20ae201dc1890076137c0e580bb061a058c12a8327092238243e887311fe2064436b80af0bd60d6c9ce832709be38243e88ff10daa1a0c3988fff02421f4c39b8ca513ca2d849158095190d095626f8be109221e2c30b87d10e621edc680843f024e0eb422b80af126500ee28b8183061200ea0b1c3310d8a19541ed84df02fa0c340b183270922382425e896b00ba1f4431a86370d420e720b1c30d0662145c26f84911c1212f44b587cf0d3e1eec31691ad06c633f418381630b6d02ee28b81890306092c01d830d09fa02ec0888491252e32944f2411189fa27d424892968177060c0c48517049600ec186825509220cc4362823d0646137c0be8e09097a25ac02e87cf0fa21f6c31a86a50bee1ddc3988709017604440c74255861a13f45298e09252e1f4425289e28397060c28b8189001600ec1d489f319fe2f7c6938277253602d49a2871b064608f42f5873f0d0610b43b28cc104aa20c4696836f03960ddc31d863f1e0a05742e385828753060c28b8189001600ec27f833107522f743788bbe875313fc1d483b3252e1bc44f043b389fe122446b94a103b64a6a1d4c9f119fa125494b439d9fe21c2436a85630bb50dd627f86f086db406c0ee4365893207ca120c2411b310d6e6528bc286af13644cd435389b230420d7c831035e34b21a1cb9518da48cc51e403b89e6))))) (q (q (q (ReplayFast.packedGroup 6 0x4db402841938ac2095c0c982a9001a146c963870083270aa400680f709e61b1c28981831ff2063e1e7820a831b24b430c815c82f315cc23f4111848a3662027cd651c85003600680bf0042013a03ac6c90a2a106a027c04f042e136426e80750df633f203ac32f1bea1d34416821709b2137467e86f519ee4f4467f404f800e01d437d811100c21f447f8818d02f20a6c58290a31402221c5738b07009e124ca488aa0831b1bdc03ac07509222b9c26c8aff01522c1a0bcc17915d603b4562417986a21f3c7f58405160d01d6003817909ba01843e887b71fe206340c7829b21462a84500930700ea0484341927b15cd063e22d851b093e055c26e80610f9e1eec573849109fa1c9c80484610b6d06360ee8afe82f31bd45824175921e1f3a0a0c6fb0619005e1ed8016801b0084156800d0281015668080551509058e24480510a0215540bc94a0812b140447885210fa21cc45918c85174a13c4524400d817e00840068094814b0f3c28791ad12c60de404fc1c72375003602886fb017e0cbc280851b0dee143c1e79147013e23240c694ab259a148409d80db0f9e1f444188697121e1cc401a89e513ea003483c910712c213d423b409f80a2002c37b86fb065e14041ac80e10e963fbc3b487cf02ea11cc292863d09ba10b45e08cb1055e438a04ac163013e0cbc04a818d014a137426c813527fe34020c6c48900a21404471949902f322d441840a589120cbc280835901f21d34096835d04010256028809f02c60cbc04a84d9119206340c74095813e146c0dc816300a213d48a3800b065e140423992cd0a4252ac06d87cf027620c47f58035014a02540bc800d047a0c9416b824282c7014404f832f02ea058c26c818d13c2063e28083591fde1f3c292842d086232b20c6c501106234b406d862d034e3fbc3a687cf105a149492c89e5086233ea0bac32f0a02122446b94a10aaa09841ac416380a21b1c28d81b909ea451c04f800b065e140423994ab259a148409d87cf012a3fac006925b13d5027e00580510a3606e404f86f500a2146c0dc84f5228e1444364800b0a0205d426e83cf09aa11140b194a108e614843e88ff102f207744f541799646262a0bac05109ea146c8a385110d920f3c26a844502c652840ba84d9026a23246428301196105d61978473091e52aa0b1c5110d9213d41e78905106234b41b7864b0c8e153c20981950186498c03384a0828302fc01081630016014437d80bf00421bdc088948d12e62a845838b05064a13fc59f805d252e18b42f581411401058e0058aa102c62c1457f948d08da25ca0b1cae709b252340b180a915fd058e37a8b06829312644864141879e143c27a8dc08273137c26c89fc826b137426c8cf88223137426c8ae881f310c438b40e989be136453240e789be136451640bf817e2faa06bc4bd01a74d9496640bf804202fc55a86fb185a14040698bf90536035c3e780e39082303a06bc86b0dee30ba069c4dd0fd62c8a05fc007230a02fc55a89a1184e30b42808431111e13742918b850f9e1f4417293071fde1edc2288c0f02422264617927b01ae2fe204fc1810536027c36490b309ea33d425b84550d6602b40a89073041e191c325838710621114049815d1c964a3a060c4dd06a502fe55a85011342309c21880bf146a4a545c2800b0dea030205fc775156a1bd4617833303022684613843109e61b1c3f58c0f09b22c8c07194ab259a2fe4097813b012902ee2188c0c812b036c14d90b3220e3adc04f86ad08ee2bdc7da85e7032500860108beb004202fc04a80b9012a02ec07480d303622684060c2e501d203043e887b7185e28d407684df17f20a6c8518c2d201e1a0c4348c0e81a7034c07340e989223062073c0bb130e279c0d889530f161f4439884f11335034e05d81b101821f443988a3525362e12060c525086228cc3c58c16817706c400587eb018226944c38953145613fc19185210fa21cc405d40c18fd6002c06080e709fe30ba060c1b11469025628d86f501f2034c24881b1018203a426e80610fa21f4c3988ff10e6e28d4652813903223ffc9698ffd015e04842f5868315ea0252074c6f5185903064d0851b01a6124427e8c2d01d2329406040f9801606c43f589a1185a03e42188c2681f314943e8873101d24a6c38d8b7c81d328cc2368a18817f1bdc05f409593362fcc04a8b1c817f008405f8bef09fe1bec5f681b114521bc45f240bf81721bec61684dd0a361bec05f80d3036201843e880e90c2e102c51a40e9892213f451a89a101cf4a5c5c240bf8df606c4616800b0fd628d405f8c2f09fe1bc4060d29716f902fe4cd8375134902ee9d7899a80771a9461a40218176008401d81b10dea31b417284fd147a1bc462940bb804226c4010803b0dea02ec5ca8c6d09de11b463340bb8dee00ee01080bb136206c401d80bf18dd00ee0d882e518de195424886fb18da00ec51e40bb804202ec0d88c6f136202fe633853f09be28f205dc02103621bec4d88c6f09de13fc05884dd0a421f443988342816328fc94b8b96807f08c42ae945a804300fc01081b101621bd44f882e513c232944ae40b1807e008437b80b10176030405f81210d061bd41728d2119fa10c415340bb81760b9498f878b0fa61cdc37a8491193a33f40a08095024e05d40a48b76817706c437a8a808163) (ReplayFast.packedGroup 6 0x2b9c3428c0e840b002c186897309ba09e20f4c00b061a12444f88d21086214943e78fef160a1e1c61641218dee04840f881f5111207a444f8ae683eb22244f041f1911233da090c6f71a4227c42188b05185a048438b41e995421a145c241e389ba085a0f0c7cf1fde226464c415580d205520e2c0bf182643a461841afa8d208520d6c48904b5064ea5084968323060c48f418f817e2fa2006c2a900190636062824082c722ac04d415189b221820a2c183116d04ae79384b0823325cc2a98a00819f0c7c067410598aa223c62840e9839a3cc2067c4d9025614041058520812b177431c876d0ff501ae1e7806a810f41a496240758aee01aa02ac40105e60a3a00fc5250a4210c40744015802a0aa4029800c802b001c00f8087002a124409786f70aaa033ca46833302c500560438cf500aa137400f82a9001a01d428085210f9e1f447f8809517621bdc14d818117be27cc24986832456083400a8195062e0914012815107a648da04ac05500ea021c00f82a9001a025426e8b230dee327a04ac4dd0a0214843e78feb1fde114404a924280eb007c37b80cf160e0aa400680750536021c67a818100aa1374067851b09fe14843e88ff1154225cc24986832456083400a8317048a00940a8923711ea44a424f81c680eb007c06780750dee2c1a03ac05509ba007c154800d07b61954067827309fe14843e88ff115ce2a844438ac9064a124c196805d097a43fc2f7858f00e9021e02a801f010e041408c86f7053607940f8855482330414043801f28d2104437b832b02c504160438055003e0aa4006850109ba14843e887cf020a0a6c37b8bb121462a0a082c50109ba14843e88731164604143788191173e02d44dd410589ba2c8c523408780aa007c06786f714022b9c2ba86f080ab007c37d81fd003e0aa4006808700aa1bdc37d8105025e0464090c4d919f9046609f85010a42114412f87cf1a02036c3dd843f03c61192082c01f010e041428086fb0552003408c88410a4a278c2168cb10c8a34b208cc6f70df61f3c5d88d26820b1bec67e84d9092a1bec5918c9c812b4b64423812f01b60a147494055803e1bdc043801f0df60aa400680950a0201544208cfc80ab1f3c3e88bb10e62015204ac087003e1bec0fe8094810f007c37d80cf160901de218842b13a101d616987f4803f001c03b80cf0552003428d81b9228e1bd467a801f00ea0a6c76c81f503ee094c75b8245002251ba03ac51b019e06e427a80770dea451c154800d010e14541e7915d00ea1f0c188811728dd021e28d80cf037233d427a914700ee1b24154800d0a220f3c32881310cf6469200fc51b019e06e467a914700ee0aa4006801f010d03be0988830803f0a6c0fa86d3048a097400f40878a36033c0dc8cf509ea451c03b86c90552003428a83cf0ca219ec8d2813101de03d40ab8311032501ee3288d2c80ef146c380810501b201ec14d80cf28d2127c154800d0372451c67a90b3048a04640fb82531d6e04ec03b80db293e0a1c2b686db1e96195c57f928d02ee097a03bc2a9001a07dc75b82530a36451c8598245019e06e412b808728d2127c14885330ada48ac03b8069024206545798f8307820d144f084d9108210fc44a411983c2083a03dc51b019e06e467a91470e020364154800d02320634067851b020a055c35d8257023206e467a870101b20aa4006807b01de03d40a2844d0ada155c1238287057e07140c7809321ee3a920c7c51b093e51a40ab86bb02b608dc403855a80f733d427982a9001a4adc148864f0c9212cc0e286190ada100440c807b00da44ca03dc07b06e62bca08cc51b0e0213cc08282570d76033c0ab9469093e0aa400681b919ea04640c7869d0ab5046607780f50231063e148828b0c9e192418781ae831b07e40fd818d256e05142b6824703890416154800d019e146c08281b909ea33d41e780ef01ea04c422685570d8e1b2c3668001058a20749f78692831b41cc14481fb1e0a20bc0c6417789b233ea0a8d49f02ee42ca098c50f079e24f2082c51b0e0213cc06c82a9001a04148a381311c56143c0c741318552003428d80cf020a06e495b8cf502a215b400a81f9052206b433b806d011a128c2878130835b20c457941518a361c04154800d0d221a3c0a8828f052207ec1a441518a361c0434882a9001a1a3c20041058a361c04154800d020a1c1c30c81e92869041628d870101b20aa400680cf0d221a3c0d6829b0372451c95b82d5069e04140a8837c835b146c380868f0d220aa400680cf037233d412181ad08020a3c14882050691090e28d8701019e0aa400681b90db64bc4187820f85aa4e7a106c29b21660004160420b8dba1f420e5c38d1fa9071e2ce8f8c835f078425941ad841a0c3c122819385aa1232067c007019e0aa49b6800c828b33d426b41418b8a172c0ae40cf819e001a08cc1050aae0b52067c2a9001a3c9c0d480ce81b31b243638700819f0aa40068f27028a0aa4006814108b6033c14d8db903ee393414882450a66234a067c14108b60aa400681b100a621e497380d9019e046496382c32226146c9cf870082b707ec2e28236828b0aa40068f27055200340298193053606c40a2815b049e093488983fd21623b4c76a4193855200340a0845b00a606c443c815b02330c3c08c414183260504154800d0326)) (q (ReplayFast.packedGroup 6 0x5041dd828d0bbe149a054c7d50e261f3c7f7800d0a02002c0fb8231034616c47a58584814b033430f9012813f060404f404b847e17f40f5804a813f1d4c322804b847e17f4810820300960aac1354051801a19140c089e700a200862878e9301ea027a006c0a5001a008405480dd0df602fc27f80bb11d21cc43e880e28177003405486fb01ba02940108a2d111228da054c0a909fe03740a480a5001a008407380bb0fa21cc447481748177029442080bb0a4505d60528a348293003406e80a909fe0294010895311d21cc43e882f081bb06c400640a5814a1bec00681b101520cc427f80210292124418681e511d21ce47f580dc8293029437d800d036223c405484ff004214843e8873111d21bec540888914cd029600681b1014a02a40108149066e13fc00f84910912210414f83310a7e2b3c6568ce703b623a20a4c00d036202a401087cf0fa23fac398854711d229f204fd1ad09ea0f3c4c6890506f213540618445013d029600580b901520cc427f800d00420f3c05281b10df628ac0ba89e7029223a439c87311fd61f4437585210c5a507ca4c4175801a06c405286fb0042214c0a4c95f11122562052c0a909fe003401081b1014a23a439c87311fd61f442a388d0814b28ac4ad80a512b102a60068021015204d6444800b19fd02a600580a9025b1bec69340a981f2003401081b101521f4406bc00b0aaa1494060c4311a4502a600582a9122901de0948076814b1254054400d818202940068ae711122b02060c0c1014a1bec58240cf9612222457540bf8016071451c40a5a30a033c06080d7000e02fc0528c0f07b6195404a812f0a0221042878174814b030406780d7017e0ccc00384f5030214043c3874d105a1bac316812d026a04bc1e7850f131a5014052413583c633f2096c7871fde1f3c2808840817f002c09680bf18622224609412d80161e1c7f787cf19fe140400585550c79035e0678007025a0ccc09a89e70666232446b80d6826b23246d9412d801627944fa800d111226d206ec4890a89033e37d80c181822bfc00380cf018204b417280dd156a10c429f8547066218cc26c882b105a2b8454c87690f4e438c29280db1062052206ec0c101b904b606080cf01ba2ad42188547105a1e9c6f440dd80162c1a067c00b086e03044b8896712ee46fc41687a7082d030600a812d0182001c09a817701ba305c19980bf181a136424a888921fe4b3425e94ab019e30a434f80db0c5a04ec03a8a3281bb0f6c606809586661b14280817f09b2122c21f90ff259a12f475586a301ba0252060c177025a04d400381e103d20c3419980c108624204316936311ed07a600381e1026a10c40bb812d03e213640738c0903d21fac29241e9879e1b1c27981810f9e3fbc7f5822325b2496423b862d03d107c621883330a02146c29185c111ee42043e7869f0c5a06e40f4cfef271a04ec06d812f00eb060427986c7079e143c696831924e21354482802b043e030c03a937083c304d4218852d02ef04b40058c2e825b04d40bb93ff025a136467b412d826a05dc23984890f0e1d3441693ff1fde1f3c1978501025a124442088b319cd05de09a800b03c205dc239800b0401078609a87871fde1f3c218852503bb002c2aa4135800e04d41ab81dd13ce266c28783cf0016269419980bf0a02222424a81291082033c4d184bd21fe4b34a5587d112a61b1c279862d0d3e036c09d87b703020c6426a821f087a49ca0eec357001611444d24135800e140419780f9026a26bc8df8633105a18143a687a7034e036c09f89e710620d944d4413581f2001c09a82e503ba264418e823d0d8a0cbc280817f13be125442087fd0f9e0a6464c41dd865e14048df882d0e9a1e9c0d380db03ba13644f38831293207cc4e341dd8a020cbc8df882d0e9a069c054848901b6279c4099498826b03e409a845109b2277a09ac633042503e600589f280f7215c4d9407789b20d4421f848b0ea90186444898e801701840059045001601dc030c07b0dea005403080f9026a07745ca889f1581077603086f7002a319a09ac01518d903e600a89b080c3018403dc00b258e001a030c6f500c2002c03bc0f9000d018609a806100ee2224573889f177d01de03b830d160a01ec64e84b919f901ee19e800a80ef04d40308431001613f424885250f9e1f4c7f7873700ee3764550813f109620e45d184e1162901de09a80610862124429287d30e6e1f3c7f78b05092213f4005813f109620e464e84e116ed018609a800700160774030830d03ea01ec03b406193e2137403084c91325077609a89730a0227c46ec8992826b002c37b89eb026a0c3457f850122ba0cf434f833b193104d637b81dd026a01820eec6f715fe04fc24884fd00161f3c3e981e11fde1cdc270883916e1048611f90131066272a07cc23f0d9214543ff915d0ca203d4810886d0812477c2a0944f0c3a0cfa005c6f50dee002c01080f90362048444481dd05ca299c44488e90e86208467b84310f8e12ec26141dd8016008409088890362214c5334121801606c407c80210dee2a0447487310fa2348421881fd0a4903e64f8800b0dee008444480f905ca06c44f5895911d21d0c4c9882103b903e642981b112b9002e00580bf001a1bdc63684dd13622b0407c8c6680170484005830d0dee07a4116820503e2) (q (ReplayFast.packedGroup 6 0x1c5078b9080431acc98a401f843a06b400f812307323f2a00fc3a517e9005e7278f6d02023a5a00ac1d10c0609a2006c50b09a9002e00380308013073c003c015001a002c00380b926da0082003c007001a00a427f803b0d9e137400f8017092a26b46288105086200245c64017803e00ec26e802909fe001c00b85210fa21cc47ff805d03764a5c3788b8c807700a427f8007003e00ec24a89ad18a2154c5c6849105c900ee00f8029002e46140c1800b0172137c27f85210f9e1eec0038017001a03dc793851700760b940288831006a01d423a809509e6018203ac00b0d2e02e2028c9e7252e2e3a01dc00b017213fc0038017001a146c22d80ed00a200ec030c0b1136500ee22d8f270276145c07b83cf03061b1c27984d5087a046c225846708ca3bec33f803b06c60c6c175828505f5014607b818304de42840c88051186d007e00380171479002625f8522800f002400f807703ba001c24882e5061a003428d88d7032612ec94d83cf0a1e0dbc41887390e3e03dca464009803e01843638491000e519c2798489001a002c28d8193079e143c1b780ef1a5a20c448280090c9e03dc0a9817880c31bec00f806100ea0b9403d946709fe003428d88d70976064c94d855328221ce41ec890280f7007c03bc01703c901d6248801e80c3077400f405d801a0b9425f8e0880a308fc2fe82030c16190c03081b8803f014427f8075002e007c0288a67002e01da028c05d003e001c00b800d001624240288853061a01d447485010e621f44292842d056e4c740ef405d802e007c478805d09fe14843e8873111d2005c533801f002e017403bc711150101860c1823f20260c6c06580c5054203ac23e802480bb007c028800d10a60c3403a850128220172028c017001629ac4448a84803f014427f800700c201dc03a82e50d8a13cc363801700f612ac26c8a2b14c2291450e86fb065a0a5c18e801f0f9e3fbc3bb93bd047604e45438183012901ee00b805109fe01d4533805109fe018403a84ff0a421f4c39b8017001a146c0dc80bf148d01de42984ff002e01dc3e78feb2072291a03bc01706a2256437d801e80c3014427f806100eb137c6c4852080c3018402884ff002e01d451586fb003e1f3c3e98feb0e6e01da03ac06100a213fc29087cf0fa63fac39b80750df601de00b8a6705ca13fc00b800d025205ec12b8a23142629f47578751029e046203ac0170fa21cc448c406190a6005c19b80170136014422d80170a36127c53384ff0a421f443db843f025201dc22b8683068a114a028c6fb005300a439887d101ae03e2014c01700162492010d185002f06c401480151582003400580b900ea018400b84dd0041005e03a8061002e01d4014801512d200540058029136a0ccc37d807b00a101d603a8029002a003405280a90176003400a802900ea029405484ff001602e455f888f152a0b940768055157102ee27f84dd00520054228812f0176314420c8840817713fc26e84310832148a054c00b01722b0c6358c570862227c0878b9900aa30e2052c07509ba00a400a800b017226d44b489ad0666114424a84bd01a604ba04ac3cf22b101d603a8061012a00a400a84ef005200540548ac0812b13fc0978491012a00a400a88410a4a10c46284095802a00a43e78fef08f22b0203ac0610052005400580b912d226b44d9833309b212546d994ab259a143403a90fe80c300a400a800b18dd017600580ce805300a402e888903622b9a014c05d014a13740068029001602e4010c45100410176014805d0df6132a02ec0a500ba00a400bc00d001602e400b8021825e06043228020802f003437d8655002e09cc04a8cfc80bb00a437d89f080530174367800b0051017602e8061092a33dc05d800b0172124409781b1092a13d40068411291a528467e82f5027a1b1c78490f301dd02ee218849103620b9424a80a5002a0034a4684bb19fa3abc05180e9044901860d8806115fe017403080bb01822c142188ae7001602e41e7850f001602e427a81810d8e135421e85250fa61cdc3e887b70f9e3fac05284ff001a1364094845901ba2b24341832d020e087c37481fb0599030602e80bb00c2002c28d87010d8e002c05c84f503020f3c21885250f9e3fac05284ff001a030457380dd82a22a3a060c75122363e3205dc06115fe0174218851b093e3e32030c05d014a018409780a989fe002c05c84f5001a0f3c11487cf10820a7c292843119f232b436384e501dd0186006887708a214b423c813f09b210c43a48c810e6e3abc41c8b5a80bb235c052800b0172003405488890642277c02e85eb0be6082403040a98362029400a800b017202a44f589f113c2273c4b984d908560ccc228850d192e23dca55807580ea04ba054c0a509fe27844b984d9108211443e783d9025d029609a80a5001604b2052c0f900160304052800b03622c1c280800b0152210467f40a980161f3c7f7884b193d02960058029015204bc0d8800b160e140400a800d001602e405280a30aaa14943e78fef017633fc0a88b788153002c691800b03da124429287d30e6e04fc41c845b002a003400580b9014a028c0548b78817f34a40834055830208fc2fe9307019a09a42bd80010092294402a407581b61a7c316813b00e902ee37d84f503ee08bc11881a3058e15c435a901f0692) (ReplayFast.packedGroup 6 0x29c225814d8cfe0c6a0a5c025022e007209ac3ab090a13b41f8840f0cde02c40a281f2802340dc026910523320eac2c084850b4a01340008011014e0272031cf930cb619747d240578cde457c0584027a3320eac2c0848500ae009c89885a4804f009c8cc83ab0b0212147278f6f02ce3c22013c05723320eac2c08485004e071c0b781711c5e44c40a24027804e015e2c084851a32005c02691052332160424283ab0b4a05140d490d520e6230a013c04d0b020d8403c804d01420094000910523320eac0318581090a0fcc02b8135004e046c8bc4057814216048aa805703aa47020a3c66702b1051653a81710e0904e6117917505dd007e00f83c9009504d60b0816902ca38ca096c1e1019d04ae0a482f5020d037e1e380df009503761e181e5009501fe93393428097012c03f86ff197501fe025807f0dfa32fa03fc04b00fe06d4568407f81ba33044e7804b27fe2ffc0958a6300fd04ae02589cf175648bc03f40dd8df2012a03fc1b71499001e003807f01b9049610d821121f23b4c7ac410f845a04d2082c00b020d03e605886fb02f503de195817f0eee08ec73d40f380de4362078c30f26b9037e0f581ed039607c473740cb9e4a3cd2062c3210dae139c0ba40a5820e0be406740819f4219647d1407586420c945ca406b81f21814028400d89da0f3c006404f942a072476281691dbd011e5d983e719c501160d8805b020e016c0ee8045024a1b3c0eb80f0808b07740228175008e01ac027817a80d73c9c07b823f0ec2051c0a6818d265a0092027c05b03061b1c27986fb0dea403c30f929f0a7601ac329857f1a5a09c425180cb018a074c0a288ca808f02fc02380b501dd011e077804502ea02fc023804f025a3d1c39c873f0ece1cbc3bf80a5106234b406d80f70c5a06b487188a5065201d409c86b3029501fe093810e809f02fc02d86f5009e043c0808f470e721cfc3b3872f0efe074441880db01ee22940c7404f817e0c8c092818b0e721cfc3b3872f0efe0184025883101b603dc45280b8808f011c0f1805b0df604149b6832302fa04940c587390ece1bdc37d81f500ea06b411e83310eee47e409c8e01029e09ea023c04519ba1bec0bc4045817e07f4022804703ba013c0f1917d0e7e1c4c3d284e9085217d47f283cb07d5013e02280ee808f02dc833404583fa069402280db017e067c0ef80df0161011605f81a5008a092c0ee885d016e1cf439b876f0fee04ec0a48125063e116c17a81bf056a05cc2b58085010601fc040908f0e9e424c1b3804b06de3daa022c1a503fa02fc70080db008a05dc06f8190808b3804079814f28220f6c2898183025618b402382a3008a203c1bc86b506aa4ab2023c6c707b60c6c17482ed1d221ab435a880f1226076413891092186514c023804f0472172c2c680070946064c1ef8eec82571bd43638e0101e6053ca08818302561ab435a880f008a0c6c9b382e91226194c74881d904e24424a2982390432172c2514045861e0a84135826d008a0aea095ce0101e6053c17782ed061e0a8415181ff0b7e04aa0ffc1ff101e0d020fec05b03fa1bec08241fd83fa049402d86fb013608060eb862b1dc907f637d817683eb1b14361807483d300fc7b9402f864e07a428386c5005d07ce7d881f31f7a19747dd41f39f6207cc32d8fb883e719647d841f183da0e2c73b41ed83d6072c1d083891ce1072e1d283a3039507ae12c94b5074e0e447e841e583ca0e4c1cf83e483d3141c16d41e5872607941cc83811ce10796735838d1f8504de223813683c702c437e8d20805f05f42f8802e8077127401d41e181de073408341df823207760d880d6837f049481381be82db13b48c3411f865e038410392c2809f013c7668f1b02d63912027c04f1dd2057c730404f82ca058471a4027804e013c0b8816f1c59009e71e8f1902da3b1a001c003023e0c5401385eb141101ee108800b036201ec08082f903be026494081dd03c2028c5d6805083c342847c5805c83bf020c08082f91c9d077604c870a83b74ffc05c41bf852e049415941a79fde12b40d341a5820e016e00580be805f0c9c45687ad0d6220540178fef037e069402d81a6838b0e640e24007800e0a020ebc0070fad07460038312839f001c35b41c5800e10ea0ddc00727f506b60038c228347001c21a4191800e345a0bdc0071a3505e60038cd882ef001c53c4175800e335a0a9c00708710546003849a8293001c6494139800e325209ac007181504be0038cf0825b001c6794123800e2b6208cc00715f1043e0038c4e820f001c6304105800e318a080c00718c903e60038a9c81df001c5e840ed800e2cc2075c007163d03a60038a8a81cf001c59c40e3800e2db206ec0071475035e0038a7681a7001c5b740d1800e2d62067c00716d503060038432817f001c4f440bb800e300a05cc007184102c60038d148153001c57d40a5800e32e203dc00715f901de0038cda80eb001c68f4061800e347202ec007184901460038bd48097001c65b403b8a0e22e2009c01325b6017401d401385ba0284009818100c20144445804a80c34dec00981b70e01017632292da80270b74050823f00260144135804501a101462f58611004e012a009d2db05ba07dc11f80a10026499c86190ad0682075c8e2856f046500ee11f9389202500c6357864c8053)))) (q (q (ReplayFast.packedGroup 6 0xf3c36d86fd09ee1b1c0c080950a1e20c410f802b09460de4019814705f502869b792d88137138c5334097830a0092017c02f022227aa017c02f13b217c405f81b50f5a049c573402f93b20ccc017408f8656364a046c0f70e71021609e80e680cb01940e8407f9d2e01fc76f4081a2de188a003c05b0362026c0038045035e127c771405f8df6002c0d8809b000e080202cc0dd046a128440640579eda03f475a404d80a2034c0e68100808301c4117402387822b5c06f400f8172003c02d810700b6028c544804101de2eb408c86f5009a008c069404d80b6028c0028eaf0259010602d80a3020e03bc02d80411fbe04ac76f804b825204ba020c05b025639fa007c0b91512060441e823f00b61b1c800800f0cf2222c20090db02b9008e0fb8023227a36f201bc045023100ce09a81610296012c7c3402d823619da00cc3f50cda007a007c6db04a100160028e47005a3ccc0b88f2a800b003c020802d1e663cac0b4816f1dee3b3c03481132162435400290470366016a002cf2b003200b4799816f1d9e05a477b8113001e01341dd8f35075e3cbc2c580590f2642c40cb80690082005486a91310f2a1fb43e28025068a3cc4164829b058215f43c483db237a015c2ef81c31e7a396c29a86711c1a00140924019805a3ccc0b78ecf02d23bdc089800f009a0ebc797804100d200941a38d8d00ca017c7918ead0352029c04e9046801f3cb400c804d005a3ccc0198e87001e3cbc01b80590f261f040a8844f1d9e44c438140598032062c0264037805a013479680331d0e003c1df8f2f0b323c8c115915302a6492405e400f809a003c1b780bc801f00f402683b51e6a00dc007403d80da45c2007c02d1e6608448548ecf001e1c0a019cf2d00323cc4026802d1e6600cc1f080591d5a019c01e844f1d9e46041088081076a3cd44db90330fce05f4a2680ca81033cb402c8ead00ce00b4799804d003200cc79883e1007a113c767918104223cbc1df822b1e563c8c032859903221e5c3af913b227e1f2c164827310163bda01ec03d02a1016679883e1015e006402680db1e9a016405e836f1e5d016602f81a3030500f63df81be80333cac22d80bd00ce3cc4026802d1e660d1c6c680591e5e0ed41d7840f1e6a3cb479c80cb0abe05bc2c38019038e3b3c74387e9007a02843d78025022e45e4060819b07b642b202cc04d005a3ccc22e845f1e7a3bdc0408211010a0b9c02c8f230eba01942cc81ca810b00b4799845f1dee116c8ad80bc810300b4799845f1dee116c05e8293231101360168f33009a3cbc0a68f30809b3cc40168f33009a0204796875b1e69016616482e700b101fe0ca807e80b344ec791402d8a5e00b202bcf25039d00de2c3840f1e7100b6016910b1e5d00b624f8059005a0d8c06e8f2d1e62015c79a845b03ba0844046808f017e021404b878f206626dc74380a1004a143c01b40978b16062a01bc44700ae00b479a858b06c6157c1a3878f0f2a40cc3f681c50caa032c32e84291e6e422c01b8ecf0226121c1fc85930e021b7c1af4085817e00b479a858b0abe015c75688711e9a016c3c787951dfa40cc3f68ecf038a00dc214908a80b3015c1dc8e471e5605940b58ef71d9e016c77f4057805a3cd402b8e47010a3cc202bcf2b005a3cd47988177029e3cb4797909d0082471c0368f3b012e3cf4339821104621624864910d08b6121477b857905a23cdc353865d0f8a04ca016c1d91e5e00b472383bd1e6204743c68f2c805b3cc429781d91e5e05640f085c500ae0edc796802d00b202c405f80ff0852002c75681e5031a1e3c81981930aca15a479b914b1e7507961a38d8d0b2a16442cc8f3d1e723c8c37782890fb2194c17185e70635068e85381a283c314bc0eec05b014a3caa02bc1d91e5e05641db8f2d0caa173402b8ead02a644bc3c887af01820f7c3368f3682a716442cc8f390b7e3c8a02bc65502b2016407f805702a63cdc3d5866721263ce42c8818c83b314bc1d884a283ab44e406841d3864e0c9451141d1a34e06320e5c7950319070e2d181c2839333746138d2315fe29f43b98d20826b3e047c481351f2d05867bf81611ef5071e1bf85b4838b0dfc2dc41a386fe068a0a9c37f02a506fe1bf834a83270dfc1a6415186fe05420c8c37f06d506361bf836883170dfc84a418386fe0d9a0bec37f0b7903061bf80c080970e6c0254179885e012a0bbc397009505861c7804a82b30e34025414f8716012a0a6c3890095052e1c2804a826b0e0c025411d8702012a042c3a5009502061d0804a80af00b40e240318a2200c2026c3950095009e042804a80230044013804d0b0202fc02b915f06c1015e01380bf00ae020408e86f926b1047601381118dfe02fa040c80d004e02fc2858581009a433c882919907560044242854b257220d408b811b0039015e0088027000201342c0805706c2441403c83f5022202fc012850b07da11242a8915e80af009c05f8581009a0d842c0804d0002441416c801100ae0a14200814d0019015e1b0806300ad00460088581009a0004882802705120474141880d224a16b409a815c80c73e4c0318080826b0bcc224800d017d0476008880d0002013488285810b5a0fc48bc82f3089204741a74011a3320dbc000804d220a160416c9199101a004409a91790756121403c814b0036) (q (ReplayFast.packedGroup 6 0x2c00080050362060406c8701002604ac0a4813d002a006c0cc801d1c9e3c240168677012a043200ed15d00160014059943d03ae18ac78e401b8026002c0958149027a0054007800b02560014380865122ba00040d88e4f1e1201a423d904726ee067200ac0b901c23c244058eb48027003c00287010162002c00081b1030202b431680130172038400a892703de09f43b587150212040c0bc80af03ae18ac1b78ec107f2275c7594015865e038438080ad0c5a1acc06c800b027606843a3874b1fe21cbc3b481030382438c057809d005215ec0634013800a1332007c1b1000a003c0ab830d027e002c011400f803a004c00080050362006c00780151c5641dc93580f10546468c925401585920844186813f0a0a02c40058021258603846ab874b02f21da400a82ef1e060094789811f0dde01aa012c6310cb601947878f011e1500560f7822b04fa196c787400f803600740098005061a04fc28280b1001606c40078025004200040d880e11aae3aa403394c1284e005407282271e1e0bbc32d85931e25009609f9451241e00860c7810f0359006e00e81b1011201a404981550542004c058800b000200140c080d90e020c6c010801b03ee450412e86ab028200fc031401b81b2006c18685050162200c05c860d049203846ab8ebf0bc6196475e4021836200748948013000a0c3428280b10002003c98380b91aae10a40ba401d80260014186800103620074012800f0041009609f802a803b004c002830d027e002c00081b1004a0074015c1571c7500961868021827e38ec4018e2901c202e200ec1b103ee010411b822f24ca022424f801c80270014186813f001606c40528013052605547844013801602947278001804201f40098033004201f4012819700020512009c02100fa00ac0098001032e1692009c02100fa00ca007c0550025000601080010362003c079819c80573c24010816502ce3dba011c12b1e1100860db8001093d005e054822d15cd00060db805b000206dc00281d70c563b0407d8e9f032a0af2000c017000206dc0d880050912036c02d80a5010603a407680e301a204a4811913900720c140d38814800306dc005801700fa128c011802109ea00040ca83cf1a5a3a14272879906bd000627a819d01920002010c1b7002e128c01085cd036e01f411c880d0c01008601181b70016001431581d7002e128c03e81b103021c0406c8031057a0dbc19e915d249e0084354914120e6050402c4023836e002c002862b03ae06c44eb82bc800313d40009307079e34b42b387d9045d005e00281b70106008c071800b01da00ac00b8049036203a406d833d01a64b643a38ff103a901260db802b00fa06c42d2800b13ad008e0db800b004e00ac00b807d0362008c012804103ee5304287836f026e02aa020c22f046e0124932402380fa005c0158027036e002c00080050362004ca60836f004500060d88001019a4c1c4eb815b0241000627a81b103020004527819d01860324038926d155100060208049000204dc04a4041845e07dc4eb402b80fa00aa019c1950b49003e03e800e802f01f400b802b804a0654007cf8302e2003a00bc017004b01f42d24017804e06dc1b7800b00fa06c447c8759088e41b41e0400f80fa06aa004c1d703cd001636381b103021bf402d8025001209cc00786db000a186c800823f01ea005c4488603054a1d04200828d03f616841708221019d005e02d870f022a058a002c6fd0df602c402d86f50362029c37e805b014600140d8800904e6003c36d85eb004a1bec05884f71eee15ac00b806701320204048802b1eae07a41dd83b51ed23db43c28f6a80570a241159438802f06c437e800904e6003c36d8f7700b6028c002810705623b7c0ca80168013009437e86fb0162016c37a81b100121b6c007802b0146046400293ff00a201340538e7f21a6019c020402b8dfa1bec05881b10dea1dd402d802b0852029c7b6400989ee0024370402b824601dc9ff80ba801306c437e86f500b61bec0588009004a5144053802b00ba01c402b806f0c361bf402d86fb0d8e060403980330636099400b407380b6099c13181630e1d015ea608aa900ad0176a2894c10ead015e910822101d2034c9ff80ea806708bc457813911cd00ae0d886fd00b60094a2894c100ce1d5a004c1b1004a1bf402d800900ce434c015400983620094a6086fd00b6002435f802a80131bec37e805b014606c401286f50d8e060430c860725c20c6c004802b93ae1c3a004c3cf21a60fd4037807300e20374117854902721c94052941d00123de2012c6fd03620094007802b01c206240ef402b83621bf437a805b0df602c40538eb4804b1bf40c481df0056186c37a86fd0362016c37d80b1014e3ad401980e10dea1bf4363807b004900ce0d886fd0dea016c37d80b10056029c30d86c727fe015c1088083006602e481d90a11c9e193c9f04025830201740698753207640048508025054a100202bc6fd00ae02e43a9903b214208fc31684010c0a17a40428025906e07e401240578dfa1b1c019c2df017100ae37e805b014617ac37d80b10dea06c400280330056029c05e92570562015c03f40bd8dfa0692053c0a50256018408c8eaf03b500ce37e818903be1bf402d80a3000a1bd437d80b104ae01840a193ff025a052475780b88057) (ReplayFast.packedGroup 5 0x4bdc013803f03f2327400780931aed009667180250053006c6934025802202dc21493ff0e5a30b406d823f2076490c316872b0e721814085815f1255004e0088025003a00bc009804712622f742fa802c8027008400880010076006c0188bdd1a4e006405a80290e56004a018c011245e00cc5ef40198022349c9ff8019185a0c347578143193900be5118a810be600b40e9801b150600a440a809b0dad00b6010808701aa189c74e402580222804550922f003a2c12011c01114b6338c0238ce514c62b72008c011000e008c371801d005d008e00d89f28023006c4f98017000e25cc4ae8033003a27c2007d0f300220dbc1bd8475006a003a008d0f3006200b4a2b9433006e111c00880351046008a007c00f004900de00781308047008c8184011830a004200fcd2719fe0ce48748c6e80330ccc01b40118d961124006400982ba182c41e400180020044108914d0012392403691cc80030044007821120aa00f400f8211000200442cf8ba88023084401880190002474c0084019801600b410884030062084406f866b01150046016800f20aa0b8406e400984220104004914d04220024007800120aa002c2b7801100323502008ceb1008100261088009008201e40078221239a45c482a4009808200440044041805a16fc018401f8016007a004c0011af6002201fd0c9005a0a24018403b962a2ddc5098d6116ee2dc42f98b148073045c4ff90b100860022017c9f312ba00bc4f84025804a00e404b80948073003c0c39010800305b4000400d801a000201bc03b000100ce35e800080631564000402da1d60002015c625000100a62dd8000804b14240004023893a0002010c6ff0001007637e800080371be40004017836a000200ac5290001003e2768000801714bc0004009a0ae0002003c1b70003000405f4005864e1b0c17a8297011a2b1a000c0070372003c0058001025a003c00580a5000a0004004400f802e005400e801b004202e40bd800f0dee0004005807501de0dc40304021802e005400786f71d5e018200ec05f001d006e00281b88003003c37b80070232002c0838015000e003c0dc8005013e02e40dd801b292207d4030832101c205fc00a8007037200045e980a11a761d1c057869f1fe20a548fd80c48037001c0dc800502f5005e0038118802b003c37b80150232003c32a80f90016005408381b902920a5c1908001025604f400b8735009605ca00bc13d0d8609d407b80b8802b003c32a80f90362041406b8ac700c2052439c8771053a01140de4013804e05e4085400f801e001c0dc400f801e04140d880050026005c12b4013806e067c0dc800f801e))) (q (ReplayFast.packedGroup 3 0x12000c011002a2c1c5828a0112622b740158feb156a18cc19893d10dce0c3434f800b0002013c01c848080030004547800f0672001656090e915cd000e00880130032000c00289310036339401193ff18090016002801b150500160088a5b27fe28d411f9243102a47440298a3c800700440098001000a284c00d8a8327fe28d480e92e503f207ec0018abb0012003433f9000800b00640198025004e006c00f8c9f000a014c637401f8002006c00f8b78804f006c6174025802200ac7f780330002038400d8b79011e007c64f401980222a040128019185a4ffc0144019802200045bb823f00364cb4693801925ca) (q (ReplayFast.packedGroup 1 0x348a002c02114fa00cc0f140038036007400880210002348c66e8aff000e29f469081c9081a298c5eb4001800e00740098003003628040008b0500a6) (ReplayFast.packedGroup 0 0x5c0108001000e2bfc00180050036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35899 : (runProg 6 (evenMask 217) (s35899,get4 s35899 0) p35899).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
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
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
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
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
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
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  intro h12 h24 h60 h64 h72 h76 h80 h96 h103 h104 h106 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u95 := (R u128 (R u96 (R u80 Z1642 80) 96) 128)
  have u94 := (R u128 (R u96 (R u80 Z1648 80) 96) 128)
  have u92 := (R u128 (R u96 (R u80 Z1651 80) 96) 128)
  have u88 := (R u128 (R u96 (R u80 Z1652 80) 96) 128)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35899 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3829,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z979,(R (R Z5070 u60 60) u124 124),Z979,Z979⟩,⟨Z1975,Z5553,Z1975,Z1975⟩,⟨Z2762,Z6546,Z2762,Z2762⟩⟩,⟨⟨(R u12 Z152 12),Z4232,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R Z1173 u24 24),(R (R Z5190 u60 60) u124 124),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2238,(R Z5689 u106 106),Z2238,Z2238⟩,⟨Z2942,Z6918,Z2942,Z2942⟩⟩,⟨⟨Z366,(R (R Z4612 u60 60) u124 124),Z366,Z366⟩,⟨(R u29 Z1471 29),Z5308,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2386 45),(R Z5852 u106 106),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u128 (R Z3311 u124 124) 128),Z7318,(R u128 (R Z3311 u124 124) 128),(R u128 (R Z3311 u124 124) 128)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4795 u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1819,Z5426,Z1819,Z1819⟩,⟨(R u113 Z2558 113),Z6260,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3620,(R (R Z7646 u24 24) u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3879,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1004,Z5097,Z1004,Z1004⟩,⟨Z2042,(R (R Z5578 u60 60) u124 124),Z2042,Z2042⟩,⟨Z2781,Z6680,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z221 65),Z4332,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1292 93),(R (R Z5219 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2293 u76 76) u124 124),Z5707,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3011,(R (R Z6980 u24 24) u88 88),Z3011,Z3011⟩⟩,⟨⟨Z459,(R (R Z4684 u60 60) u124 124),Z459,Z459⟩,⟨(R u29 Z1507 29),(R (R Z5337 u60 60) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z5869 u60 60) u124 124),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3375,Z7381,Z3375,Z3375⟩⟩,⟨⟨(R Z745 u16 16),(R (R (R Z4823 u60 60) u72 72) u124 124),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1835,Z5449,Z1835,Z1835⟩,⟨(R u113 Z2605 113),Z6392,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3670,(R (R Z7673 u24 24) u88 88),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4024 u72 72) u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1076 93),Z5128,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 Z2095 45),(R (R Z5614 u60 60) u124 124),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2820,(R Z6771 u104 104),Z2820,Z2820⟩⟩,⟨⟨Z281,Z4420,Z281,Z281⟩,⟨(R (R Z1355 u92 92) u94 94),(R (R Z5244 u60 60) u124 124),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u109 Z2317 109),(R (R Z5787 u60 60) u124 124),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3051,(R (R Z7115 u24 24) u88 88),Z3051,Z3051⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4723 u60 60) u124 124),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5375 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2510 113),Z6006,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3456,(R Z7516 u92 92),Z3456,Z3456⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4847 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1866 u104 104),(R Z5492 u106 106),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2660,(R (R Z6454 u24 24) u88 88),Z2660,Z2660⟩,⟨Z3729,Z7734,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4138,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1127,(R Z5172 u106 106),Z1127,Z1127⟩,⟨Z2209,(R (R Z5644 u60 60) u124 124),Z2209,Z2209⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6834 u92 92),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z308,Z4507,Z308,Z308⟩,⟨Z1400,(R Z5292 u106 106),Z1400,Z1400⟩,⟨(R u45 Z2334 45),Z5813,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3209 u94 94),(R (R (R Z7230 u24 24) u88 88) u104 104),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u12 Z568 12),(R Z4767 u72 72),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R Z1763 u106 106),(R Z5402 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2526 49),(R (R Z6186 u24 24) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3527,(R (R Z7573 u24 24) u88 88),Z3527,Z3527⟩⟩,⟨⟨Z926,(R (R (R (R Z4886 u60 60) u72 72) u106 106) u124 124),Z926,Z926⟩,⟨Z1937,Z5508,Z1937,Z1937⟩,⟨(R u113 Z2713 113),(R (R Z6486 u24 24) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3852,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z984,Z5079,Z984,Z984⟩,⟨(R u103 Z2019 103),(R Z5566 u106 106),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2769,(R Z6570 u104 104),Z2769,Z2769⟩⟩,⟨⟨(R u12 Z161 12),(R (R Z4243 u60 60) u124 124),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1193,(R Z5201 u106 106),Z1193,Z1193⟩,⟨Z2242,Z5693,Z2242,Z2242⟩,⟨Z2965,(R Z6948 u92 92),Z2965,Z2965⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4655 u106 106),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 Z1476 29),Z5312,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2409 109),Z5856,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3323,(R (R (R Z7332 u24 24) u88 88) u92 92),Z3323,Z3323⟩⟩,⟨⟨Z671,(R Z4800 u72 72),Z671,Z671⟩,⟨Z1823,Z5430,Z1823,Z1823⟩,⟨(R u49 Z2577 49),Z6288,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3639,(R (R Z7654 u24 24) u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3883,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1019,Z5102,Z1019,Z1019⟩,⟨Z2046,Z5582,Z2046,Z2046⟩,⟨Z2785,(R (R Z6736 u24 24) u88 88),Z2785,Z2785⟩⟩,⟨⟨(R u65 Z233 65),Z4353,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1307,Z5223,Z1307,Z1307⟩,⟨(R u45 Z2300 45),Z5759,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3037,(R (R Z7056 u24 24) u88 88),Z3037,Z3037⟩⟩,⟨⟨(R u12 Z475 12),Z4694,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1564 29),Z5342,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z5978,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3388,Z7495,Z3388,Z3388⟩⟩,⟨⟨(R u80 Z755 80),(R Z4828 u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1840,Z5464,Z1840,Z1840⟩,⟨(R u113 Z2615 113),(R Z6408 u92 92),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3679,(R (R Z7683 u24 24) u88 88),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4035 u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1091,Z5136,Z1091,Z1091⟩,⟨(R u109 Z2128 109),(R (R Z5622 u60 60) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u103 Z2829 103),(R (R Z6806 u24 24) u88 88),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z291,(R Z4444 u106 106),Z291,Z291⟩,⟨Z1360,(R (R Z5255 u60 60) u124 124),Z1360,Z1360⟩,⟨(R u109 Z2321 109),(R (R (R Z5799 u60 60) u106 106) u124 124),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7180 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z554,Z4729,Z554,Z554⟩,⟨Z1733,Z5380,Z1733,Z1733⟩,⟨(R u113 Z2514 113),Z6052,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3463,Z7529,Z3463,Z3463⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4862 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1870 u104 104),(R (R Z5496 u60 60) u124 124),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2667,(R (R (R Z6462 u24 24) u88 88) u104 104),Z2667,Z2667⟩,⟨Z3739,(R Z7743 u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4170,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z5176 u106 106),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2219,Z5648,Z2219,Z2219⟩,⟨(R u128 Z2868 128),Z6841,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R Z325 u39 39),(R Z4564 u106 106),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R (R Z1407 u92 92) u95 95),(R Z5296 u106 106),(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,⟨(R u45 Z2338 45),(R (R (R Z5840 u60 60) u106 106) u124 124),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3234 u64 64),(R Z7243 u92 92),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u12 Z575 12),(R Z4771 u72 72),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R Z1788 u39 39),Z5407,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2530 49),Z6196,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3540,(R (R (R Z7633 u24 24) u88 88) u92 92),Z3540,Z3540⟩⟩,⟨⟨Z932,(R (R (R Z4895 u60 60) u72 72) u124 124),Z932,Z932⟩,⟨Z1946,Z5516,Z1946,Z1946⟩,⟨Z2731,(R Z6506 u92 92),Z2731,Z2731⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z989,Z5084,Z989,Z989⟩,⟨(R u103 Z2023 103),(R Z5570 u106 106),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2773,Z6584,Z2773,Z2773⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z4254,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R (R Z1199 u88 88) u95 95),Z5207,(R (R Z1199 u88 88) u95 95),(R (R Z1199 u88 88) u95 95)⟩,⟨(R u12 Z2249 12),Z5698,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2990,Z6953,Z2990,Z2990⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4662 u60 60) u106 106) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1494 93),(R Z5320 u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2420 109),(R (R Z5860 u60 60) u124 124),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3331,(R (R Z7338 u24 24) u88 88),Z3331,Z3331⟩⟩,⟨⟨(R Z695 u16 16),(R Z4809 u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1827,Z5438,Z1827,Z1827⟩,⟨(R u49 Z2587 49),(R Z6360 u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3645,(R (R (R Z7662 u24 24) u88 88) u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3984 u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1037 u88 88) u92 92),Z5110,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2050,Z5586,Z2050,Z2050⟩,⟨Z2794,(R Z6756 u104 104),Z2794,Z2794⟩⟩,⟨⟨Z249,Z4365,Z249,Z249⟩,⟨Z1327,Z5230,Z1327,Z1327⟩,⟨(R u45 Z2304 45),(R Z5772 u106 106),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3043,Z7089,Z3043,Z3043⟩⟩,⟨⟨(R Z506 u76 76),Z4708,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1568 29),Z5347,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2490 49),(R Z5986 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3397,(R (R (R Z7504 u24 24) u88 88) u104 104),Z3397,Z3397⟩⟩,⟨⟨(R u96 (R u80 Z806 80) 96),(R (R (R Z4835 u60 60) u72 72) u124 124),(R u96 (R u80 Z806 80) 96),(R u96 (R u80 Z806 80) 96)⟩,⟨Z1852,Z5476,Z1852,Z1852⟩,⟨Z2628,Z6432,Z2628,Z2628⟩,⟨Z3692,(R (R Z7706 u92 92) u104 104),Z3692,Z3692⟩⟩⟩,⟨⟨⟨Z88,(R Z4043 u72 72),Z88,Z88⟩,⟨Z1112,Z5156,Z1112,Z1112⟩,⟨Z2152,(R Z5634 u106 106),Z2152,Z2152⟩,⟨(R u103 Z2833 103),(R (R Z6819 u24 24) u88 88),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z295 u72 72),Z4463,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1370,(R (R Z5274 u60 60) u124 124),Z1370,Z1370⟩,⟨(R u109 Z2325 109),(R (R Z5804 u60 60) u124 124),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3179 u64 64),Z7205,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z558,(R Z4753 u72 72),Z558,Z558⟩,⟨Z1737,Z5386,Z1737,Z1737⟩,⟨(R u113 Z2518 113),Z6062,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3489,Z7550,Z3489,Z3489⟩⟩,⟨⟨Z906,(R Z4866 u72 72),Z906,Z906⟩,⟨(R u109 Z1905 109),(R (R Z5500 u60 60) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2676 u124 124),(R (R Z6470 u24 24) u88 88),(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3759,(R Z7770 u104 104),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4180 u60 60) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1147 u88 88) u94 94),(R (R Z5180 u60 60) u124 124),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2225,Z5663,Z2225,Z2225⟩,⟨Z2893,Z6850,Z2893,Z2893⟩⟩,⟨⟨Z343,(R (R Z4578 u60 60) u124 124),Z343,Z343⟩,⟨(R Z1412 u95 95),(R (R Z5300 u60 60) u124 124),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u109 Z2359 109),(R (R (R Z5844 u60 60) u106 106) u124 124),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u128 Z3243 128),(R Z7257 u104 104),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R u12 Z585 12),(R Z4780 u72 72),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u103 Z1797 103),(R (R Z5412 u60 60) u124 124),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2550 113),Z6228,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3572,(R (R (R Z7637 u24 24) u88 88) u92 92),Z3572,Z3572⟩⟩,⟨⟨Z941,(R (R (R Z4901 u60 60) u72 72) u124 124),Z941,Z941⟩,⟨Z1967,Z5523,Z1967,Z1967⟩,⟨Z2748,(R Z6524 u92 92),Z2748,Z2748⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3875,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z997,Z5088,Z997,Z997⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z5574 u60 60) u124 124),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2777,(R Z6604 u104 104),Z2777,Z2777⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z4294,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1278,(R Z5215 u106 106),Z1278,Z1278⟩,⟨(R u12 Z2260 12),(R (R Z5702 u60 60) u124 124),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R (R Z6974 u24 24) u88 88) u104 104),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4668 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1498 93),Z5328,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2424 109),Z5865,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3351,(R Z7346 u92 92),Z3351,Z3351⟩⟩,⟨⟨(R u80 Z712 80),(R Z4814 u72 72),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1831,Z5442,Z1831,Z1831⟩,⟨(R u49 Z2591 49),Z6368,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3656,(R (R Z7668 u24 24) u88 88),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4011 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1041 u88 88) u92 92),Z5114,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R Z2055 u39 39),Z5597,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R Z2810 u39 39),Z6766,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z263,(R Z4396 u106 106),Z263,Z263⟩,⟨Z1342,Z5235,Z1342,Z1342⟩,⟨(R u109 Z2313 109),Z5781,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3047 u124 124),(R (R Z7111 u24 24) u88 88),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4716,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5358,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2506 113),Z5996,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3451,(R (R Z7508 u24 24) u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R Z4840 u72 72),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨Z1859,(R Z5488 u106 106),Z1859,Z1859⟩,⟨Z2651,(R (R (R Z6449 u24 24) u88 88) u92 92),Z2651,Z2651⟩,⟨Z3710,(R Z7718 u92 92),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4124,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1118 u24 24),Z5161,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z2159,Z5638,Z2159,Z2159⟩,⟨Z2843,(R (R Z6823 u24 24) u88 88),Z2843,Z2843⟩⟩,⟨⟨(R Z299 u72 72),Z4477,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1380,Z5280,Z1380,Z1380⟩,⟨(R u45 Z2330 45),Z5809,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3183,Z7213,Z3183,Z3183⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4761 u72 72) u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1759 u106 106),(R Z5398 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2522,(R (R Z6122 u24 24) u88 88),Z2522,Z2522⟩,⟨Z3498,(R (R Z7568 u24 24) u88 88),Z3498,Z3498⟩⟩,⟨⟨Z922,(R (R (R Z4873 u60 60) u72 72) u124 124),Z922,Z922⟩,⟨(R u109 Z1917 109),Z5504,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2680 u124 124),(R (R Z6478 u24 24) u88 88),(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3763,(R Z7801 u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4200,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1169 u24 24),Z5185,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2234,Z5675,Z2234,Z2234⟩,⟨(R u113 Z2928 113),Z6865,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z347 u72 72),(R Z4595 u106 106),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u12 Z1427 12),(R (R Z5304 u60 60) u124 124),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R Z2381 u106 106),(R Z5848 u106 106),(R Z2381 u106 106),(R Z2381 u106 106)⟩,⟨(R u128 (R u96 Z3300 96) 128),Z7310,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4784 u72 72),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u103 Z1808 103),(R (R Z5416 u60 60) u124 124),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2554 113),(R (R Z6248 u24 24) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3591,(R (R (R Z7641 u24 24) u88 88) u92 92),Z3591,Z3591⟩⟩,⟨⟨Z968,Z5063,Z968,Z968⟩,⟨(R Z1971 u104 104),(R (R Z5529 u60 60) u124 124),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2754,(R Z6538 u104 104),Z2754,Z2754⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3830,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z980,Z5073,Z980,Z980⟩,⟨(R Z1976 u104 104),Z5554,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2763,Z6548,Z2763,Z2763⟩⟩,⟨⟨(R u12 Z158 12),Z4236,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1186,(R (R Z5191 u60 60) u124 124),Z1186,Z1186⟩,⟨Z2239,(R (R (R Z5690 u60 60) u106 106) u124 124),Z2239,Z2239⟩,⟨Z2946,Z6927,Z2946,Z2946⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4616,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 Z1472 29),Z5309,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2394 45),Z5853,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3319,(R (R Z7320 u24 24) u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4796 u60 60) u72 72) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1820,Z5427,Z1820,Z1820⟩,⟨Z2574,Z6268,Z2574,Z2574⟩,⟨Z3632,(R (R Z7648 u24 24) u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3880,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1005,(R (R Z5099 u60 60) u124 124),Z1005,Z1005⟩,⟨Z2043,Z5579,Z2043,Z2043⟩,⟨Z2782,Z6704,Z2782,Z2782⟩⟩,⟨⟨(R u65 Z226 65),Z4334,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1293 93),Z5220,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R Z5754 u106 106),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨Z3016,(R Z6987 u92 92),Z3016,Z3016⟩⟩,⟨⟨(R u12 Z460 12),Z4687,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u29 Z1508 29),Z5338,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5870 u60 60) u124 124),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3382,(R (R Z7489 u24 24) u88 88),Z3382,Z3382⟩⟩,⟨⟨(R Z746 u16 16),(R Z4824 u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1836,(R (R Z5451 u60 60) u124 124),Z1836,Z1836⟩,⟨(R u113 Z2612 113),Z6396,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3672,(R (R Z7674 u24 24) u88 88),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4028 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1077 93),Z5129,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2107,Z5615,Z2107,Z2107⟩,⟨(R u103 Z2821 103),Z6772,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z282,Z4436,Z282,Z282⟩,⟨(R (R Z1356 u92 92) u94 94),Z5246,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u109 Z2318 109),Z5788,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7116 u24 24) u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z531,(R (R Z4724 u60 60) u124 124),Z531,Z531⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5376,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2511 113),Z6008,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3458,Z7522,Z3458,Z3458⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4848 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1867 u104 104),(R Z5493 u106 106),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2661,(R (R Z6456 u24 24) u88 88),Z2661,Z2661⟩,⟨Z3733,Z7735,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4152,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1128,(R Z5173 u106 106),Z1128,Z1128⟩,⟨Z2210,Z5645,Z2210,Z2210⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z6835 u92 92),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R Z322 u39 39),Z4511,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1401,(R Z5293 u106 106),Z1401,Z1401⟩,⟨(R u45 Z2335 45),(R (R Z5814 u60 60) u124 124),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3211,(R (R Z7231 u24 24) u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u12 Z569 12),(R Z4768 u72 72),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1765,Z5403,Z1765,Z1765⟩,⟨(R u49 Z2527 49),(R (R Z6188 u24 24) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3528,(R (R Z7576 u24 24) u88 88),Z3528,Z3528⟩⟩,⟨⟨Z927,(R (R Z4887 u72 72) u106 106),Z927,Z927⟩,⟨Z1940,Z5509,Z1940,Z1940⟩,⟨(R u113 Z2714 113),(R (R Z6488 u24 24) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z985,(R Z5081 u106 106),Z985,Z985⟩,⟨(R u103 Z2020 103),(R Z5567 u106 106),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2770,(R Z6572 u104 104),Z2770,Z2770⟩⟩,⟨⟨Z164,(R (R Z4244 u60 60) u124 124),Z164,Z164⟩,⟨(R (R Z1195 u88 88) u95 95),Z5203,(R (R Z1195 u88 88) u95 95),(R (R Z1195 u88 88) u95 95)⟩,⟨Z2243,Z5694,Z2243,Z2243⟩,⟨(R Z2968 u60 60),Z6949,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4656 u106 106),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1477 29),Z5314,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z5857 u60 60) u124 124),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3326,(R (R Z7334 u24 24) u88 88),Z3326,Z3326⟩⟩,⟨⟨(R Z692 u16 16),(R Z4801 u72 72),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1824,Z5434,Z1824,Z1824⟩,⟨(R u49 Z2578 49),Z6352,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3641,(R (R Z7656 u24 24) u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3884,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1025,Z5103,Z1025,Z1025⟩,⟨Z2047,Z5583,Z2047,Z2047⟩,⟨Z2786,(R Z6737 u92 92),Z2786,Z2786⟩⟩,⟨⟨(R u65 Z239 65),Z4356,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1321,Z5226,Z1321,Z1321⟩,⟨(R u45 Z2301 45),Z5760,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3038,Z7082,Z3038,Z3038⟩⟩,⟨⟨Z478,Z4696,Z478,Z478⟩,⟨(R u29 Z1565 29),Z5343,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u80 Z2474 80),Z5980,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3392,(R (R (R Z7501 u24 24) u88 88) u92 92),Z3392,Z3392⟩⟩,⟨⟨(R u80 Z757 80),(R Z4829 u72 72),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1846,(R (R Z5470 u60 60) u124 124),Z1846,Z1846⟩,⟨(R u113 Z2616 113),Z6412,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3689,(R Z7690 u92 92),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4036 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1095,Z5148,Z1095,Z1095⟩,⟨(R Z2133 u106 106),Z5623,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u103 Z2830 103),(R Z6807 u92 92),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z292,Z4451,Z292,Z292⟩,⟨Z1362,Z5257,Z1362,Z1362⟩,⟨(R u109 Z2322 109),(R Z5800 u106 106),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7181,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z555,Z4731,Z555,Z555⟩,⟨Z1734,Z5381,Z1734,Z1734⟩,⟨(R u113 Z2515 113),(R (R Z6054 u24 24) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3464,Z7532,Z3464,Z3464⟩⟩,⟨⟨Z883,(R Z4863 u72 72),Z883,Z883⟩,⟨Z1871,Z5497,Z1871,Z1871⟩,⟨Z2670,(R (R (R Z6464 u24 24) u88 88) u104 104),Z2670,Z2670⟩,⟨Z3741,Z7748,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4172,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z5177 u106 106),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2222,Z5649,Z2222,Z2222⟩,⟨(R u128 Z2871 128),Z6842,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z340,Z4568,Z340,Z340⟩,⟨(R (R Z1408 u92 92) u95 95),(R Z5297 u106 106),(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,⟨(R u45 Z2339 45),(R Z5841 u106 106),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3235 u64 64),(R Z7244 u92 92),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u12 Z579 12),(R Z4772 u72 72),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1789,(R (R Z5409 u60 60) u124 124),Z1789,Z1789⟩,⟨(R u49 Z2531 49),Z6200,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3542,(R (R (R Z7634 u24 24) u88 88) u92 92),Z3542,Z3542⟩⟩,⟨⟨Z933,(R (R (R Z4898 u60 60) u72 72) u124 124),Z933,Z933⟩,⟨Z1948,(R (R Z5518 u60 60) u124 124),Z1948,Z1948⟩,⟨Z2734,(R Z6508 u92 92),Z2734,Z2734⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3868,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z991,(R (R Z5085 u60 60) u124 124),Z991,Z991⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z5571 u106 106),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2774,Z6592,Z2774,Z2774⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z4274,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R Z1200 u95 95),Z5208,(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨Z2253,(R (R Z5699 u60 60) u124 124),Z2253,Z2253⟩,⟨(R (R Z2993 u106 106) u124 124),Z6957,(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4663 u60 60) u106 106) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1495 93),Z5322,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2421 109),(R (R Z5861 u60 60) u124 124),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3335,(R (R Z7339 u24 24) u88 88),Z3335,Z3335⟩⟩,⟨⟨Z696,(R (R (R Z4810 u60 60) u72 72) u124 124),Z696,Z696⟩,⟨Z1828,Z5439,Z1828,Z1828⟩,⟨(R u49 Z2588 49),Z6362,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3647,(R (R (R Z7663 u24 24) u88 88) u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3986 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1038 u88 88),Z5111,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z2051 u39 39),Z5588,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2796,Z6757,Z2796,Z2796⟩⟩,⟨⟨Z258,Z4368,Z258,Z258⟩,⟨Z1328,Z5231,Z1328,Z1328⟩,⟨(R u45 Z2305 45),(R Z5773 u106 106),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3044,(R (R Z7095 u24 24) u88 88),Z3044,Z3044⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4711 u60 60) u124 124),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u29 Z1569 29),(R (R Z5349 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2491 49),(R Z5988 u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3399,(R (R Z7505 u24 24) u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u80 Z807 80),(R Z4836 u72 72),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1853,(R (R Z5478 u60 60) u124 124),Z1853,Z1853⟩,⟨Z2647,Z6436,Z2647,Z2647⟩,⟨Z3697,(R (R Z7707 u92 92) u104 104),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4044 u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1114,(R Z5158 u106 106),Z1114,Z1114⟩,⟨Z2156,(R (R (R Z5635 u60 60) u106 106) u124 124),Z2156,Z2156⟩,⟨Z2835,(R (R Z6820 u24 24) u88 88),Z2835,Z2835⟩⟩,⟨⟨(R Z296 u72 72),Z4467,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1374,Z5275,Z1374,Z1374⟩,⟨(R u109 Z2326 109),Z5805,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3180 u64 64),Z7206,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z559 u76 76),(R Z4754 u72 72),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1750,(R (R Z5387 u60 60) u124 124),Z1750,Z1750⟩,⟨(R u113 Z2519 113),Z6064,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3491,Z7554,Z3491,Z3491⟩⟩,⟨⟨Z907,(R Z4867 u72 72),Z907,Z907⟩,⟨(R u109 Z1906 109),Z5501,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2677,(R (R Z6472 u24 24) u88 88),Z2677,Z2677⟩,⟨Z3760,(R Z7771 u104 104),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4184,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1148,Z5182,Z1148,Z1148⟩,⟨Z2229,(R Z5665 u106 106),Z2229,Z2229⟩,⟨(R u49 Z2895 49),(R Z6856 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4580 u60 60) u124 124),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1415,Z5301,Z1415,Z1415⟩,⟨(R u109 Z2363 109),(R Z5845 u106 106),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3263 u95 95),Z7274,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R (R Z4781 u60 60) u72 72) u124 124),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u103 Z1798 103),Z5413,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2551 113),Z6240,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3575,(R (R (R Z7638 u24 24) u88 88) u92 92),Z3575,Z3575⟩⟩,⟨⟨Z959,(R (R (R Z4902 u60 60) u72 72) u124 124),Z959,Z959⟩,⟨Z1968,(R Z5525 u106 106),Z1968,Z1968⟩,⟨Z2749,(R Z6528 u92 92),Z2749,Z2749⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3876,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z998,Z5092,Z998,Z998⟩,⟨(R (R u103 Z2028 103) u104 104),Z5575,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2778,(R Z6606 u104 104),Z2778,Z2778⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z4296,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u93 Z1281 93),Z5216,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2263 u60 60),Z5704,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R Z2997 u106 106),(R (R Z6975 u24 24) u88 88),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4671 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R (R u93 Z1499 93) u94 94) u95 95),Z5330,(R (R (R u93 Z1499 93) u94 94) u95 95),(R (R (R u93 Z1499 93) u94 94) u95 95)⟩,⟨Z2435,(R (R Z5866 u60 60) u124 124),Z2435,Z2435⟩,⟨Z3352,(R Z7348 u92 92),Z3352,Z3352⟩⟩,⟨⟨Z715,(R (R Z4819 u72 72) u106 106),Z715,Z715⟩,⟨Z1832,Z5444,Z1832,Z1832⟩,⟨(R u113 Z2602 113),Z6376,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3661,(R (R Z7669 u24 24) u88 88),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4012 u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1042,Z5122,Z1042,Z1042⟩,⟨Z2056,(R Z5610 u106 106),Z2056,Z2056⟩,⟨(R u103 Z2816 103),(R (R Z6767 u24 24) u88 88),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z267,Z4404,Z267,Z267⟩,⟨Z1343,Z5237,Z1343,Z1343⟩,⟨(R u109 Z2314 109),(R (R Z5783 u60 60) u124 124),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3048 u124 124),(R (R Z7112 u24 24) u88 88),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z512,Z4719,Z512,Z512⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5360 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2507 113),(R Z5998 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3452,(R (R Z7509 u24 24) u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4842 u72 72) u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1860,(R Z5489 u106 106),Z1860,Z1860⟩,⟨(R Z2652 u60 60),(R (R (R Z6450 u24 24) u88 88) u92 92),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3716,(R Z7719 u92 92),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4126,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1119 u24 24),(R (R Z5162 u60 60) u124 124),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2189,Z5639,Z2189,Z2189⟩,⟨Z2846,(R (R Z6825 u24 24) u88 88),Z2846,Z2846⟩⟩,⟨⟨Z300,(R Z4487 u106 106),Z300,Z300⟩,⟨Z1381,Z5281,Z1381,Z1381⟩,⟨(R u45 Z2331 45),Z5810,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u128 Z3195 128),(R (R Z7215 u24 24) u88 88),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4764 u72 72),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R Z1760 u106 106),(R Z5399 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2523 49),(R (R Z6124 u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3501,(R (R (R Z7570 u24 24) u88 88) u104 104),Z3501,Z3501⟩⟩,⟨⟨Z923,(R Z4874 u72 72),Z923,Z923⟩,⟨Z1924,Z5505,Z1924,Z1924⟩,⟨(R u49 Z2682 49),(R (R Z6480 u24 24) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3764,(R Z7803 u104 104),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z139,Z4208,Z139,Z139⟩,⟨(R Z1170 u24 24),Z5186,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2235,Z5676,Z2235,Z2235⟩,⟨(R u113 Z2933 113),(R (R Z6889 u24 24) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z354,(R Z4596 u106 106),Z354,Z354⟩,⟨(R (R Z1435 u32 32) u60 60),Z5305,(R (R Z1435 u32 32) u60 60),(R (R Z1435 u32 32) u60 60)⟩,⟨Z2382,(R Z5849 u106 106),Z2382,Z2382⟩,⟨(R u128 (R u96 Z3305 96) 128),Z7311,(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4789 u72 72),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u103 Z1809 103),Z5417,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2555 113),(R Z6250 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3595,(R (R Z7643 u24 24) u88 88),Z3595,Z3595⟩⟩,⟨⟨Z969,Z5064,Z969,Z969⟩,⟨(R Z1972 u104 104),Z5530,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2755,(R Z6540 u104 104),Z2755,Z2755⟩,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3847,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z981,Z5075,Z981,Z981⟩,⟨(R u103 Z2015 103),(R (R Z5556 u60 60) u124 124),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2764,Z6560,Z2764,Z2764⟩⟩,⟨⟨(R u12 Z159 12),Z4240,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1187,Z5192,Z1187,Z1187⟩,⟨Z2240,(R Z5691 u106 106),Z2240,Z2240⟩,⟨Z2952,Z6946,Z2952,Z2952⟩⟩,⟨⟨(R Z375 u16 16),Z4620,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u29 Z1473 29),(R (R Z5310 u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2395 45),(R (R Z5854 u60 60) u124 124),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3320,Z7323,Z3320,Z3320⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4797 u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1821,(R (R Z5428 u60 60) u124 124),Z1821,Z1821⟩,⟨Z2575,Z6284,Z2575,Z2575⟩,⟨Z3633,(R (R (R Z7652 u24 24) u88 88) u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3881,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1009,Z5100,Z1009,Z1009⟩,⟨Z2044,Z5580,Z2044,Z2044⟩,⟨Z2783,(R (R Z6719 u24 24) u88 88),Z2783,Z2783⟩⟩,⟨⟨(R u65 Z227 65),Z4336,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1299 93),Z5221,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2297 45),Z5757,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3018,(R Z6993 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u12 Z471 12),Z4688,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1509 29),Z5339,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5871,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3384,(R Z7490 u92 92),Z3384,Z3384⟩⟩,⟨⟨(R Z747 u16 16),(R Z4825 u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1837,Z5452,Z1837,Z1837⟩,⟨(R u113 Z2613 113),(R (R Z6402 u24 24) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3675,(R (R Z7678 u24 24) u88 88),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4031 u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1082 93),(R Z5131 u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2121 109),Z5616,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2823 103),Z6774,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z283,(R Z4442 u106 106),Z283,Z283⟩,⟨(R Z1358 u94 94),(R Z5251 u106 106),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u109 Z2319 109),(R Z5796 u106 106),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7176 u24 24) u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z550,(R (R Z4727 u60 60) u124 124),Z550,Z550⟩,⟨Z1712,Z5378,Z1712,Z1712⟩,⟨(R u113 Z2512 113),Z6020,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3460,Z7524,Z3460,Z3460⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4859 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1868,Z5494,Z1868,Z1868⟩,⟨Z2664,(R (R Z6458 u24 24) u88 88),Z2664,Z2664⟩,⟨Z3735,(R Z7741 u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4156,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1131,(R Z5174 u106 106),Z1131,Z1131⟩,⟨Z2211,Z5646,Z2211,Z2211⟩,⟨(R (R Z2866 u24 24) u64 64),Z6839,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R Z323 u39 39),Z4556,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1402,(R Z5294 u106 106),Z1402,Z1402⟩,⟨(R u45 Z2336 45),(R (R Z5815 u60 60) u124 124),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3232 u64 64),(R (R Z7235 u24 24) u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u12 Z573 12),(R Z4769 u72 72),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R Z1786 u39 39),(R (R Z5405 u60 60) u124 124),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2528 49),(R Z6190 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3531,(R Z7597 u104 104),Z3531,Z3531⟩⟩,⟨⟨Z930,(R (R Z4888 u72 72) u106 106),Z930,Z930⟩,⟨Z1943,(R Z5514 u106 106),Z1943,Z1943⟩,⟨(R u113 Z2719 113),(R Z6496 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3855,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z986,Z5082,Z986,Z986⟩,⟨(R u103 Z2021 103),(R Z5568 u106 106),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2771,Z6574,Z2771,Z2771⟩⟩,⟨⟨Z177,Z4248,Z177,Z177⟩,⟨(R (R Z1196 u88 88) u95 95),Z5204,(R (R Z1196 u88 88) u95 95),(R (R Z1196 u88 88) u95 95)⟩,⟨Z2244,(R (R Z5695 u60 60) u124 124),Z2244,Z2244⟩,⟨(R Z2970 u60 60),Z6950,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z406,(R Z4659 u106 106),Z406,Z406⟩,⟨(R u29 Z1483 29),Z5317,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2411 109),Z5858,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3327,(R (R Z7336 u24 24) u88 88),Z3327,Z3327⟩⟩,⟨⟨(R Z693 u16 16),(R Z4804 u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1825,(R Z5436 u106 106),Z1825,Z1825⟩,⟨(R u49 Z2579 49),(R (R Z6354 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3642,(R (R (R Z7660 u24 24) u88 88) u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3885,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1031,(R Z5108 u106 106),Z1031,Z1031⟩,⟨Z2048,(R (R Z5584 u60 60) u124 124),Z2048,Z2048⟩,⟨Z2787,Z6748,Z2787,Z2787⟩⟩,⟨⟨Z244,(R (R Z4360 u60 60) u124 124),Z244,Z244⟩,⟨Z1322,(R Z5228 u106 106),Z1322,Z1322⟩,⟨(R u45 Z2302 45),(R Z5770 u106 106),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3041,(R (R Z7083 u24 24) u88 88),Z3041,Z3041⟩⟩,⟨⟨Z491,(R (R Z4699 u60 60) u124 124),Z491,Z491⟩,⟨(R u29 Z1566 29),(R Z5345 u106 106),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R (R Z5982 u24 24) u88 88),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨Z3393,(R (R Z7502 u24 24) u88 88),Z3393,Z3393⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4831 u72 72) u106 106),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1847,Z5471,Z1847,Z1847⟩,⟨(R u113 Z2617 113),Z6416,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3690,(R Z7698 u92 92),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4039 u60 60) u72 72) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1101,(R (R Z5154 u60 60) u124 124),Z1101,Z1101⟩,⟨Z2150,(R Z5632 u106 106),Z2150,Z2150⟩,⟨Z2831,Z6809,Z2831,Z2831⟩⟩,⟨⟨Z293,Z4452,Z293,Z293⟩,⟨Z1368,Z5268,Z1368,Z1368⟩,⟨(R u109 Z2323 109),Z5802,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7183,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z556,Z4732,Z556,Z556⟩,⟨Z1735,(R Z5383 u106 106),Z1735,Z1735⟩,⟨(R u113 Z2516 113),(R (R Z6056 u24 24) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3465,Z7533,Z3465,Z3465⟩⟩,⟨⟨Z894,(R Z4864 u72 72),Z894,Z894⟩,⟨(R Z1894 u39 39),Z5498,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2673,(R (R Z6466 u24 24) u88 88),Z2673,Z2673⟩,⟨Z3756,Z7752,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4176,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1145 u88 88) u94 94),Z5178,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2223,(R (R Z5650 u60 60) u124 124),Z2223,Z2223⟩,⟨(R u128 Z2877 128),(R Z6848 u104 104),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u103 Z341 103),Z4575,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R (R Z1409 u92 92) u95 95),Z5298,(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,⟨(R u109 Z2357 109),(R Z5842 u106 106),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3237,Z7250,Z3237,Z3237⟩⟩,⟨⟨(R u12 Z580 12),(R Z4775 u72 72),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R Z1791 u39 39),Z5410,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2532 49),Z6208,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3559,(R (R (R (R Z7635 u24 24) u88 88) u92 92) u104 104),Z3559,Z3559⟩⟩,⟨⟨Z934,(R Z4899 u72 72),Z934,Z934⟩,⟨Z1956,Z5519,Z1956,Z1956⟩,⟨Z2736,(R Z6512 u92 92),Z2736,Z2736⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3873,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z992,Z5086,Z992,Z992⟩,⟨(R (R u103 Z2025 103) u104 104),Z5572,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2775,Z6596,Z2775,Z2775⟩⟩,⟨⟨(R Z190 u72 72),Z4280,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1254,Z5209,Z1254,Z1254⟩,⟨(R u12 Z2255 12),Z5700,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z2994 u124 124),(R (R Z6959 u24 24) u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4664 u60 60) u106 106) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1496 93),(R (R Z5324 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z5863 u60 60) u124 124),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3337,(R (R Z7341 u24 24) u88 88),Z3337,Z3337⟩⟩,⟨⟨(R u80 Z708 80),(R Z4811 u72 72),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1829,(R (R Z5440 u60 60) u124 124),Z1829,Z1829⟩,⟨(R u49 Z2589 49),Z6364,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3649,(R (R (R Z7664 u24 24) u88 88) u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3992 u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1039 u92 92),(R (R Z5112 u60 60) u124 124),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R Z2052 u39 39),(R (R Z5595 u60 60) u124 124),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2802,Z6759,Z2802,Z2802⟩⟩,⟨⟨Z261,Z4388,Z261,Z261⟩,⟨Z1330,(R (R Z5232 u60 60) u124 124),Z1330,Z1330⟩,⟨(R u45 Z2306 45),(R (R Z5776 u60 60) u124 124),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3045,(R (R (R Z7107 u24 24) u88 88) u92 92),Z3045,Z3045⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4712 u60 60) u124 124),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5353,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2492 49),Z5990,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3432,(R (R Z7506 u24 24) u88 88),Z3432,Z3432⟩⟩,⟨⟨(R u96 (R u80 Z813 80) 96),(R Z4837 u72 72),(R u96 (R u80 Z813 80) 96),(R u96 (R u80 Z813 80) 96)⟩,⟨Z1854,Z5479,Z1854,Z1854⟩,⟨(R Z2649 u60 60),Z6440,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3707,(R (R Z7708 u92 92) u104 104),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4047 u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1116 u24 24),Z5159,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2157,(R Z5636 u106 106),Z2157,Z2157⟩,⟨Z2840,(R (R (R Z6821 u24 24) u88 88) u104 104),Z2840,Z2840⟩⟩,⟨⟨(R Z297 u72 72),Z4474,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1375,(R Z5278 u106 106),Z1375,Z1375⟩,⟨(R u109 Z2328 109),Z5806,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3181 u64 64),Z7209,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4755 u72 72),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1751,Z5388,Z1751,Z1751⟩,⟨(R u113 Z2520 113),(R Z6070 u104 104),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3495,Z7562,Z3495,Z3495⟩⟩,⟨⟨Z920,(R (R Z4869 u72 72) u106 106),Z920,Z920⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5502,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2678 u124 124),(R (R Z6474 u24 24) u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3761,Z7776,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4188,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1160,Z5183,Z1160,Z1160⟩,⟨Z2230,(R (R Z5669 u60 60) u124 124),Z2230,Z2230⟩,⟨(R u113 Z2921 113),(R Z6857 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u103 Z345 103),Z4584,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u12 Z1416 12),Z5302,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2364 109),(R Z5846 u106 106),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u128 (R u96 Z3294 96) 128),Z7307,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4782 u72 72),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1799,Z5414,Z1799,Z1799⟩,⟨(R u113 Z2552 113),Z6244,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3585,(R (R (R Z7639 u24 24) u88 88) u92 92),Z3585,Z3585⟩⟩,⟨⟨Z960,(R Z4903 u72 72),Z960,Z960⟩,⟨Z1969,Z5527,Z1969,Z1969⟩,⟨Z2750,Z6534,Z2750,Z2750⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3877,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z999,(R Z5095 u106 106),Z999,Z999⟩,⟨(R u103 Z2029 103),Z5576,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2779,(R Z6608 u104 104),Z2779,Z2779⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4302 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1286 93),Z5217,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2273,(R (R Z5705 u60 60) u124 124),Z2273,Z2273⟩,⟨(R (R Z2998 u106 106) u124 124),(R (R Z6977 u24 24) u88 88),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4672 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1505 29),(R Z5333 u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2456 u64 64),(R (R Z5867 u60 60) u124 124),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3357,(R Z7350 u92 92),Z3357,Z3357⟩⟩,⟨⟨(R Z722 u94 94),(R Z4820 u72 72),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1833,Z5445,Z1833,Z1833⟩,⟨(R u113 Z2603 113),Z6378,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3666,(R (R Z7670 u24 24) u88 88),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4013 u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u29 Z1044 29),(R (R Z5124 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2083,Z5611,Z2083,Z2083⟩,⟨Z2817,(R Z6768 u92 92),Z2817,Z2817⟩⟩,⟨⟨Z269,(R (R Z4412 u60 60) u124 124),Z269,Z269⟩,⟨Z1353,Z5238,Z1353,Z1353⟩,⟨(R u109 Z2315 109),Z5785,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3049 u124 124),(R (R Z7113 u24 24) u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u12 Z518 12),Z4720,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5361,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2508 113),(R Z6000 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3454,(R (R Z7510 u24 24) u88 88),Z3454,Z3454⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4845 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1864,(R Z5490 u106 106),Z1864,Z1864⟩,⟨(R Z2653 u60 60),(R (R (R Z6451 u24 24) u88 88) u92 92),(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3722,(R Z7723 u92 92),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4132,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1120,Z5163,Z1120,Z1120⟩,⟨Z2197,(R (R Z5640 u60 60) u124 124),Z2197,Z2197⟩,⟨Z2852,(R (R Z6831 u92 92) u104 104),Z2852,Z2852⟩⟩,⟨⟨Z302,Z4492,Z302,Z302⟩,⟨Z1383,(R (R Z5282 u60 60) u124 124),Z1383,Z1383⟩,⟨(R u45 Z2332 45),(R (R Z5811 u60 60) u124 124),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u128 Z3196 128),(R Z7219 u104 104),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z564,(R (R (R Z4765 u60 60) u72 72) u124 124),Z564,Z564⟩,⟨Z1761,(R (R (R Z5400 u60 60) u106 106) u124 124),Z1761,Z1761⟩,⟨(R u49 Z2524 49),Z6172,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3505,(R (R Z7571 u24 24) u88 88),Z3505,Z3505⟩⟩,⟨⟨Z924,(R Z4875 u72 72),Z924,Z924⟩,⟨Z1931,(R (R Z5506 u60 60) u124 124),Z1931,Z1931⟩,⟨(R u49 Z2693 49),(R (R Z6482 u24 24) u88 88),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3767⟩⟩,⟨⟨⟨Z141,Z4220,Z141,Z141⟩,⟨(R Z1171 u24 24),(R (R Z5187 u60 60) u124 124),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2236,(R (R Z5677 u60 60) u124 124),Z2236,Z2236⟩,⟨(R u113 Z2934 113),Z6903,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z357,Z4608,Z357,Z357⟩,⟨(R u29 Z1468 29),Z5306,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2383 45),(R (R (R Z5850 u60 60) u106 106) u124 124),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u128 (R u96 Z3306 96) 128),Z7314,(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4790 u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1815,(R Z5424 u106 106),Z1815,Z1815⟩,⟨(R u113 Z2556 113),(R Z6252 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3596,(R (R (R Z7644 u24 24) u88 88) u104 104),Z3596,Z3596⟩⟩,⟨⟨Z970,(R Z5066 u106 106),Z970,Z970⟩,⟨(R Z1973 u104 104),Z5531,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2757,Z6542,Z2757,Z2757⟩,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3848,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z983,Z5076,Z983,Z983⟩,⟨(R u103 Z2016 103),Z5558,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2768,Z6564,Z2768,Z2768⟩⟩,⟨⟨Z160,(R (R Z4241 u60 60) u124 124),Z160,Z160⟩,⟨Z1190,Z5194,Z1190,Z1190⟩,⟨Z2241,(R Z5692 u106 106),Z2241,Z2241⟩,⟨Z2963,(R (R Z6947 u24 24) u88 88),Z2963,Z2963⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4651 u106 106),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1474 29),(R (R Z5311 u60 60) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2398 45),Z5855,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3321,Z7325,Z3321,Z3321⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4799 u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1822,Z5429,Z1822,Z1822⟩,⟨(R u49 Z2576 49),Z6286,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3635,(R (R Z7653 u24 24) u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z35,Z3882,Z35,Z35⟩,⟨Z1018,Z5101,Z1018,Z1018⟩,⟨Z2045,(R (R Z5581 u60 60) u124 124),Z2045,Z2045⟩,⟨Z2784,(R Z6723 u104 104),Z2784,Z2784⟩⟩,⟨⟨(R u65 Z232 65),(R Z4343 u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1304,Z5222,Z1304,Z1304⟩,⟨(R u45 Z2298 45),(R (R Z5758 u60 60) u124 124),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3023 u60 60),(R Z7011 u104 104),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u12 Z472 12),Z4692,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u29 Z1510 29),Z5340,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z5872 u60 60) u124 124),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3385,Z7491,Z3385,Z3385⟩⟩,⟨⟨(R Z748 u16 16),(R Z4826 u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1838,Z5453,Z1838,Z1838⟩,⟨(R u113 Z2614 113),(R (R Z6404 u24 24) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3677,(R (R Z7680 u24 24) u88 88),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4032 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1083 93),(R (R Z5135 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2122 109),Z5621,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2827 103),(R (R Z6794 u24 24) u88 88),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z290,(R Z4443 u106 106),Z290,Z290⟩,⟨(R (R Z1359 u92 92) u94 94),Z5253,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u109 Z2320 109),(R Z5798 u106 106),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7177 u92 92),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z551,(R (R Z4728 u60 60) u124 124),Z551,Z551⟩,⟨Z1723,(R (R Z5379 u60 60) u124 124),Z1723,Z1723⟩,⟨(R u113 Z2513 113),Z6024,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3462,Z7525,Z3462,Z3462⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4861 u72 72) u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1869 u104 104),Z5495,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2666,(R (R Z6460 u24 24) u88 88),Z2666,Z2666⟩,⟨Z3738,(R Z7742 u104 104),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4162 u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1140,(R (R (R Z5175 u60 60) u106 106) u124 124),Z1140,Z1140⟩,⟨Z2212,(R (R Z5647 u60 60) u124 124),Z2212,Z2212⟩,⟨Z2867,(R Z6840 u104 104),Z2867,Z2867⟩⟩,⟨⟨(R Z324 u39 39),(R Z4563 u106 106),(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1406,(R (R (R Z5295 u60 60) u106 106) u124 124),Z1406,Z1406⟩,⟨(R u45 Z2337 45),(R Z5839 u106 106),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3233 u64 64),(R (R Z7240 u92 92) u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u12 Z574 12),(R Z4770 u72 72),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R Z1787 u39 39),Z5406,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2529 49),(R Z6192 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3536,(R Z7605 u104 104),Z3536,Z3536⟩⟩,⟨⟨Z931,(R (R (R Z4891 u60 60) u72 72) u124 124),Z931,Z931⟩,⟨Z1945,Z5515,Z1945,Z1945⟩,⟨(R u113 Z2720 113),(R Z6500 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z988,Z5083,Z988,Z988⟩,⟨(R u103 Z2022 103),(R (R (R Z5569 u60 60) u106 106) u124 124),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2772,Z6576,Z2772,Z2772⟩⟩,⟨⟨Z183,Z4252,Z183,Z183⟩,⟨(R (R Z1198 u88 88) u95 95),(R (R Z5205 u60 60) u124 124),(R (R Z1198 u88 88) u95 95),(R (R Z1198 u88 88) u95 95)⟩,⟨(R u12 Z2246 12),Z5697,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2979,Z6952,Z2979,Z2979⟩⟩,⟨⟨(R u1 Z408 1),(R Z4660 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1493 93),Z5318,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5859,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3328,(R (R Z7337 u24 24) u88 88),Z3328,Z3328⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4806 u72 72) u106 106),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1826,Z5437,Z1826,Z1826⟩,⟨(R u49 Z2586 49),(R (R Z6356 u24 24) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3644,(R (R (R Z7661 u24 24) u88 88) u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3980 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1036 u88 88) u92 92),Z5109,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2049,(R (R Z5585 u60 60) u124 124),Z2049,Z2049⟩,⟨Z2791,(R (R Z6752 u24 24) u88 88),Z2791,Z2791⟩⟩,⟨⟨Z247,Z4364,Z247,Z247⟩,⟨Z1323,Z5229,Z1323,Z1323⟩,⟨(R u45 Z2303 45),(R (R (R Z5771 u60 60) u106 106) u124 124),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3042,Z7085,Z3042,Z3042⟩⟩,⟨⟨Z502,(R (R Z4700 u60 60) u124 124),Z502,Z502⟩,⟨(R u29 Z1567 29),Z5346,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u128 (R u80 Z2480 80) 128),(R (R Z5984 u24 24) u88 88),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨Z3395,(R (R Z7503 u24 24) u88 88),Z3395,Z3395⟩⟩,⟨⟨(R Z776 u95 95),(R Z4834 u72 72),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1848,Z5475,Z1848,Z1848⟩,⟨Z2626,Z6424,Z2626,Z2626⟩,⟨Z3691,(R (R Z7705 u92 92) u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z87,(R (R (R Z4040 u60 60) u72 72) u124 124),Z87,Z87⟩,⟨Z1102,Z5155,Z1102,Z1102⟩,⟨Z2151,(R Z5633 u106 106),Z2151,Z2151⟩,⟨(R u103 Z2832 103),(R (R (R Z6818 u24 24) u88 88) u92 92),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4458 u60 60) u124 124),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1369,(R Z5270 u106 106),Z1369,Z1369⟩,⟨(R u109 Z2324 109),Z5803,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3158,(R (R Z7203 u24 24) u88 88),Z3158,Z3158⟩⟩,⟨⟨Z557,(R Z4752 u72 72),Z557,Z557⟩,⟨Z1736,Z5385,Z1736,Z1736⟩,⟨(R u113 Z2517 113),(R Z6060 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3488,Z7546,Z3488,Z3488⟩⟩,⟨⟨Z905,(R (R (R Z4865 u60 60) u72 72) u124 124),Z905,Z905⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5499,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2675 u124 124),(R (R Z6468 u24 24) u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3758,(R Z7769 u104 104),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4179 u60 60) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1146 u94 94),Z5179,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2224,(R (R Z5651 u60 60) u124 124),Z2224,Z2224⟩,⟨(R (R Z2889 u88 88) u104 104),Z6849,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u103 Z342 103),Z4576,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R (R Z1411 u92 92) u95 95),Z5299,(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,⟨(R u109 Z2358 109),(R Z5843 u106 106),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u128 Z3242 128),Z7254,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z4777 u72 72) u106 106),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u103 Z1796 103),Z5411,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2549 113),Z6224,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3566,(R (R (R Z7636 u24 24) u88 88) u92 92),Z3566,Z3566⟩⟩,⟨⟨Z936,(R Z4900 u72 72),Z936,Z936⟩,⟨Z1957,Z5520,Z1957,Z1957⟩,⟨Z2743,(R Z6516 u92 92),Z2743,Z2743⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3874,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z993,Z5087,Z993,Z993⟩,⟨(R (R u103 Z2026 103) u104 104),Z5573,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2776,(R Z6602 u104 104),Z2776,Z2776⟩⟩,⟨⟨(R Z191 u76 76),(R Z4287 u106 106),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u29 Z1255 29),Z5213,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u12 Z2257 12),Z5701,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R (R Z2995 u106 106) u124 124),(R (R (R Z6971 u24 24) u88 88) u92 92),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4667 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1497 93),Z5326,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5864,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3341,(R (R Z7345 u92 92) u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u80 Z710 80),(R Z4812 u72 72),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1830,Z5441,Z1830,Z1830⟩,⟨(R u49 Z2590 49),Z6366,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3651,(R (R Z7667 u24 24) u88 88),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3996 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1040 u88 88) u92 92),Z5113,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R Z2053 u39 39),Z5596,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2805,Z6760,Z2805,Z2805⟩⟩,⟨⟨Z262,(R Z4395 u106 106),Z262,Z262⟩,⟨Z1341,Z5233,Z1341,Z1341⟩,⟨(R u45 Z2312 45),(R (R Z5780 u60 60) u124 124),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3046 u124 124),(R (R (R Z7110 u24 24) u88 88) u104 104),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4715,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5354,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2505 49),Z5992,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3434,(R (R Z7507 u24 24) u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u96 (R u80 Z819 80) 96),(R Z4839 u72 72),(R u96 (R u80 Z819 80) 96),(R u96 (R u80 Z819 80) 96)⟩,⟨Z1858,Z5480,Z1858,Z1858⟩,⟨(R Z2650 u60 60),Z6444,(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3708,(R Z7714 u92 92),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4048 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1117 u24 24),Z5160,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2158,(R Z5637 u106 106),Z2158,Z2158⟩,⟨Z2841,(R (R Z6822 u24 24) u88 88),Z2841,Z2841⟩⟩,⟨⟨Z298,Z4476,Z298,Z298⟩,⟨Z1376,Z5279,Z1376,Z1376⟩,⟨Z2329,(R (R Z5808 u60 60) u124 124),Z2329,Z2329⟩,⟨(R Z3182 u64 64),Z7212,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4756 u72 72),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1754,Z5389,Z1754,Z1754⟩,⟨(R u113 Z2521 113),(R Z6072 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3496,(R (R (R Z7567 u24 24) u88 88) u92 92),Z3496,Z3496⟩⟩,⟨⟨Z921,(R Z4872 u72 72),Z921,Z921⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5503 u60 60) u124 124),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2679 u124 124),(R (R Z6476 u24 24) u88 88),(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3762,(R Z7797 u104 104),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4196,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1167,(R (R Z5184 u60 60) u124 124),Z1167,Z1167⟩,⟨Z2232,Z5670,Z2232,Z2232⟩,⟨(R u113 Z2927 113),Z6863,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u103 Z346 103),Z4588,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u12 Z1421 12),Z5303,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 Z2365 109),(R (R (R Z5847 u60 60) u106 106) u124 124),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u128 (R u96 Z3299 96) 128),(R (R Z7308 u24 24) u88 88),(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4783 u72 72),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1800,(R (R Z5415 u60 60) u124 124),Z1800,Z1800⟩,⟨(R u113 Z2553 113),(R (R Z6246 u24 24) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3589,(R (R (R Z7640 u24 24) u88 88) u92 92),Z3589,Z3589⟩⟩,⟨⟨Z967,Z5057,Z967,Z967⟩,⟨Z1970,Z5528,Z1970,Z1970⟩,⟨Z2752,Z6536,Z2752,Z2752⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3878,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1003,Z5096,Z1003,Z1003⟩,⟨Z2041,Z5577,Z2041,Z2041⟩,⟨Z2780,Z6648,Z2780,Z2780⟩⟩,⟨⟨(R u1 Z201 1),Z4316,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u93 Z1287 93),Z5218,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R Z5706 u60 60) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨Z2999,(R (R Z6979 u24 24) u88 88),Z2999,Z2999⟩⟩,⟨⟨Z455,Z4680,Z455,Z455⟩,⟨(R u29 Z1506 29),Z5335,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2457 u16 16),Z5868,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3359,(R Z7370 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z724,(R Z4822 u72 72),Z724,Z724⟩,⟨Z1834,(R Z5447 u106 106),Z1834,Z1834⟩,⟨(R u113 Z2604 113),Z6380,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3668,(R (R Z7671 u24 24) u88 88),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4016 u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1070 93),Z5125,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 Z2084 45),Z5612,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u103 Z2819 103),Z6770,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z270,Z4416,Z270,Z270⟩,⟨(R (R Z1354 u92 92) u94 94),Z5243,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u109 Z2316 109),(R (R Z5786 u60 60) u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3050 u124 124),(R (R Z7114 u24 24) u88 88),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4722 u60 60) u124 124),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5373,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2509 113),Z6004,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3455,(R Z7512 u92 92),Z3455,Z3455⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4846 u60 60) u72 72) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1865 u104 104),(R (R (R Z5491 u60 60) u106 106) u124 124),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R Z2654 u60 60),(R (R (R Z6452 u24 24) u88 88) u92 92),(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3726,(R Z7733 u104 104),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4136,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1121 u24 24),Z5164,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2198,Z5642,Z2198,Z2198⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z6832 u92 92),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z306,(R (R Z4504 u60 60) u124 124),Z306,Z306⟩,⟨Z1386,Z5284,Z1386,Z1386⟩,⟨(R u45 Z2333 45),Z5812,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u128 Z3198 128),(R (R (R Z7227 u24 24) u88 88) u92 92),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4766 u72 72),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R Z1762 u106 106),(R Z5401 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2525 49),Z6180,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3506,(R (R Z7572 u24 24) u88 88),Z3506,Z3506⟩⟩,⟨⟨Z925,(R (R Z4885 u72 72) u106 106),Z925,Z925⟩,⟨Z1936,(R (R Z5507 u60 60) u124 124),Z1936,Z1936⟩,⟨(R u113 Z2708 113),(R (R Z6484 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3769⟩⟩,⟨⟨⟨(R u12 Z146 12),(R Z4228 u106 106),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R Z1172 u24 24),Z5188,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2237,Z5678,Z2237,Z2237⟩,⟨(R u113 Z2939 113),Z6912,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z360,(R (R Z4611 u60 60) u124 124),Z360,Z360⟩,⟨(R u29 Z1470 29),(R (R Z5307 u60 60) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2385 45),(R (R (R Z5851 u60 60) u106 106) u124 124),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u128 (R u96 Z3310 96) 128),Z7316,(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4793 u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1818,Z5425,Z1818,Z1818⟩,⟨(R u113 Z2557 113),Z6256,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3613,(R (R Z7645 u24 24) u88 88),Z3613,Z3613⟩⟩,⟨⟨Z971,Z5068,Z971,Z971⟩,⟨(R Z1974 u104 104),(R (R Z5548 u60 60) u124 124),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2759,Z6544,Z2759,Z2759⟩,Z3827⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35899 ok35899)
