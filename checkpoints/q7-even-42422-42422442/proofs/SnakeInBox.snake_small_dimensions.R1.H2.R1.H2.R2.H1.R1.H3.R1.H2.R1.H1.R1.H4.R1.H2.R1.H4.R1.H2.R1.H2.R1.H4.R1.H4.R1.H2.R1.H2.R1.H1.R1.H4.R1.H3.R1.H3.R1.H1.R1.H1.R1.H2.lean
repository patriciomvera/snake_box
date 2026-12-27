import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s37016 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1148555360443547838) (lf 1071934784022118414) (lf 57349)) (node (lf 1286299) (lf 810742501865848876) (lf 1286299) (lf 1286299)) (node (lf 2056363) (lf 17046683720) (lf 2056363) (lf 2056363)) (node (lf 8389369941) (lf 747687708499165220) (lf 8389369941) (lf 8389369941))) (node (node (lf 92919001325703) (lf 3227943) (lf 9076734915458884042774) (lf 92919001325703)) (node (lf 8486285992611741450374) (lf 139647641436176) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15302557828) (lf 9371810775139363586092) (lf 15302557828) (lf 15302557828)) (node (lf 7852630117) (lf 101163660148763) (lf 7852630117) (lf 7852630117))) (node (node (lf 1140973581) (lf 3244369) (lf 1108015258624950320) (lf 1140973581)) (node (lf 131403384938639) (lf 7084333434206809341976) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436448841) (lf 9298167937122211463254) (lf 5436448841) (lf 5436448841)) (node (lf 130307900154029) (lf 7305541231908302716936) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7822122132367603810436) (lf 3383707) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105015777091751) (lf 9371909845535072895004) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804116066455) (lf 1130537656284774412) (lf 135804116066455) (lf 135804116066455)) (node (lf 13798732086116386390102) (lf 639588116121894924) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 1409359877) (lf 3293443) (lf 8707908115977032499214) (lf 1409359877)) (node (lf 4362313745) (lf 1144019866924638272) (lf 4362313745) (lf 4362313745)) (node (lf 12953559213) (lf 783720904437121068) (lf 12953559213) (lf 12953559213)) (node (lf 6510338135) (lf 891803996086911014) (lf 6510338135) (lf 6510338135))) (node (node (lf 13624270987) (lf 3211569) (lf 7674674287159932289060) (lf 13624270987)) (node (lf 1044936279962468488) (lf 7822230214356251344912) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57730333745223) (lf 9371810776238875213870) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274567) (lf 1107994370387132486) (lf 7047274567) (lf 7047274567))) (node (node (lf 5435957257) (lf 3359067) (lf 936857582734803014) (lf 5435957257)) (node (lf 7717969971) (lf 963853888912949272) (lf 7717969971) (lf 7717969971)) (node (lf 1728595) (lf 85221278351368) (lf 1728595) (lf 1728595)) (node (lf 17114718439) (lf 7305577260705321746440) (lf 17114718439) (lf 17114718439))) (node (node (lf 118207768879239) (lf 89619861930000) (lf 118207768879239) (lf 118207768879239)) (node (lf 31339772813337) (lf 95669054717996) (lf 31339772813337) (lf 31339772813337)) (node (lf 48933972287513) (lf 936833944174329870) (lf 48933972287513) (lf 48933972287513)) (node (lf 140204310192311) (lf 747674507178983436) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1006706695) (lf 3260685) (lf 8560181044298291658772) (lf 1006706695)) (node (lf 10773132750418740527108) (lf 5756068777307456864272) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8523341871) (lf 864791195288076342) (lf 8523341871) (lf 8523341871)) (node (lf 8657838161) (lf 138001057775664) (lf 8657838161) (lf 8657838161))) (node (node (lf 95117487743115) (lf 3277113) (lf 9076734923155465437220) (lf 95117487743115)) (node (lf 33538393350157) (lf 85772107743256) (lf 33538393350157) (lf 33538393350157)) (node (lf 1679437) (lf 963870381587365942) (lf 1679437) (lf 1679437)) (node (lf 16577781927) (lf 114357799878683) (lf 16577781927) (lf 16577781927))) (node (node (lf 10134659219) (lf 3211625) (lf 9076843033735778336848) (lf 10134659219)) (node (lf 64324987297813) (lf 10469572636) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564368595) (lf 1130534357481406472) (lf 14564368595) (lf 14564368595)) (node (lf 1990771) (lf 8707610875103090622472) (lf 1990771) (lf 1990771))) (node (node (lf 5972893719) (lf 963853888912908312) (lf 5972893719) (lf 5972893719)) (node (lf 106115288703145) (lf 116559910174766) (lf 106115288703145) (lf 106115288703145)) (node (lf 778333) (lf 137998641790996) (lf 778333) (lf 778333)) (node (lf 135255501242552) (lf 8707754992490189996044) (lf 135255501242552) (lf 135255501242552)))) (node (node (node (lf 13355835527) (lf 3440925) (lf 7305649325995941199894) (lf 13355835527)) (node (lf 10847144912193109418018) (lf 7822122127965194256400) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8657575985) (lf 1008923975550238806) (lf 8657575985) (lf 8657575985)) (node (lf 106994141370981130044981282) (lf 138005219033136) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7527046286980976582794) (lf 3260743) (lf 9076843010646034153510) (lf 7527046286980976582794)) (node (lf 8707709974640019669132) (lf 112160387203096) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323533) (lf 8265105220901695832128) (lf 130306155323533) (lf 130306155323533)) (node (lf 109412288176133265261412394) (lf 1130534364192292972) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 83418980840614172431630340) (lf 3211639) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857885867424759956) (lf 8264916049926136627228) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106488855) (lf 85221546786828) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443662517) (lf 8560226073697495678984) (lf 16443662517) (lf 16443662517))) (node (node (lf 119307280507029) (lf 12885450816) (lf 119307280507029) (lf 119307280507029)) (node (lf 417819) (lf 116560447045686) (lf 417819) (lf 417819)) (node (lf 1827027) (lf 85222217875478) (lf 1827027) (lf 1827027)) (node (lf 114852565098911132447113276) (lf 738668407435853838) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 77978150488493595035746308) (lf 70927023841345) (lf 7969885230639977381902) (lf 77978150488493595035746308)) (node (lf 1946329101) (lf 864786796906020910) (lf 1946329101) (lf 1946329101)) (node (lf 4362575925) (lf 138552156323916) (lf 4362575925) (lf 4362575925)) (node (lf 8389369885) (lf 1130512369127571492) (lf 8389369885) (lf 8389369885))) (node (node (lf 92919001391241) (lf 3375405) (lf 8707908120375079010326) (lf 92919001391241)) (node (lf 92919941079177) (lf 864783497096069136) (lf 92919941079177) (lf 92919941079177)) (node (lf 6912811079) (lf 1008900880974020652) (lf 6912811079) (lf 6912811079)) (node (lf 16443580645) (lf 972886377069330459) (lf 16443580645) (lf 16443580645))) (node (node (lf 26939175854089) (lf 3473749) (lf 891813889879621688) (lf 26939175854089)) (node (lf 1071952929991475342) (lf 8264952076524132401176) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5436416017) (lf 10402881584) (lf 5436416017) (lf 5436416017)) (node (lf 16980484301) (lf 8707493781512778776584) (lf 16980484301) (lf 16980484301))) (node (node (lf 7822230220957885309060) (lf 3506559) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 135802102669463) (lf 11544100908) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076770979996205891734) (lf 1130484879860072462) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577880279) (lf 8559928838321111941132) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 2483200005) (lf 3547567) (lf 6789077440436839301140) (lf 2483200005)) (node (lf 6509764625) (lf 139646433034307) (lf 6509764625) (lf 6509764625)) (node (lf 12685058205) (lf 918828893258481708) (lf 12685058205) (lf 12685058205)) (node (lf 8523604055) (lf 1130522264866586662) (lf 8523604055) (lf 8523604055))) (node (node (lf 42333143932939) (lf 3391797) (lf 7969885242734605287460) (lf 42333143932939)) (node (lf 11745468587) (lf 864770298124697616) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852041) (lf 7896071253637961613364) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449927719) (lf 972891879123910736) (lf 7449927719) (lf 7449927719))) (node (node (lf 79724190736521) (lf 3490139) (lf 8707908146763358076998) (lf 79724190736521)) (node (lf 12282388627) (lf 8265105198911463276568) (lf 12282388627) (lf 12282388627)) (node (lf 14295916691) (lf 891797947497889800) (lf 14295916691) (lf 14295916691)) (node (lf 140203773452463) (lf 8707529810309797806088) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 963853893275631750) (lf 963849490866135056) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1405154423445291032) (lf 11543314476) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 12691792317210304249880) (lf 1044920335231418382) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 16577896633) (lf 8707610877302113878028) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 1543626759) (lf 3244303) (lf 8707800032884510294036) (lf 1543626759)) (node (lf 99517413531813) (lf 7084234350616960499728) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819292335) (lf 105564391145536) (lf 12819292335) (lf 12819292335)) (node (lf 1013431976714764496) (lf 138002668585008) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 86321394720901) (lf 3440955) (lf 8707908128071660404772) (lf 86321394720901)) (node (lf 90673421238059478307651620) (lf 7526974227183351070744) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12249124497688531386380) (lf 9371954895824997842998) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1621353597059760200) (lf 1130533263338471512) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 14161207443) (lf 3342697) (lf 8707908156658962727000) (lf 14161207443)) (node (lf 93091568025196665124454420) (lf 123155772080156) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14832836821) (lf 1107970729612066824) (lf 14832836821) (lf 14832836821)) (node (lf 16443662515) (lf 972852292208689160) (lf 16443662515) (lf 16443662515))) (node (node (lf 1677893641) (lf 810733699330375708) (lf 1677893641) (lf 1677893641)) (node (lf 12416622761) (lf 100067638165556) (lf 12416622761) (lf 12416622761)) (node (lf 778323) (lf 936833944576983060) (lf 778323) (lf 778323)) (node (lf 1007731) (lf 9076734909961325903884) (lf 1007731) (lf 1007731)))) (node (node (node (lf 1122313) (lf 3178785) (lf 828744798566744086) (lf 1122313)) (node (lf 100617059377319) (lf 11275468816) (lf 100617059377319) (lf 100617059377319)) (node (lf 106115624304824) (lf 783720897994670124) (lf 106115624304824) (lf 106115624304824)) (node (lf 1876131) (lf 891813891691561016) (lf 1876131) (lf 1876131))) (node (node (lf 3154255887) (lf 3457353) (lf 936849882931986480) (lf 3154255887)) (node (lf 34637904994343) (lf 138548666662936) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707854109071898132620) (lf 9372081002112122585152) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943819) (lf 1108015261108060268) (lf 16040943819) (lf 16040943819))) (node (node (lf 99516071190675) (lf 3342711) (lf 99516071190675) (lf 99516071190675)) (node (lf 1499191) (lf 8264952078723155656732) (lf 1499191) (lf 1499191)) (node (lf 103366625961301253300994070) (lf 891797947766325260) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16980549845) (lf 8560262102494514708488) (lf 16980549845) (lf 16980549845))) (node (node (lf 101715094446217) (lf 14227767363) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548467) (lf 12885491776) (lf 1548467) (lf 1548467)) (node (lf 1728715) (lf 1130512368188047382) (lf 1728715) (lf 1728715)) (node (lf 1139548161054572732) (lf 7969732108252646506510) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 1335429) (lf 1729453183866765376) (lf 7969930266636251168782) (lf 1335429)) (node (lf 846763051944411276) (lf 1008905279020490804) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4094074925) (lf 138552693194836) (lf 4094074925) (lf 4094074925)) (node (lf 15101304989) (lf 1044925283906158628) (lf 15101304989) (lf 15101304989))) (node (node (lf 756688309476966532) (lf 3506477) (lf 7674593222366639472676) (lf 756688309476966532)) (node (lf 128104447402121) (lf 6641602564839673528336) (lf 128104447402121) (lf 128104447402121)) (node (lf 15436792007) (lf 8265105209906579554348) (lf 15436792007) (lf 15436792007)) (node (lf 1941733) (lf 1130531063107223622) (lf 1941733) (lf 1941733))) (node (node (lf 44533509398543) (lf 3408215) (lf 972878683172438072) (lf 44533509398543)) (node (lf 26941189365777) (lf 7896026202248525037592) (lf 26941189365777) (lf 26941189365777)) (node (lf 53331750395921) (lf 698136016694919176) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104127590573) (lf 6051171642093026263048) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 47832446984211) (lf 702640711203520528) (lf 47832446984211) (lf 47832446984211)) (node (lf 7010591510958326464662) (lf 12886278208) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348821) (lf 747682759824424974) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114783927) (lf 7305577262904345001996) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1122437) (lf 3260681) (lf 8781325800401094754324) (lf 1122437)) (node (lf 1297089473536000016) (lf 1135019264605519939) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 16980091037) (lf 864786797241565230) (lf 16980091037) (lf 16980091037)) (node (lf 17114587351) (lf 1130533259983028262) (lf 17114587351) (lf 17114587351))) (node (node (lf 42334217707533) (lf 3522869) (lf 9002902910864219226148) (lf 42334217707533)) (node (lf 15772016811) (lf 9298023783451228373008) (lf 15772016811) (lf 15772016811)) (node (lf 12101460473106039095304) (lf 1008905279020531764) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16040927463) (lf 1062963871671484496) (lf 16040927463) (lf 16040927463))) (node (node (lf 79724123619464) (lf 3408225) (lf 9003074066341757288518) (lf 79724123619464)) (node (lf 31339638579237) (lf 9371954879332323426328) (lf 31339638579237) (lf 31339638579237)) (node (lf 1744981) (lf 972852292208517128) (lf 1744981) (lf 1744981)) (node (lf 16040927441) (lf 7674521149379438624776) (lf 16040927441) (lf 16040927441))) (node (node (lf 963870385950048390) (lf 702645109250031640) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 101717107974297) (lf 123156845821996) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101272279) (lf 1130534357884059662) (lf 15101272279) (lf 15101272279)) (node (lf 16443580633) (lf 972854491231944716) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 4764917767) (lf 3195157) (lf 972858891963138068) (lf 4764917767)) (node (lf 99517413499013) (lf 9297843639466133225488) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581121) (lf 1008911880922333248) (lf 1581121) (lf 1581121)) (node (lf 123709958062288) (lf 138004279394352) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 112710479126669) (lf 3244349) (lf 91268055433254) (lf 112710479126669)) (node (lf 130303739125901) (lf 9371648634557661675544) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027432139) (lf 7822338327135587500096) (lf 14027432139) (lf 14027432139)) (node (lf 197919140266056) (lf 1130533264412213352) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 29139004465171) (lf 3285391) (lf 9076861052532334362712) (lf 29139004465171)) (node (lf 103916265447589) (lf 783718704608559132) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704738771093) (lf 1130481581190922252) (lf 134704738771093) (lf 134704738771093)) (node (lf 2007157) (lf 7674737322161552801800) (lf 2007157) (lf 2007157))) (node (node (lf 48929945329673) (lf 954848888547205148) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953526425) (lf 116560312827956) (lf 12953526425) (lf 12953526425)) (node (lf 679963) (lf 1130531059751780372) (lf 679963) (lf 679963)) (node (lf 2056427) (lf 9003056020057410568204) (lf 2056427) (lf 2056427)))) (node (node (node (lf 9739988966106397196292) (lf 3326241) (lf 7305739397988488773654) (lf 9739988966106397196292)) (node (lf 127005875314855) (lf 100065222246416) (lf 127005875314855) (lf 127005875314855)) (node (lf 581699) (lf 9297969755648862617644) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 1130522266074546232) (lf 1990891) (lf 1990891))) (node (node (lf 783705509597364358) (lf 3457357) (lf 1098987168514752560) (lf 783705509597364358)) (node (lf 25841409253391) (lf 864783497632940056) (lf 25841409253391) (lf 25841409253391)) (node (lf 7449747471) (lf 1135024762163740744) (lf 7449747471) (lf 7449747471)) (node (lf 68726792233005) (lf 1130538762373087342) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 86321931657349) (lf 3375485) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424767508503) (lf 8265006121918684200988) (lf 65424767508503) (lf 65424767508503)) (node (lf 122610110881991) (lf 1130522263121756172) (lf 122610110881991) (lf 122610110881991)) (node (lf 16443416757) (lf 9076842994153359736840) (lf 16443416757) (lf 16443416757))) (node (node (lf 828746454143238280) (lf 16912449571) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564851) (lf 123158187999296) (lf 1564851) (lf 1564851)) (node (lf 1663131) (lf 1044920335768289302) (lf 1663131) (lf 1663131)) (node (lf 70927023792239) (lf 9076536752677232869390) (lf 70927023792239) (lf 70927023792239))))) (node (node (node (node (lf 1204363) (lf 3219847) (lf 8707836058382994440206) (lf 1204363)) (node (lf 8117414155484147122316) (lf 918839882200670272) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8389107757) (lf 139652339056726) (lf 8389107757) (lf 8389107757)) (node (lf 16980353229) (lf 90170356400164) (lf 16980353229) (lf 16980353229))) (node (node (lf 80396297311661228071944203) (lf 3457327) (lf 936838887815643172) (lf 80396297311661228071944203)) (node (lf 128105521160329) (lf 7084333429808762830864) (lf 128105521160329) (lf 128105521160329)) (node (lf 126458200121478) (lf 7084369475098456277038) (lf 126458200121478) (lf 126458200121478)) (node (lf 1876133) (lf 1130534361642156102) (lf 1876133) (lf 1876133))) (node (node (lf 3288473613) (lf 3539287) (lf 8560226107782356140102) (lf 3288473613)) (node (lf 1369129474381430800) (lf 7896071238244798824472) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 123709085556881) (lf 1130485978969063432) (lf 123709085556881) (lf 123709085556881)) (node (lf 69826438291503) (lf 7969633025762309292040) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10256777044238889312262) (lf 783715955024183312) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 9076653869361651826838) (lf 14362673238) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348761) (lf 1130504671069667342) (lf 53332287348761) (lf 53332287348761)) (node (lf 140204310421719) (lf 7305649320498383061004) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 11074183301) (lf 3490059) (lf 7674674278363839266836) (lf 11074183301)) (node (lf 1368227) (lf 1135023662652096579) (lf 1368227) (lf 1368227)) (node (lf 4362592303) (lf 864790095776448564) (lf 4362592303) (lf 4362592303)) (node (lf 8657838173) (lf 1130538757541249062) (lf 8657838173) (lf 8657838173))) (node (node (lf 81000833945388945089052676) (lf 3506487) (lf 8560226089090658467876) (lf 81000833945388945089052676)) (node (lf 59926403964965) (lf 963849490866438160) (lf 59926403964965) (lf 59926403964965)) (node (lf 614411) (lf 9371954894725486215220) (lf 614411) (lf 614411)) (node (lf 16577847527) (lf 1098992668690514000) (lf 16577847527) (lf 16577847527))) (node (node (lf 114358941237384) (lf 3539297) (lf 8560262142076933308496) (lf 114358941237384)) (node (lf 31339638464533) (lf 95667980976156) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544200349672429731860) (lf 1130531058946473992) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 130857723298000) (lf 9076473698983914684424) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 31337759301653) (lf 819738699561877528) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953526455) (lf 100067235512366) (lf 12953526455) (lf 12953526455)) (node (lf 123709622493337) (lf 738675560972320788) (lf 123709622493337) (lf 123709622493337)) (node (lf 135256306680024) (lf 7305739392490930634764) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 11208302727) (lf 3293463) (lf 1107966880784498708) (lf 11208302727)) (node (lf 8412526037914533249156) (lf 6346382602065745772560) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 70922862567473) (lf 117659019165768) (lf 70922862567473) (lf 70922862567473)) (node (lf 827459) (lf 138004682096688) (lf 827459) (lf 827459))) (node (node (lf 112711552966797) (lf 3473729) (lf 8707836071577133973542) (lf 112711552966797)) (node (lf 846771849111306380) (lf 98966247473176) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130305886871693) (lf 9371864829330008408128) (lf 130305886871693) (lf 130305886871693)) (node (lf 15638257833) (lf 1108013062084804712) (lf 15638257833) (lf 15638257833))) (node (node (lf 46732801155093) (lf 3195253) (lf 1108013060272865384) (lf 46732801155093)) (node (lf 103915996881045) (lf 954855490448949276) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002018649834406036) (lf 1130485979237498892) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13724936101522781798452) (lf 9002902895471056437256) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5973155865) (lf 11543273516) (lf 5973155865) (lf 5973155865)) (node (lf 499739) (lf 139650057355316) (lf 499739) (lf 499739)) (node (lf 1810643) (lf 1130537656821645332) (lf 1810643) (lf 1810643)) (node (lf 70926889492541) (lf 5534689832924518449166) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 9740205143287027277830) (lf 3260709) (lf 8707754997987748134934) (lf 9740205143287027277830)) (node (lf 127005338427527) (lf 116557896908816) (lf 127005338427527) (lf 127005338427527)) (node (lf 14295867525) (lf 864785691287486508) (lf 14295867525) (lf 14295867525)) (node (lf 1876069) (lf 1130533261190987832) (lf 1876069) (lf 1876069))) (node (node (lf 95667176464518) (lf 3408207) (lf 1044953867785797680) (lf 95667176464518)) (node (lf 91277957943850287122169894) (lf 963862689435271192) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12322848423588385046542) (lf 9298122895628379537484) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16980484331) (lf 5534653800828964536328) (lf 16980484331) (lf 16980484331))) (node (node (lf 99516339626117) (lf 3473789) (lf 99516339626117) (lf 99516339626117)) (node (lf 93694038668630720082395158) (lf 7822338307344378200092) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804116164807) (lf 1071941932861472780) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298262528114529304756) (lf 9076861008551869251592) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 972878684850667656) (lf 11275624520) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1466539) (lf 14227767368) (lf 1466539) (lf 1466539)) (node (lf 6510321741) (lf 1071939182068457494) (lf 6510321741) (lf 6510321741)) (node (lf 115457138711704186097745982) (lf 828740400520232974) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))))) (node (node (node (node (node (lf 155653) (lf 1148555359906676926) (lf 78073915899918) (lf 155653)) (node (lf 1269907) (lf 810742495423397932) (lf 1269907) (lf 1269907)) (node (lf 2056347) (lf 116561923440716) (lf 2056347) (lf 2056347)) (node (lf 6241820701) (lf 90170355744804) (lf 6241820701) (lf 6241820701))) (node (node (lf 84122371432581) (lf 3260711) (lf 8707836062781040951318) (lf 84122371432581)) (node (lf 8486322021408760414342) (lf 774711504548495376) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 125358554316932) (lf 918828887084433452) (lf 125358554316932) (lf 125358554316932)) (node (lf 7315693605) (lf 101165472677944) (lf 7315693605) (lf 7315693605))) (node (node (lf 26939175854093) (lf 3375445) (lf 130850474541104) (lf 26939175854093)) (node (lf 131404458745999) (lf 7084360455804573614104) (lf 131404458745999) (lf 131404458745999)) (node (lf 6510223437) (lf 9372081014206750490710) (lf 6510223437) (lf 6510223437)) (node (lf 16980484325) (lf 7674476113383164837896) (lf 16980484325) (lf 16980484325))) (node (node (lf 7822230220957885309074) (lf 3408255) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 105015777091735) (lf 9298167905236374257692) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798002144061571270) (lf 1107970729880502284) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13798732086116386390070) (lf 7305550241306580729868) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 2483101701) (lf 3449251) (lf 9076842997451894620174) (lf 2483101701)) (node (lf 6509797393) (lf 116553870278723) (lf 6509797393) (lf 6509797393)) (node (lf 12953559197) (lf 810742502201393196) (lf 12953559197) (lf 12953559197)) (node (lf 794719) (lf 1130512369261789222) (lf 794719) (lf 794719))) (node (node (lf 7453250302387237781643) (lf 3244337) (lf 7969822192339821985828) (lf 7453250302387237781643)) (node (lf 1044936279962452104) (lf 9297969740255699828752) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 48933166964745) (lf 7896026217641687826484) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274535) (lf 1130538759688732742) (lf 7047274535) (lf 7047274535))) (node (node (lf 44533509398537) (lf 3391835) (lf 8560262136579375169606) (lf 44533509398537)) (node (lf 12282405043) (lf 1008889885857742872) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 137997836484616) (lf 5839167571) (lf 5839167571)) (node (lf 16040911023) (lf 7674512142180183867400) (lf 16040911023) (lf 16040911023))) (node (node (lf 118209782161559) (lf 79169669586960) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737953558553) (lf 98967589650476) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332287234073) (lf 1130517865209397262) (lf 53332287234073) (lf 53332287234073)) (node (lf 9372058511608756486326) (lf 7305658327697637818380) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1543577607) (lf 3293453) (lf 8707754996888236507156) (lf 1543577607)) (node (lf 10773348927599370608674) (lf 83572547584016) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12953575607) (lf 100066833006646) (lf 12953575607) (lf 12953575607)) (node (lf 106390194929471084095537232) (lf 108862053597232) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 112709673787531) (lf 3309881) (lf 936838891037130788) (lf 112709673787531)) (node (lf 59926672416781) (lf 6420169582758764707864) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928820162573) (lf 8265096208204882935862) (lf 59928820162573) (lf 59928820162573)) (node (lf 15503777959) (lf 1044953871208480856) (lf 15503777959) (lf 15503777959))) (node (node (lf 12013707411) (lf 3228009) (lf 1044949471350030416) (lf 12013707411)) (node (lf 93089501971846011145191444) (lf 112160655638556) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119311307530389) (lf 1098953083653939208) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986913395) (lf 9002758780282980319240) (lf 7986913395) (lf 7986913395))) (node (node (lf 31337759301641) (lf 1134990677303123992) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115288703129) (lf 117659421818926) (lf 106115288703129) (lf 106115288703129)) (node (lf 761939) (lf 1130504671472320532) (lf 761939) (lf 761939)) (node (lf 134155989614776) (lf 9002902897670079692812) (lf 134155989614776) (lf 134155989614776)))) (node (node (node (lf 11208417415) (lf 3473693) (lf 7674584207470803320854) (lf 11208417415)) (node (lf 10847144907794593103878) (lf 8264843985735028801552) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 96718788228421268288241712) (lf 1144037461929738336) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1892581) (lf 8590327835) (lf 1892581) (lf 1892581))) (node (node (lf 7527046286980775231620) (lf 3293511) (lf 9076861025044543668262) (lf 7527046286980775231620)) (node (lf 1062952877763625100) (lf 116558433779736) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15906611405) (lf 9298122889031309770816) (lf 15906611405) (lf 15906611405)) (node (lf 16040960235) (lf 1099008061853302892) (lf 16040960235) (lf 16040960235))) (node (node (lf 83418980840616371454885892) (lf 3252619) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9002839869819446395028) (lf 7084333436405832597532) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426915254295) (lf 137998104920076) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104664576213) (lf 8707800026287440527368) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 101715094462601) (lf 1335368) (lf 101715094462601) (lf 101715094462601)) (node (lf 352283) (lf 117659958689846) (lf 352283) (lf 352283)) (node (lf 1827019) (lf 137998776008726) (lf 1827019) (lf 1827019)) (node (lf 139104664527037) (lf 6789140487533087719438) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 1106053) (lf 70927023611969) (lf 8560181040999756775438) (lf 1106053)) (node (lf 33537050976269) (lf 918829986595848227) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362575917) (lf 139651667968076) (lf 4362575917) (lf 4362575917)) (node (lf 15101305045) (lf 936838892849070116) (lf 15101305045) (lf 15101305045))) (node (node (lf 6198790635083801870468) (lf 3391789) (lf 9076843001849941131286) (lf 6198790635083801870468)) (node (lf 128104447402149) (lf 92368640999440) (lf 128104447402149) (lf 128104447402149)) (node (lf 4899528711) (lf 8265060173910305767468) (lf 4899528711) (lf 4899528711)) (node (lf 1908965) (lf 972886381565771846) (lf 1908965) (lf 1908965))) (node (node (lf 44531361898505) (lf 3490133) (lf 9076734934150581715000) (lf 44531361898505)) (node (lf 1071961176664260750) (lf 9297969744653746339864) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6510223377) (lf 129752774959212) (lf 6510223377) (lf 6510223377)) (node (lf 16980484269) (lf 9002641686692668473352) (lf 16980484269) (lf 16980484269))) (node (node (lf 1237015) (lf 3539327) (lf 1237015) (lf 1237015)) (node (lf 135801968418967) (lf 11678318638) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798002144061472918) (lf 698140415144149006) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577880247) (lf 8707502790911056789516) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 9463472261) (lf 3178761) (lf 7305586274501646270484) (lf 9463472261)) (node (lf 6510092313) (lf 954875276826345539) (lf 6510092313) (lf 6510092313)) (node (lf 16980091061) (lf 963864889532268588) (lf 16980091061) (lf 16980091061)) (node (lf 1040479) (lf 1044926383417786406) (lf 1040479) (lf 1040479))) (node (node (lf 42334217674763) (lf 3424565) (lf 8560181053094384680996) (lf 42334217674763)) (node (lf 11611234443) (lf 7527136352371890192400) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874249) (lf 8265006135112823734324) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798663) (lf 1130522267685158992) (lf 7986798663) (lf 7986798663))) (node (node (lf 114908697059469) (lf 3539291) (lf 9076843028238220197958) (lf 114908697059469)) (node (lf 16308953267) (lf 9298122867041077215256) (lf 16308953267) (lf 16308953267)) (node (lf 16309215443) (lf 1130512367248523272) (lf 16309215443) (lf 16309215443)) (node (lf 1144045712696983726) (lf 9076464691784659927048) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 963870386017198226) (lf 1008885487811190800) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1405158271937331224) (lf 112161729380396) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 123709622509781) (lf 1130531059349127182) (lf 123709622509781) (lf 123709622509781)) (node (lf 16577798361) (lf 828739301008605196) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 2617368583) (lf 3375377) (lf 9076734914359372414996) (lf 2617368583)) (node (lf 95119098552453) (lf 7822104113566684741648) (lf 95119098552453) (lf 95119098552453)) (node (lf 17114325175) (lf 918839888374759488) (lf 17114325175) (lf 17114325175)) (node (lf 1013431976714764496) (lf 118757658394672) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 95117487743109) (lf 3473723) (lf 9076843009546522525732) (lf 95117487743109)) (node (lf 90673421238059478307651596) (lf 7895909108658213191704) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827939109294114947084) (lf 954868679756546112) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 197919140266084) (lf 1130534362850115672) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 7748434236364146507923) (lf 3539307) (lf 9076843038133824847960) (lf 7748434236364146507923)) (node (lf 101716973740197) (lf 138548935098396) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510599237781) (lf 1130538755527983112) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577880275) (lf 1044909887320358920) (lf 16577880275) (lf 16577880275))) (node (node (lf 3825410069) (lf 864776894858919964) (lf 3825410069) (lf 3825410069)) (node (lf 12416622745) (lf 105565196386356) (lf 12416622745) (lf 12416622745)) (node (lf 778315) (lf 936830094608564244) (lf 778315) (lf 778315)) (node (lf 2072827) (lf 8560262104693537964044) (lf 2072827) (lf 2072827)))) (node (node (node (lf 40133852209159) (lf 3244321) (lf 891795194289455126) (lf 40133852209159)) (node (lf 96218610196615) (lf 94567664025616) (lf 96218610196615) (lf 96218610196615)) (node (lf 12953567420) (lf 7084360466799689891884) (lf 12953567420) (lf 12953567420)) (node (lf 1925351) (lf 1130512370469748792) (lf 1925351) (lf 1925351))) (node (node (lf 9961448974183116652550) (lf 3375437) (lf 972886377069330480) (lf 9961448974183116652550)) (node (lf 26941189316623) (lf 139648178307096) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436432455) (lf 1008918473160097864) (lf 5436432455) (lf 5436432455)) (node (lf 16040943787) (lf 1108015258960576620) (lf 16040943787) (lf 16040943787))) (node (node (lf 117108257235091) (lf 3449251) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339772796967) (lf 7896026204447548293148) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038939215151126) (lf 1130512367516958732) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980549813) (lf 8707836055084459556872) (lf 16980549813) (lf 16980549813))) (node (node (lf 119307280490633) (lf 14362001475) (lf 119307280490633) (lf 119307280490633)) (node (lf 1548459) (lf 112163071557696) (lf 1548459) (lf 1548459)) (node (lf 2056403) (lf 936833944711200790) (lf 2056403) (lf 2056403)) (node (lf 1139548160517701820) (lf 8560027918612425900046) (lf 1139548160517701820) (lf 1139548160517701820))))) (node (node (node (node (lf 1138823) (lf 3162371) (lf 8560226076996030562318) (lf 1138823)) (node (lf 990878240020267148) (lf 918834384642531382) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4094074909) (lf 139652204838996) (lf 4094074909) (lf 4094074909)) (node (lf 14832804045) (lf 1062939682415673380) (lf 14832804045) (lf 14832804045))) (node (node (lf 756688309946753158) (lf 3522861) (lf 7969741127546529169444) (lf 756688309946753158)) (node (lf 101716168319113) (lf 774698305577123856) (lf 101716168319113) (lf 101716168319113)) (node (lf 14362927238) (lf 9371954890327439704108) (lf 14362927238) (lf 14362927238)) (node (lf 15906676901) (lf 1062958374113345606) (lf 15906676901) (lf 15906676901))) (node (node (lf 1140957193) (lf 3424599) (lf 9076843020541638803512) (lf 1140957193)) (node (lf 35737416622097) (lf 8264961083723387158552) (lf 35737416622097) (lf 35737416622097)) (node (lf 53331750363153) (lf 1130481580922486792) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104127393965) (lf 639585917098639368) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10256632912558071889926) (lf 9664225296) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9076653869361651925158) (lf 1376328) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106603593) (lf 1130494775464869902) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577781975) (lf 8559955859918876213260) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 10000375941) (lf 3293449) (lf 7305649324896429572116) (lf 10000375941)) (node (lf 303139) (lf 1144026463994478659) (lf 303139) (lf 303139)) (node (lf 9298023808193998979228) (lf 95668786495534) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 139653010940118) (lf 1071947981182058534) (lf 139653010940118) (lf 139653010940118))) (node (node (lf 42334217674757) (lf 3359031) (lf 9076689887159191650340) (lf 42334217674757)) (node (lf 8633859947400709554314) (lf 9371810759746200797200) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1663051) (lf 7822338320538517733428) (lf 1663051) (lf 1663051)) (node (lf 16577798375) (lf 1071971070926241872) (lf 16577798375) (lf 16577798375))) (node (node (lf 936828446616682632) (lf 3473761) (lf 9076861042636729712710) (lf 936828446616682632)) (node (lf 31339638579221) (lf 9372080980121890029592) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327403610195) (lf 972862740790706184) (lf 64327403610195) (lf 64327403610195)) (node (lf 15906709713) (lf 7969669054559328321544) (lf 15906709713) (lf 15906709713))) (node (node (lf 1253401) (lf 10939990040) (lf 1253401) (lf 1253401)) (node (lf 12416639157) (lf 138550008840236) (lf 12416639157) (lf 12416639157)) (node (lf 123709622509721) (lf 1130538755930636302) (lf 123709622509721) (lf 123709622509721)) (node (lf 16443580601) (lf 1044912086343614476) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 4765048839) (lf 3277077) (lf 8707908119275567382548) (lf 4765048839)) (node (lf 125906229502117) (lf 9371630615761105649680) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592313) (lf 1135012670488936512) (lf 4362592313) (lf 4362592313)) (node (lf 123709823844560) (lf 129752774836272) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 112711552868493) (lf 3350935) (lf 9076689888258703278118) (lf 112711552868493)) (node (lf 103915460010125) (lf 11275534360) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082829) (lf 7896125303430559924288) (lf 114912724082829) (lf 114912724082829)) (node (lf 197919140249672) (lf 1071984265065775208) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 46732801122323) (lf 3482023) (lf 9003074085033454960744) (lf 46732801122323)) (node (lf 101716973625493) (lf 810740302372831260) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443482325) (lf 698139315498287116) (lf 16443482325) (lf 16443482325)) (node (lf 68727329415221) (lf 7969885227341442498568) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 48932092846101) (lf 1134992876326379548) (lf 48932092846101) (lf 48932092846101)) (node (lf 12416524441) (lf 117659824472116) (lf 12416524441) (lf 12416524441)) (node (lf 614427) (lf 1062934734143586324) (lf 614427) (lf 614427)) (node (lf 2072701) (lf 1044912087954685964) (lf 2072701) (lf 2072701)))) (node (node (node (lf 79791760533807327459983364) (lf 3178789) (lf 7674737329858134196246) (lf 79791760533807327459983364)) (node (lf 127004935774343) (lf 105562780467216) (lf 127004935774343) (lf 127004935774343)) (node (lf 614467) (lf 9371756731943835041836) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 1044936279022436408) (lf 1925283) (lf 1925283))) (node (node (lf 79174434898054) (lf 3490125) (lf 1107994367903711280) (lf 79174434898054)) (node (lf 61026049810447) (lf 92369177870360) (lf 61026049810447) (lf 61026049810447)) (node (lf 7449698375) (lf 1144037459110920264) (lf 7449698375) (lf 7449698375)) (node (lf 13429788191944845590604) (lf 1130538762775740532) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 99516339658901) (lf 3391869) (lf 99516339658901) (lf 99516339658901)) (node (lf 30239992635415) (lf 9298023790048298139676) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610110881943) (lf 1044920335097200652) (lf 122610110881943) (lf 122610110881943)) (node (lf 139104664461525) (lf 1044909888931430408) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 972861642219094152) (lf 16912449603) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564843) (lf 138551351017536) (lf 1564843) (lf 1564843)) (node (lf 9224371956932425629850) (lf 1130531059885998102) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 115457138711704186634747998) (lf 738668412804562958) (lf 115457138711704186634747998) (lf 115457138711704186634747998))))) (node (node (node (node (lf 729663413244969092) (lf 3227907) (lf 8781623034677966864398) (lf 729663413244969092)) (node (lf 1946361873) (lf 954868679756505152) (lf 1946361873) (lf 1946361873)) (node (lf 8389107741) (lf 138553498501216) (lf 8389107741) (lf 8389107741)) (node (lf 14832738461) (lf 91269867372582) (lf 14832738461) (lf 14832738461))) (node (node (lf 9597722763) (lf 3506479) (lf 972867685371478052) (lf 9597722763)) (node (lf 828755251310133384) (lf 783705504831881232) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 48933703852103) (lf 7896026214343152943150) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892455) (lf 1098987168514752539) (lf 1892455) (lf 1892455))) (node (node (lf 5435957261) (lf 3178841) (lf 8707800060372300988486) (lf 5435957261)) (node (lf 1369129474381414416) (lf 8265006119719660945432) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 14027432081) (lf 738675560167014408) (lf 14027432081) (lf 14027432081)) (node (lf 8523735087) (lf 8559928836122088685576) (lf 8523735087) (lf 8523735087))) (node (node (lf 100615582834835) (lf 783705504496336912) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653868811560468630) (lf 15033761888) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106505241) (lf 891790796242771982) (lf 48934106505241) (lf 48934106505241)) (node (lf 140204310421687) (lf 7674584201973245181964) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 1220741) (lf 3178765) (lf 7969822183543728963604) (lf 1220741)) (node (lf 1400995) (lf 1144030862041055299) (lf 1400995) (lf 1400995)) (node (lf 8523358271) (lf 98967321378868) (lf 8523358271) (lf 8523358271)) (node (lf 70925010280529) (lf 137999850405926) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 81000834017446539126980612) (lf 3522871) (lf 8707800041680603316260) (lf 81000834017446539126980612)) (node (lf 33538393350181) (lf 1134986279256653840) (lf 33538393350181) (lf 33538393350181)) (node (lf 15772262603) (lf 7527136373262611120182) (lf 15772262603) (lf 15772262603)) (node (lf 16040911047) (lf 1130537660848177232) (lf 16040911047) (lf 16040911047))) (node (node (lf 114358941221000) (lf 3162467) (lf 8707836094666878156880) (lf 114358941221000)) (node (lf 64325255864357) (lf 98966515908636) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400632852) (lf 1062934733338279944) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 15973843152) (lf 7674584199774221926408) (lf 15973843152) (lf 15973843152))) (node (node (lf 48929945346069) (lf 864774695835664408) (lf 48929945346069) (lf 48929945346069)) (node (lf 101717107875993) (lf 105564793733166) (lf 101717107875993) (lf 101717107875993)) (node (lf 14564368537) (lf 747682760227078164) (lf 14564368537) (lf 14564368537)) (node (lf 135256306679992) (lf 8560117989505461846028) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 13355786375) (lf 3326231) (lf 6125057705276382412822) (lf 13355786375)) (node (lf 8412526040113556504708) (lf 6641530507245635469328) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362543153) (lf 123156577386568) (lf 4362543153) (lf 4362543153)) (node (lf 827427) (lf 134150821412912) (lf 827427) (lf 827427))) (node (node (lf 6346382602072256233604) (lf 3522881) (lf 8781623047872106397734) (lf 6346382602072256233604)) (node (lf 1062952877763674276) (lf 100065759117336) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14832771277) (lf 7896161332227578953792) (lf 14832771277) (lf 14832771277)) (node (lf 1908965) (lf 1130538761970434152) (lf 1908965) (lf 1908965))) (node (node (lf 46732801187861) (lf 3277173) (lf 9076870070726705397868) (lf 46732801187861)) (node (lf 134702322458773) (lf 1144006674798854172) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761367) (lf 738675560435449868) (lf 1761367) (lf 1761367)) (node (lf 13724904574675183108148) (lf 9076689871766028861448) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 48932092846089) (lf 12080144436) (lf 48932092846089) (lf 48932092846089)) (node (lf 516147) (lf 105565330604086) (lf 516147) (lf 516147)) (node (lf 1810635) (lf 1130538756333289492) (lf 1810635) (lf 1810635)) (node (lf 114852675792889672658419772) (lf 6051198666989325418510) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 9740205143287027277828) (lf 3309861) (lf 9076689879462610255894) (lf 9740205143287027277828)) (node (lf 127005875298439) (lf 117657408552976) (lf 127005875298439) (lf 127005875298439)) (node (lf 15302557900) (lf 7896071249239915102252) (lf 15302557900) (lf 15302557900)) (node (lf 7315726437) (lf 1130534360702631992) (lf 7315726437) (lf 7315726437))) (node (node (lf 95667109314694) (lf 3440975) (lf 1071975465952673840) (lf 95667109314694)) (node (lf 91277957943850287122169870) (lf 1008898685709058072) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12322920488879407054862) (lf 9372081008709192351820) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 15906726093) (lf 6051162634893771505672) (lf 15906726093) (lf 15906726093))) (node (node (lf 117108525670533) (lf 3506557) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104730989123407855654) (lf 9298077833243826683932) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 118211661586583) (lf 1130534357749841932) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023543) (lf 1062924287440945160) (lf 2023543) (lf 2023543))) (node (node (lf 972878684850651272) (lf 783720896249823267) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1466523) (lf 14362001480) (lf 1466523) (lf 1466523)) (node (lf 8389402717) (lf 1130534358420930582) (lf 8389402717) (lf 8389402717)) (node (lf 115457101795695841518534718) (lf 891790796242944014) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))))) (node (node (node (node (node (lf 548869) (lf 9408965512754617893054) (lf 7305739393590442262542) (lf 548869)) (node (lf 1269899) (lf 94568939323436) (lf 1269899) (lf 1269899)) (node (lf 9224227824150015983770) (lf 117661435084876) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369933) (lf 828752501791981604) (lf 8389369933) (lf 8389369933))) (node (node (lf 92918464454789) (lf 3309863) (lf 9076770944255903072278) (lf 92918464454789)) (node (lf 8486322024707295297670) (lf 783718703803252752) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630279) (lf 954857684640268332) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 936857584546742342) (lf 7852564517) (lf 7852564517))) (node (node (lf 44531361898509) (lf 3391829) (lf 8707755016679445807160) (lf 44531361898509)) (node (lf 855780147877691534) (lf 810731500642664472) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5436448785) (lf 9372081019704308629600) (lf 5436448785) (lf 5436448785)) (node (lf 15906676941) (lf 7969624018563054534664) (lf 15906676941) (lf 15906676941))) (node (node (lf 7822230218758660702340) (lf 3441023) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101717107859607) (lf 9371954881531346681884) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191327264458147414166) (lf 1130538755796418572) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13798700558169410289718) (lf 7674485122781442850828) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1409392645) (lf 3482023) (lf 9076861011850404134926) (lf 1409392645)) (node (lf 6510092317) (lf 117653516124227) (lf 6510092317) (lf 6510092317)) (node (lf 16980123837) (lf 864785697729937452) (lf 16980123837) (lf 16980123837)) (node (lf 8523620447) (lf 936839992360697894) (lf 8523620447) (lf 8523620447))) (node (node (lf 1155085) (lf 3309873) (lf 8560118002699601379364) (lf 1155085)) (node (lf 1400875) (lf 9371756716550672252944) (lf 1400875) (lf 1400875)) (node (lf 57729259986953) (lf 8264961099116549947444) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986864231) (lf 108862054072390) (lf 7986864231) (lf 7986864231))) (node (node (lf 5436219409) (lf 3440987) (lf 8707836089169320017990) (lf 5436219409)) (node (lf 12148170899) (lf 7822338305145354944536) (lf 12148170899) (lf 12148170899)) (node (lf 14430150867) (lf 828747552714588168) (lf 14430150867) (lf 14430150867)) (node (lf 17114718383) (lf 7969660047360073564168) (lf 17114718383) (lf 17114718383))) (node (node (lf 118209782145171) (lf 918813493921603600) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737953542169) (lf 100067101294636) (lf 35737953542169) (lf 35737953542169)) (node (lf 12691760790363645214744) (lf 972862741193359374) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16577896681) (lf 7969741114352389636108) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 2617319431) (lf 3162383) (lf 9076689878363098628116) (lf 2617319431)) (node (lf 10773348923200854310916) (lf 6346364587667236257808) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953575599) (lf 963870387090407478) (lf 12953575599) (lf 12953575599)) (node (lf 123710025179345) (lf 138001997414448) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 95118293049483) (lf 3359035) (lf 8560262117887677497380) (lf 95118293049483)) (node (lf 59926403915789) (lf 7084252369413516525592) (lf 59926403915789) (lf 59926403915789)) (node (lf 12249124504285802504266) (lf 8265105215404137693238) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 9076870068535266164902) (lf 1130531064315183192) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14161191059) (lf 3260777) (lf 9076861048134287851600) (lf 14161191059)) (node (lf 93091568025198314593337380) (lf 116558702215196) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16443416787) (lf 1098963530357309448) (lf 16443416787) (lf 16443416787)) (node (lf 111830139851395719213236274) (lf 891787497708060680) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 48929945346057) (lf 10469531676) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953526453) (lf 123156980039726) (lf 12953526453) (lf 12953526453)) (node (lf 761931) (lf 891797948303196180) (lf 761931) (lf 761931)) (node (lf 1024123) (lf 9076689873965052117004) (lf 1024123) (lf 1024123)))) (node (node (node (lf 13355901063) (lf 3490077) (lf 7969732112650693017622) (lf 13355901063)) (node (lf 10847144912192639614982) (lf 9297861653864642740240) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 106115624304824) (lf 6641611587432091074604) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925349) (lf 10402922544) (lf 1925349) (lf 1925349))) (node (node (lf 7527046286980976582788) (lf 3342663) (lf 1071947979370119206) (lf 7527046286980976582788)) (node (lf 1433647) (lf 117657945423896) (lf 1433647) (lf 1433647)) (node (lf 14832738445) (lf 9371909865326282195008) (lf 14832738445) (lf 14832738445)) (node (lf 15906726091) (lf 1130537662727225452) (lf 15906726091) (lf 15906726091))) (node (node (lf 83418980840616371656237060) (lf 3277175) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9002857884217955877012) (lf 810733699665920028) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426780905495) (lf 828747552983023628) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664576181) (lf 9076734907762302648328) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 119307280507017) (lf 589891) (lf 119307280507017) (lf 119307280507017)) (node (lf 94905178124558540946620442) (lf 123157516910646) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056415) (lf 1130504671606538262) (lf 2056415) (lf 2056415)) (node (lf 1139548161054703836) (lf 7305649321597894688782) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 1138821) (lf 70926889394241) (lf 9002902898769591320590) (lf 1138821)) (node (lf 85837127663780156267462668) (lf 918829986596020270) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362575901) (lf 117661971955796) (lf 4362575901) (lf 4362575901)) (node (lf 15101305037) (lf 1130517866685792292) (lf 15101305037) (lf 15101305037))) (node (node (lf 684626317392527492) (lf 3440941) (lf 9076861016248450646038) (lf 684626317392527492)) (node (lf 101716168335497) (lf 1134999474738790416) (lf 101716168335497) (lf 101716168335497)) (node (lf 5839052807) (lf 9298077842039919706156) (lf 5839052807) (lf 5839052807)) (node (lf 15638241445) (lf 1130522267014070342) (lf 15638241445) (lf 15638241445))) (node (node (lf 3288473615) (lf 3539285) (lf 9002983986652628320312) (lf 3288473615)) (node (lf 1071961176664227982) (lf 9371756720948718764056) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750395977) (lf 698134917183275016) (lf 53331750395977) (lf 53331750395977)) (node (lf 15906480301) (lf 9076428662987640897544) (lf 15906480301) (lf 15906480301))) (node (node (lf 30238247673875) (lf 3244417) (lf 30238247673875) (lf 30238247673875)) (node (lf 105015642742935) (lf 12080971828) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798001593970114710) (lf 1130485979371716622) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783975) (lf 8781289767206029213708) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 10000343173) (lf 3211529) (lf 7969669061156398088212) (lf 10000343173)) (node (lf 6510092305) (lf 963882476215304259) (lf 6510092305) (lf 6510092305)) (node (lf 12684992669) (lf 1135001675372658732) (lf 12684992669) (lf 12684992669)) (node (lf 15101321431) (lf 1130531060959739942) (lf 15101321431) (lf 15101321431))) (node (node (lf 24740957921293) (lf 3473717) (lf 8707755005684329529380) (lf 24740957921293)) (node (lf 15772000427) (lf 7822284257551779889168) (lf 15772000427) (lf 15772000427)) (node (lf 57730333745161) (lf 918833285130944564) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986798631) (lf 1044949473161969744) (lf 7986798631) (lf 7986798631))) (node (node (lf 114908697059465) (lf 3318163) (lf 1044943973791891526) (lf 114908697059465)) (node (lf 8929043885775664726162) (lf 9371909843336049639448) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430134419) (lf 936833943771676680) (lf 14430134419) (lf 14430134419)) (node (lf 16040960233) (lf 6789077433839769534472) (lf 16040960233) (lf 16040960233))) (node (node (lf 7896026202252887867526) (lf 1134986279256612880) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1405158271937314840) (lf 116559775957036) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 14564384981) (lf 1062934733740933134) (lf 14564384981) (lf 14564384981)) (node (lf 16577798329) (lf 891789696731316236) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 4764852231) (lf 3490065) (lf 8707836061681529323540) (lf 4764852231)) (node (lf 125905692598437) (lf 7895891089861657165840) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325167) (lf 954868685393788992) (lf 17114325167) (lf 17114325167)) (node (lf 123709958095064) (lf 138003205521456) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 112709673787525) (lf 3506491) (lf 9076861023945032040484) (lf 112709673787525)) (node (lf 90673421238057828838834188) (lf 8264843990133075312664) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12249124504285601153036) (lf 963875879145504832) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1621353597059760200) (lf 1130538760896692312) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1220629) (lf 3195245) (lf 8781713147352444665944) (lf 1220629)) (node (lf 99517816152213) (lf 139648446742556) (lf 99517816152213) (lf 99517816152213)) (node (lf 16443449557) (lf 85221279006728) (lf 16443449557) (lf 16443449557)) (node (lf 16577880243) (lf 7674674271766769500168) (lf 16577880243) (lf 16577880243))) (node (node (lf 5972893717) (lf 85766739353628) (lf 5972893717) (lf 5972893717)) (node (lf 106115288604825) (lf 12080185396) (lf 106115288604825) (lf 106115288604825)) (node (lf 778267) (lf 1130517865612050452) (lf 778267) (lf 778267)) (node (lf 2089211) (lf 8707836057283482812428) (lf 2089211) (lf 2089211)))) (node (node (node (lf 40133852209157) (lf 3277089) (lf 972859988790083606) (lf 40133852209157)) (node (lf 127005338443943) (lf 95667175669776) (lf 127005338443943) (lf 127005338443943)) (node (lf 12953567416) (lf 7527082324569524437036) (lf 12953567416) (lf 12953567416)) (node (lf 1990887) (lf 936849887965347896) (lf 1990887) (lf 1990887))) (node (node (lf 96216999387275) (lf 3391821) (lf 1044943972181000240) (lf 96216999387275)) (node (lf 61026184060967) (lf 810740302104395800) (lf 61026184060967) (lf 61026184060967)) (node (lf 7449747527) (lf 1135023662652096584) (lf 7449747527) (lf 7449747527)) (node (lf 9224444023324234301610) (lf 1130538762238869612) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 99516339626131) (lf 3187075) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339772698647) (lf 864776895194464284) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748167) (lf 936833944040112140) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443547861) (lf 9076770936559321677832) (lf 16443547861) (lf 16443547861))) (node (node (lf 119309428007061) (lf 15033720928) (lf 119309428007061) (lf 119309428007061)) (node (lf 1548443) (lf 116561118134336) (lf 1548443) (lf 1548443)) (node (lf 1728667) (lf 1130517865746268182) (lf 1728667) (lf 1728667)) (node (lf 9335178535360133824700) (lf 8781388847497343172622) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 9076734911060837531662) (lf 1204359)) (node (lf 990895282651873428) (lf 954863182198366262) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8389107765) (lf 123159664394326) (lf 8389107765) (lf 8389107765)) (node (lf 16980353237) (lf 1071946881670430756) (lf 16980353237) (lf 16980353237))) (node (node (lf 756688309946753156) (lf 3359023) (lf 8560036937906308562980) (lf 756688309946753156)) (node (lf 128105521160357) (lf 7527046280379342618640) (lf 128105521160357) (lf 128105521160357)) (node (lf 15436669062) (lf 7084360467899201519662) (lf 15436669062) (lf 15436669062)) (node (lf 2007269) (lf 1130533262130511942) (lf 2007269) (lf 2007269))) (node (node (lf 26939175837705) (lf 3473751) (lf 9076861034940148318264) (lf 26939175837705)) (node (lf 35737416605713) (lf 864774696171208728) (lf 35737416605713) (lf 35737416605713)) (node (lf 12396644407632368042000) (lf 698139315229851656) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 9298226494919463764140) (lf 7305550239107557474312) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10256777027746147745798) (lf 774708755769425936) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9076653869361651925142) (lf 13691584588) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106603545) (lf 85221681004558) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577781943) (lf 675616913140924428) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11074117765) (lf 3326217) (lf 7674584206371291693076) (lf 11074117765)) (node (lf 319523) (lf 963886874261880899) (lf 319523) (lf 319523)) (node (lf 1564735) (lf 963865989043896366) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 1130534359494672422) (lf 1843297) (lf 1843297))) (node (node (lf 42334217805837) (lf 3408183) (lf 891802894763343908) (lf 42334217805837)) (node (lf 1417261) (lf 918813493921644560) (lf 1417261) (lf 1417261)) (node (lf 630859) (lf 8265096207105371308084) (lf 630859) (lf 630859)) (node (lf 15638257863) (lf 1130534362313244752) (lf 15638257863) (lf 15638257863))) (node (node (lf 936828446616682632) (lf 3490145) (lf 1062958372301406278) (lf 936828446616682632)) (node (lf 29140480991253) (lf 11275567132) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327403610133) (lf 1130522262853320712) (lf 64327403610133) (lf 64327403610133)) (node (lf 130857723298000) (lf 8559964864919107715080) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 1677910037) (lf 10201096216) (lf 1677910037) (lf 1677910037)) (node (lf 106115288719529) (lf 139649520484396) (lf 106115288719529) (lf 106115288719529)) (node (lf 14564384921) (lf 698140415546802196) (lf 14564384921) (lf 14564384921)) (node (lf 16443449529) (lf 1062926485121531916) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 9597689991) (lf 3162391) (lf 9076843000750429503508) (lf 9597689991)) (node (lf 6641602578041397330052) (lf 85771570872336) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362592305) (lf 1144019869743693888) (lf 4362592305) (lf 4362592305)) (node (lf 843877) (lf 138004547862576) (lf 843877) (lf 843877))) (node (node (lf 95118293049477) (lf 3375425) (lf 8707800042780114944038) (lf 95118293049477)) (node (lf 130304812884133) (lf 94568200896536) (lf 130304812884133) (lf 130304812884133)) (node (lf 15906480331) (lf 8265060184905422045248) (lf 15906480331) (lf 15906480331)) (node (lf 1908967) (lf 1130534363923857512) (lf 1908967) (lf 1908967))) (node (node (lf 29139004497941) (lf 3473779) (lf 9076861061328427384936) (lf 29139004497941)) (node (lf 134702591025317) (lf 864783497901375516) (lf 134702591025317) (lf 134702591025317)) (node (lf 14832803989) (lf 1130484879725854732) (lf 14832803989) (lf 14832803989)) (node (lf 68727329169461) (lf 8560181037701221892104) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3825410057) (lf 1376419) (lf 3825410057) (lf 3825410057)) (node (lf 7084382990303170461848) (lf 123157382692916) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 104576584825608356753915930) (lf 1071941933398343700) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 70926889558125) (lf 9076861010750892507148) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 9740205138888510980100) (lf 3195173) (lf 7969885235038023893014) (lf 9740205138888510980100)) (node (lf 100617059360903) (lf 9664266256) (lf 100617059360903) (lf 100617059360903)) (node (lf 680003) (lf 7084369473998944649260) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 1130531062167699512) (lf 1990819) (lf 1990819))) (node (node (lf 783705509597364358) (lf 3539277) (lf 108860241657904) (lf 783705509597364358)) (node (lf 34637770711055) (lf 918826693161484312) (lf 34637770711055) (lf 34637770711055)) (node (lf 7449665551) (lf 9298113888429124780108) (lf 7449665551) (lf 7449665551)) (node (lf 13429720636300764741676) (lf 5239505895649074839560) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 117108525703317) (lf 3416479) (lf 117108525703317) (lf 117108525703317)) (node (lf 34638307581975) (lf 963856087936204828) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804250415303) (lf 1130531059214909452) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664461493) (lf 8781713103371979554824) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 972878684850667668) (lf 17046683715) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564827) (lf 139650862661696) (lf 1564827) (lf 1564827)) (node (lf 1810525) (lf 1062934734277804054) (lf 1810525) (lf 1810525)) (node (lf 115457138711704186634747966) (lf 7969741115451901263886) (lf 115457138711704186634747966) (lf 115457138711704186634747966))))) (node (node (node (node (lf 1089541) (lf 3260675) (lf 9002983963562884136974) (lf 1089541)) (node (lf 4362313753) (lf 963875879145463872) (lf 4362313753) (lf 4362313753)) (node (lf 95509714830349899516968988) (lf 139653010145376) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 16980353181) (lf 137999849750566) (lf 16980353181) (lf 16980353181))) (node (node (lf 11476770955) (lf 3522863) (lf 1044925280483147812) (lf 11476770955)) (node (lf 1044936279962468516) (lf 7895990169053459496976) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57729796874311) (lf 8264961095818015064110) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449944167) (lf 1098987171132375110) (lf 7449944167) (lf 7449944167))) (node (node (lf 44533509398541) (lf 3277145) (lf 9002947965552190685254) (lf 44533509398541)) (node (lf 1466419) (lf 9298023787849274884120) (lf 1466419) (lf 1466419)) (node (lf 15101206673) (lf 747682759421771784) (lf 15101206673) (lf 15101206673)) (node (lf 17114718443) (lf 5534689829625983565832) (lf 17114718443) (lf 17114718443))) (node (node (lf 118207768879251) (lf 810727102260609040) (lf 118207768879251) (lf 118207768879251)) (node (lf 1515577) (lf 16912810108) (lf 1515577) (lf 1515577)) (node (lf 53332287332425) (lf 891797947900542990) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204310323415) (lf 7969732107153134878732) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1351813) (lf 3195149) (lf 8560117993903508357140) (lf 1351813)) (node (lf 1466531) (lf 1008923975214694486) (lf 1466531) (lf 1466531)) (node (lf 4228309039) (lf 954862088324022324) (lf 4228309039) (lf 4228309039)) (node (lf 6510288977) (lf 101165472088112) (lf 6510288977) (lf 6510288977))) (node (node (lf 81000834017453136398098436) (lf 3178809) (lf 8781587017975575740452) (lf 81000834017453136398098436)) (node (lf 26941055082509) (lf 7822338300747308433424) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980235) (lf 8265006136212335362102) (lf 13758980235) (lf 13758980235)) (node (lf 16040911015) (lf 1107999867945271376) (lf 16040911015) (lf 16040911015))) (node (node (lf 1204243) (lf 3195235) (lf 9076770976141740277840) (lf 1204243)) (node (lf 64325255864341) (lf 100066027552796) (lf 64325255864341) (lf 64325255864341)) (node (lf 12544308436063486623764) (lf 1130533257969762312) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 15973810384) (lf 8707601867903835865096) (lf 15973810384) (lf 15973810384))) (node (node (lf 1677910025) (lf 918817891968114712) (lf 1677910025) (lf 1677910025)) (node (lf 12416639145) (lf 11677532206) (lf 12416639145) (lf 12416639145)) (node (lf 15101272217) (lf 1130494775867523092) (lf 15101272217) (lf 15101272217)) (node (lf 135256306548920) (lf 7969885229540465754124) (lf 135256306548920) (lf 135256306548920)))) (node (node (node (lf 10134610055) (lf 3375389) (lf 738672805482364950) (lf 10134610055)) (node (lf 1368103) (lf 7084252365015470014480) (lf 1368103) (lf 1368103)) (node (lf 70922862534705) (lf 1008918477992099916) (lf 70922862534705) (lf 70922862534705)) (node (lf 876647) (lf 138005084799024) (lf 876647) (lf 876647))) (node (node (lf 7526974222789667537028) (lf 3547567) (lf 9076770953051996094502) (lf 7526974222789667537028)) (node (lf 1062944631225090188) (lf 105563317338136) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15906513101) (lf 8265096213702441074752) (lf 15906513101) (lf 15906513101)) (node (lf 1908905) (lf 138004279591016) (lf 1908905) (lf 1908905))) (node (node (lf 83418980732527781374738436) (lf 3342709) (lf 9076897092324469669996) (lf 83418980732527781374738436)) (node (lf 6936804533563976614036) (lf 6641602571436743295004) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106587207) (lf 747682759690207244) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980549875) (lf 891787501600555016) (lf 16980549875) (lf 16980549875))) (node (node (lf 84122774184073) (lf 12214362166) (lf 84122774184073) (lf 84122774184073)) (node (lf 516123) (lf 12214403126) (lf 516123) (lf 516123)) (node (lf 2056413) (lf 738675561106538518) (lf 2056413) (lf 2056413)) (node (lf 114852675792889672658288700) (lf 6051207674188580175886) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 84122371432583) (lf 3162407) (lf 8560226081394077073430) (lf 84122371432583)) (node (lf 6715398561535624495238) (lf 123154966773776) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14228750468) (lf 8265006130714777223212) (lf 14228750468) (lf 14228750468)) (node (lf 7852597349) (lf 1130537659237564472) (lf 7852597349) (lf 7852597349))) (node (node (lf 1187857) (lf 3457359) (lf 1108004263508508720) (lf 1187857)) (node (lf 131403384971431) (lf 1134999475275661336) (lf 131403384971431) (lf 131403384971431)) (node (lf 12322920488879407022094) (lf 9298122900026426048596) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 15906726061) (lf 6124949611188743929864) (lf 15906726061) (lf 15906726061))) (node (node (lf 117110136348821) (lf 3539325) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104730989123407855638) (lf 8265096193911231774748) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804653068487) (lf 1098955282677194764) (lf 135804653068487) (lf 135804653068487)) (node (lf 65428660084791) (lf 6051171644292049518604) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1269787) (lf 783720904101576748) (lf 1269787) (lf 1269787)) (node (lf 2056371) (lf 15033172040) (lf 2056371) (lf 2056371)) (node (lf 6510321693) (lf 1130537656955863062) (lf 6510321693) (lf 6510321693)) (node (lf 1148555360443678942) (lf 936826793187737614) (lf 1148555360443678942) (lf 1148555360443678942)))))) (node (node (node (node (node (lf 90119) (lf 70927023841377) (lf 7674737325460087685134) (lf 90119)) (node (lf 1286173) (lf 1008900880973979692) (lf 1286173) (lf 1286173)) (node (lf 1548349) (lf 123158993305676) (lf 1548349) (lf 1548349)) (node (lf 6241755165) (lf 891802896575283236) (lf 6241755165) (lf 6241755165))) (node (node (lf 92919001325701) (lf 3326247) (lf 972859991474765846) (lf 92919001325701)) (node (lf 101716168335525) (lf 810740301567524880) (lf 101716168335525) (lf 101716168335525)) (node (lf 5839069255) (lf 963864884029227052) (lf 5839069255) (lf 5839069255)) (node (lf 15906709733) (lf 1130517868967493702) (lf 15906709733) (lf 15906709733))) (node (node (lf 1140973577) (lf 3424597) (lf 9076689898154307928120) (lf 1140973577)) (node (lf 1071961176664260774) (lf 7896017195049270280216) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6510223433) (lf 85221278965768) (lf 6510223433) (lf 6510223433)) (node (lf 15906676909) (lf 8559919828922833928200) (lf 15906676909) (lf 15906676909))) (node (node (lf 7822230220957683957892) (lf 3473791) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802102669479) (lf 9372080982320913285148) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571222) (lf 698139315632504846) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17114783987) (lf 7969633027961332547596) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 1071934785230585870) (lf 2483134469)) (node (lf 4362280977) (lf 138546787188803) (lf 4362280977) (lf 4362280977)) (node (lf 12685058221) (lf 94569274867756) (lf 12685058221) (lf 12685058221)) (node (lf 778327) (lf 1130517866820010022) (lf 778327) (lf 778327))) (node (node (lf 15944059559947) (lf 3375413) (lf 7674737337554715590692) (lf 15944059559947)) (node (lf 3154485291) (lf 9297978747454954586128) (lf 3154485291) (lf 3154485291)) (node (lf 57730333810761) (lf 7527136372163099492404) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449927751) (lf 138001997889606) (lf 7449927751) (lf 7449927751))) (node (node (lf 82209907429028706310520840) (lf 3473755) (lf 9076770970644182138950) (lf 82209907429028706310520840)) (node (lf 16308936883) (lf 8265096191712208519192) (lf 16308936883) (lf 16308936883)) (node (lf 16309199059) (lf 1130504670667014152) (lf 16309199059) (lf 16309199059)) (node (lf 140203773485231) (lf 8559955857719852957704) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 819738705199775878) (lf 954842291477438480) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1405158271937331252) (lf 105564659515436) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 12691792317210438467608) (lf 1130522263255973902) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16577896665) (lf 8560036924712169029644) (lf 16577896665) (lf 16577896665)))) (node (node (node (lf 4764803079) (lf 3211535) (lf 8560226080294565445652) (lf 4764803079)) (node (lf 10773348927598900822020) (lf 6641512492847125954576) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 17114341567) (lf 1008906383364194358) (lf 17114341567) (lf 17114341567)) (node (lf 123709890961617) (lf 114359611818032) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 112710479093899) (lf 3391803) (lf 9076770951952484466724) (lf 112710479093899)) (node (lf 90671650296583557193433100) (lf 702645109585575960) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12249052440094493458444) (lf 9298122883533751631926) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1908841) (lf 1062968269717995608) (lf 1908841) (lf 1908841))) (node (node (lf 12013723795) (lf 3309929) (lf 9076897076931306881104) (lf 12013723795)) (node (lf 93091568025198314593337364) (lf 117658213859356) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295916693) (lf 1130537656016338952) (lf 14295916693) (lf 14295916693)) (node (lf 16577896691) (lf 936823494652854280) (lf 16577896691) (lf 16577896691))) (node (node (lf 48932092846103) (lf 810737553593761820) (lf 48932092846103) (lf 48932092846103)) (node (lf 101716973658265) (lf 138550143057966) (lf 101716973658265) (lf 101716973658265)) (node (lf 761883) (lf 1130512368053829652) (lf 761883) (lf 761883)) (node (lf 1040507) (lf 891789700623810572) (lf 1040507) (lf 1040507)))) (node (node (node (lf 13356032135) (lf 3522845) (lf 8560027923010472411158) (lf 13356032135)) (node (lf 88859811120685952352403462) (lf 9371648630159615164432) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 106115624304824) (lf 7084333445201925619756) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990885) (lf 16845373488) (lf 1990885) (lf 1990885))) (node (node (lf 1171471) (lf 3408201) (lf 891813885987192880) (lf 1171471)) (node (lf 26941189349415) (lf 123155503644696) (lf 26941189349415) (lf 26941189349415)) (node (lf 15906480269) (lf 9298167925027583557696) (lf 15906480269) (lf 15906480269)) (node (lf 15906726059) (lf 1108015258624950299) (lf 15906726059) (lf 15906726059))) (node (node (lf 86321931657363) (lf 3309943) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002857885867424645268) (lf 7527082315773431414812) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215151174) (lf 1130504670935449612) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980549861) (lf 936823497874341896) (lf 16980549861) (lf 16980549861))) (node (node (lf 119309428007063) (lf 13690830915) (lf 119309428007063) (lf 119309428007063)) (node (lf 1564861) (lf 138550679928886) (lf 1564861) (lf 1564861)) (node (lf 1826971) (lf 891797948437413910) (lf 1826971) (lf 1826971)) (node (lf 1139548161054703804) (lf 7674584203072756809742) (lf 1139548161054703804) (lf 1139548161054703804))))) (node (node (node (node (lf 1204357) (lf 1729453183866994752) (lf 9076689875064563744782) (lf 1204357)) (node (lf 121506572181645) (lf 918833285130903604) (lf 121506572181645) (lf 121506572181645)) (node (lf 8389140541) (lf 123159530176596) (lf 8389140541) (lf 8389140541)) (node (lf 16980386013) (lf 972867689868099620) (lf 16980386013) (lf 16980386013))) (node (node (lf 756683911430455428) (lf 3457325) (lf 7305658340891777351716) (lf 756683911430455428)) (node (lf 128105521160359) (lf 6420241635954756255760) (lf 128105521160359) (lf 128105521160359)) (node (lf 98531217821732469624815622) (lf 8265096202707324796972) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443613413) (lf 1044943975603830854) (lf 16443613413) (lf 16443613413))) (node (node (lf 5435957263) (lf 3359063) (lf 9076770962947600744504) (lf 5435957263)) (node (lf 35737416622125) (lf 819738699897421848) (lf 35737416622125) (lf 35737416622125)) (node (lf 44535388905489) (lf 1130480481410842632) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104127590605) (lf 630578723212591112) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 47832447000599) (lf 3342721) (lf 47832447000599) (lf 47832447000599)) (node (lf 135801968320663) (lf 12215189558) (lf 135801968320663) (lf 135801968320663)) (node (lf 1777753) (lf 738675560569667598) (lf 1777753) (lf 1777753)) (node (lf 17114783959) (lf 5534689831825006821388) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 11074084997) (lf 3227913) (lf 8707538824106122330132) (lf 11074084997)) (node (lf 1297071878934036496) (lf 1008918473160097859) (lf 1297071878934036496) (lf 1297071878934036496)) (node (lf 16980091053) (lf 819750800967778350) (lf 16980091053) (lf 16980091053)) (node (lf 17114603743) (lf 1062940781927301158) (lf 17114603743) (lf 17114603743))) (node (node (lf 42333143965709) (lf 3506485) (lf 8781541981979301953572) (lf 42333143965709)) (node (lf 11745452171) (lf 8265006115321614434320) (lf 11745452171) (lf 11745452171)) (node (lf 12101532535098593321030) (lf 963869282075738164) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 6912794663) (lf 1130531063778312272) (lf 6912794663) (lf 6912794663))) (node (node (lf 114908697043081) (lf 3375457) (lf 8781713137456840015942) (lf 114908697043081)) (node (lf 1482805) (lf 9298167903037351002136) (lf 1482805) (lf 1482805)) (node (lf 1089988771796639890) (lf 1130517864806744072) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16040960209) (lf 7305586267904576503816) (lf 16040960209) (lf 16040960209))) (node (node (lf 963870386017198214) (lf 1143993478645571600) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 106115288719541) (lf 117659287601196) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311441764505) (lf 1071941932995690510) (lf 119311441764505) (lf 119311441764505)) (node (lf 16577667257) (lf 936825693676109836) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 2617434119) (lf 3522833) (lf 9076770943156391444500) (lf 2617434119)) (node (lf 125906229469349) (lf 8264825971336519286800) (lf 125906229469349) (lf 125906229469349)) (node (lf 1144019871287656622) (lf 963875884648546368) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 123709958095056) (lf 127553751547952) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 95118293082253) (lf 3522875) (lf 972868784883105830) (lf 95118293082253)) (node (lf 95119232770189) (lf 9297861658262689251352) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124504285802504204) (lf 1144019866924679232) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1621353597059760200) (lf 1062977065811017832) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 15944596496403) (lf 3244397) (lf 9003074076237361938520) (lf 15944596496403)) (node (lf 134702322573461) (lf 774711505353801756) (lf 134702322573461) (lf 134702322573461)) (node (lf 14564368533) (lf 698136016963354636) (lf 14564368533) (lf 14564368533)) (node (lf 9224480056519836713138) (lf 7969822176946659196936) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 31337759285257) (lf 918820090991370268) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953526441) (lf 112162266251316) (lf 12953526441) (lf 12953526441)) (node (lf 680011) (lf 1044920335634071572) (lf 680011) (lf 680011)) (node (lf 2056435) (lf 8707908114877520871436) (lf 2056435) (lf 2056435)))) (node (node (node (lf 40133852274697) (lf 3293473) (lf 1107967979624464406) (lf 40133852274697)) (node (lf 100616656707719) (lf 98965710602256) (lf 100616656707719) (lf 100616656707719)) (node (lf 12953551032) (lf 8264952087519248678956) (lf 12953551032) (lf 12953551032)) (node (lf 1892515) (lf 1130517868027969592) (lf 1892515) (lf 1892515))) (node (node (lf 96216999387271) (lf 3440973) (lf 1062958370958917680) (lf 96216999387271)) (node (lf 61026184060943) (lf 819747501359153176) (lf 61026184060943) (lf 61026184060943)) (node (lf 5436399631) (lf 1008923970718318664) (lf 5436399631) (lf 5436399631)) (node (lf 1941613) (lf 1130537662861443182) (lf 1941613) (lf 1941613))) (node (node (lf 117108525670547) (lf 3219847) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424767508519) (lf 7822284264148849655836) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441748119) (lf 972862741059141644) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443547829) (lf 8707908112678497615880) (lf 16443547829) (lf 16443547829))) (node (node (lf 119309428007049) (lf 15033172035) (lf 119309428007049) (lf 119309428007049)) (node (lf 2056381) (lf 117660629778496) (lf 2056381) (lf 2056381)) (node (lf 2056395) (lf 1130522263792844822) (lf 2056395) (lf 2056395)) (node (lf 2089087) (lf 9002749776382260445198) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1335431) (lf 3195139) (lf 8560262105793049591822) (lf 1335431)) (node (lf 990895282651873420) (lf 105557948653632) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4094009373) (lf 138552827412566) (lf 4094009373) (lf 4094009373)) (node (lf 14832803997) (lf 1098968479434702884) (lf 14832803997) (lf 14832803997))) (node (node (lf 1006739467) (lf 3408175) (lf 891802890870849572) (lf 1006739467)) (node (lf 128104447385737) (lf 9297933711458680799248) (lf 128104447385737) (lf 128104447385737)) (node (lf 126458200121478) (lf 7527082325669036064814) (lf 126458200121478) (lf 126458200121478)) (node (lf 16443547813) (lf 1071965573368102982) (lf 16443547813) (lf 16443547813))) (node (node (lf 44531361882121) (lf 3490135) (lf 7969930297422576746566) (lf 44531361882121)) (node (lf 1369121227842879504) (lf 7527136356769936703512) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 15101206733) (lf 698140414741495816) (lf 15101206733) (lf 15101206733)) (node (lf 1957999) (lf 7674485120582419595272) (lf 1957999) (lf 1957999))) (node (node (lf 84023517546404981246148614) (lf 774698305241579536) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076626847213796245654) (lf 14228455508) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348809) (lf 137998239137806) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577650871) (lf 738667307924226060) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1155205) (lf 3457291) (lf 8560027921910960783380) (lf 1155205)) (node (lf 1351843) (lf 1008922871206674499) (lf 1351843) (lf 1351843)) (node (lf 4362592311) (lf 1008901985317683246) (lf 4362592311) (lf 4362592311)) (node (lf 6510338129) (lf 1130537658029604902) (lf 6510338129) (lf 6510338129))) (node (node (lf 80999653353768227677749252) (lf 3424567) (lf 7969930278730879074340) (lf 80999653353768227677749252)) (node (lf 26941055131685) (lf 954842291477479440) (lf 26941055131685) (lf 26941055131685)) (node (lf 876619) (lf 9298122882434240004148) (lf 876619) (lf 876619)) (node (lf 15638257831) (lf 1098992666072973339) (lf 15638257831) (lf 15638257831))) (node (node (lf 114358941237388) (lf 3514795) (lf 9076897071433748742214) (lf 114358941237388)) (node (lf 64324987412517) (lf 94568469331996) (lf 64324987412517) (lf 64324987412517)) (node (lf 12544308438262711230546) (lf 1044920334828765192) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 15973843176) (lf 8707538817509052563464) (lf 15973843176) (lf 15973843176))) (node (node (lf 13745439023113) (lf 810731500307120152) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288719513) (lf 98967723868206) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101272277) (lf 1130485979774369812) (lf 15101272277) (lf 15101272277)) (node (lf 15638143161) (lf 76974404272140) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 10134560903) (lf 3277079) (lf 9076861015148939018260) (lf 10134560903)) (node (lf 8412490009117514285188) (lf 756690508969115664) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8657575999) (lf 112161460944968) (lf 8657575999) (lf 8657575999)) (node (lf 942181) (lf 130852286480432) (lf 942181) (lf 942181))) (node (node (lf 112710479093893) (lf 3408193) (lf 9076734924254977064998) (lf 112710479093893)) (node (lf 130303739076749) (lf 95667712540696) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980237) (lf 9298077853035035983936) (lf 13758980237) (lf 13758980237)) (node (lf 15638257833) (lf 1099005862830047336) (lf 15638257833) (lf 15638257833))) (node (node (lf 46731190542357) (lf 3178869) (lf 9076897090125446414440) (lf 46731190542357)) (node (lf 134702591025301) (lf 92369446305820) (lf 134702591025301) (lf 134702591025301)) (node (lf 16443416725) (lf 698140415009931276) (lf 16443416725) (lf 16443416725)) (node (lf 13724936101522781798484) (lf 8707754990291166740488) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5972893705) (lf 11544059948) (lf 5972893705) (lf 5972893705)) (node (lf 499763) (lf 138550545711156) (lf 499763) (lf 499763)) (node (lf 1827037) (lf 1130534358286712852) (lf 1827037) (lf 1827037)) (node (lf 70926889558077) (lf 1062926486464200716) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 9740205143286557491204) (lf 3227941) (lf 8560181045397803286550) (lf 9740205143286557491204)) (node (lf 127005875364007) (lf 112159850332176) (lf 127005875364007) (lf 127005875364007)) (node (lf 15369674957) (lf 8264961094718503436332) (lf 15369674957) (lf 15369674957)) (node (lf 1089999768121016482) (lf 1062950677531951160) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 95667176464522) (lf 3359055) (lf 1107999865461932080) (lf 95667176464522)) (node (lf 61026049777679) (lf 954855490180513816) (lf 61026049777679) (lf 61026049777679)) (node (lf 12322920488879407054918) (lf 9371900864724097204300) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 13429788191944442740780) (lf 5460866824533992112136) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 117110136316053) (lf 3441021) (lf 117110136316053) (lf 117110136316053)) (node (lf 65424633159703) (lf 1008892084880998428) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441649815) (lf 1062934733606715404) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664330421) (lf 9003074032256896827400) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7969822186296669536392) (lf 95668787241006) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 2056383) (lf 13690830920) (lf 2056383) (lf 2056383)) (node (lf 6510321749) (lf 1130533258909286422) (lf 6510321749) (lf 6510321749)) (node (lf 115457138711704186634616894) (lf 747675612059320334) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 872488965) (lf 3285391) (lf 9076770939857856561166) (lf 872488965)) (node (lf 6509797401) (lf 1135012667535679552) (lf 6509797401) (lf 6509797401)) (node (lf 12953559221) (lf 139654889193596) (lf 12953559221) (lf 12953559221)) (node (lf 1826911) (lf 1130504672680280102) (lf 1826911) (lf 1826911))) (node (node (lf 13624254603) (lf 3178801) (lf 7305739405685070168100) (lf 13624254603)) (node (lf 1044928033423917192) (lf 810727102596153360) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535120453641) (lf 8265006131814288850990) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986815079) (lf 1130537660177088582) (lf 7986815079) (lf 7986815079))) (node (node (lf 3288473609) (lf 3342681) (lf 9076734941847163109446) (lf 3288473609)) (node (lf 3691421747) (lf 9371810764144247308312) (lf 3691421747) (lf 3691421747)) (node (lf 123159329734800) (lf 1130494775062216712) (lf 123159329734800) (lf 123159329734800)) (node (lf 16040943791) (lf 6789068426640514777096) (lf 16040943791) (lf 16040943791))) (node (node (lf 100615582834823) (lf 864770297789153296) (lf 100615582834823) (lf 100615582834823)) (node (lf 35737953558581) (lf 17047027838) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287332377) (lf 1130512367651176462) (lf 53332287332377) (lf 53332287332377)) (node (lf 140204310323383) (lf 8560027917512914272268) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 1105927) (lf 3244301) (lf 7674737328758622568468) (lf 1105927)) (node (lf 1351717) (lf 1135030259721961539) (lf 1351717) (lf 1351717)) (node (lf 8523341879) (lf 1008905283852566580) (lf 8523341879) (lf 8523341879)) (node (lf 8657838169) (lf 101163324604464) (lf 8657838169) (lf 8657838169))) (node (node (lf 86321394720907) (lf 3211577) (lf 9002947946860493013028) (lf 86321394720907)) (node (lf 59926672416805) (lf 9372080975723843518480) (lf 59926672416805) (lf 59926672416805)) (node (lf 128656552321162) (lf 9298023804341949300790) (lf 128656552321162) (lf 128656552321162)) (node (lf 16577781959) (lf 1130538760359821392) (lf 16577781959) (lf 16577781959))) (node (node (lf 1543675923) (lf 3178857) (lf 8707908152260916215888) (lf 1543675923)) (node (lf 64325524299797) (lf 105563585773596) (lf 64325524299797) (lf 64325524299797)) (node (lf 12544308438262711230484) (lf 1071941932593037320) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 15839592656) (lf 9076536749378697986056) (lf 15839592656) (lf 15839592656))) (node (node (lf 3825410071) (lf 954846689523949592) (lf 3825410071) (lf 3825410071)) (node (lf 12416639129) (lf 112161863598126) (lf 12416639129) (lf 12416639129)) (node (lf 1008925627905638552) (lf 85222083657748) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 1108019664322756792) (lf 8560181039900245147660) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 11208351879) (lf 3391773) (lf 6789140491931134230550) (lf 11208351879)) (node (lf 10846928735012479320070) (lf 702640711539064848) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8657575993) (lf 1008922876038611028) (lf 8657575993) (lf 8657575993)) (node (lf 843843) (lf 135250333057072) (lf 843843) (lf 843843))) (node (node (lf 7527046280383705464964) (lf 3162439) (lf 8707908129171172032550) (lf 7527046280383705464964)) (node (lf 1062952877763674252) (lf 10201137176) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14027432077) (lf 9371900858127027437632) (lf 14027432077) (lf 14027432077)) (node (lf 7449976939) (lf 1071986464089030764) (lf 7449976939) (lf 7449976939))) (node (node (lf 83418980840616371656237074) (lf 3162487) (lf 1108015259296120940) (lf 83418980840616371656237074)) (node (lf 9002857885867424759972) (lf 774704902646890524) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426915254343) (lf 1130494775330652172) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443662549) (lf 7969930263337716285448) (lf 16443662549) (lf 16443662549))) (node (node (lf 101715094462613) (lf 12886237248) (lf 101715094462613) (lf 101715094462613)) (node (lf 417835) (lf 112162400469046) (lf 417835) (lf 417835)) (node (lf 1810587) (lf 1130494776001740822) (lf 1810587) (lf 1810587)) (node (lf 114852675792889672121417788) (lf 6125057700878335901710) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 92918464454791) (lf 3211559) (lf 8707800033984021921814) (lf 92918464454791)) (node (lf 8486322024707362447522) (lf 138548129792016) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15302492292) (lf 9298023798844391161900) (lf 15302492292) (lf 15302492292)) (node (lf 7047258149) (lf 1130538758749208632) (lf 7047258149) (lf 7047258149))) (node (node (lf 9346855575561) (lf 3539279) (lf 1108013059601662000) (lf 9346855575561)) (node (lf 131404458746023) (lf 774702703623634968) (lf 131404458746023) (lf 131404458746023)) (node (lf 1712209) (lf 9371954912317672259668) (lf 1712209) (lf 1712209)) (node (lf 139104127639725) (lf 630578717843881992) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 6641530511650192507012) (lf 3359103) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717107957927) (lf 9298122869240100470812) (lf 101717107957927) (lf 101717107957927)) (node (lf 122609976533143) (lf 1098963530625744908) (lf 122609976533143) (lf 122609976533143)) (node (lf 69826975031351) (lf 6124958620587021942796) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 237595) (lf 783720897659125804) (lf 237595) (lf 237595)) (node (lf 1400987) (lf 16912449608) (lf 1400987) (lf 1400987)) (node (lf 6241820749) (lf 1130538756467507222) (lf 6241820749) (lf 6241820749)) (node (lf 1148555360443678910) (lf 972855590743572494) (lf 1148555360443678910) (lf 1148555360443678910)))))))
set_option maxRecDepth 524288 in
private def p37016 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b860de8076a5bf0ddc96552dd91a6252436552db8046007c7cd52d9838a4b5e2b08b20a5ab1aac2b2848ea5a74a74023894700ee4b464968832a59f079402b809087331afc02d8496872f0e5c1f88398a59b00ac0949290832b01240ca5229846648a2965c235257d4b26400872aa58f08d41758263109303ac440896310914b16007800b034d4b0e00581a8a58308d4131925700ed4afe351804f04c94af611a813f03720db413292bb832e4ae644192b792a2215a95ac29901250d9e030849486c70d9c1f48362a567182c316864aa36b019c8da52b182ea185c2ac52af8aea1242956c40f0812102c63841af8bba175c2258800835706bc00a81aaa5571e4490252a9828205fa953c019018e460a952c3ef07ce200a951c7c50c0a02c491086f105964a864bc888f92a6223a94fc2130282460a449c8dd11254a7635086cea5370a9c17d52998d32096a94bc5470be54a5656e8ad9073e2b6a949c141035145c617d87c722e149be8f583ac9ffb234c4a442458466009c16282449f5f05040c24f85a4de3ebc7c281191ff94a4604d80dea51f026c00d528182de4a02946c23925171b041425283879e0252329d2192505194632985d70ca14a264c588cf87ca2374467528786fa261445bc96b116d4a1634a84830c2e155c8b1528395ce086c5a452818c2e458a93fd27f250208b456e528195ce49fe114822717e1085e1008216a4fb0f3c23247eb8fd608b41148223158949ee93d822704422b0293dcadd04362cfa7d7c10d02023eba93cc09b01b949de102820101b949d6293874ea4e725bc4ac5271813603ca937c10f023604947c0526d84760aac00d526b86de0992934c44508c9499e23f800d097d49460119250a4cb11c4029848e92b721e44a8895aa4c70c8c2025261821e3c6a92fc3ed07fe0b6292ec03b0301496e11c86bd0ced4966132925781f220aa92ac1490ade14ba929c13701254946119849f008a0914927c07510eb21d44b7882ca49b258c451524b81f224fa924c96d113d491e03a924591be25b441552438956127469552418a6e48fe4bb890792d6241a91ec031090148ee33b87cf0e9617ca91cc03b090148de21c8462a46b103c3ed523392da237a918c23304891f6e3e287daa45f015c046522d8226048408f8faea45707240de81d5205136d66da8d17036a34526dac1c9037a36d2914c3390cfe00a41235227875221f44b688bc8eef1ddc3f4522582820602072c4b50bf2131a070c0e1001a0392911c7cd0c621e8440047738ee61d8c33b522188321bc43ef44cf8c5e486a264c4c90b8a133a90fc5f70b3a190a90ec7cb0c2a1da43f6521b8f9a111c40152198452088c56047eb8fd62b341108b1a8fd7086c1138b7088df18643f541898f961fa43f587470d1e19da0c1c183001e0622236c237005e1a5c1aa829304b1025623783e708d9024e04a800b0125485e01d847c9033006400a80f2902f002440c8816a42b1ba425f520f80ca483a909c7cd0f0e20042f0874ea42325fc497520f8b021afc24c520d8d1611ea905c239070a0a3c14152098cfe0912903c3bf0f81481622587fe8aa715d424b45458a8a154c2f952038d6e0a0a40fc69d0da1205645e88c1102a207c4af894524031e1432b86cea3ff0cac20251fd8c2613a28fdc7710f7d47e61918392a3ef00ec0c251f58076155c0c251f3a3ba22fa8f8c33d217d47be4b6893ea3db05040d648058f9a20128f5c94523d3254446051e7846e00f400d51e58a4a17ca271c69109c611ea8f1c69109c6120a8f0c96f10a136be6d88daf0be5477e34c803d08fd47764b78874a3b715dc24951d98d6a12528ebc577092d47560a184048147081405151d392a224728e8c6c3060d45ce00c81b091fb45cc47e51cf8d8612528e6c6c10505472e11c8284a39305040d351678c22459a8e3c42d042923de47b8981125d471625e80a2a38705ec0b7801a842b185c10a51c182e2006a8dfc6c3093146c610091b0a37b08e43618284a377108c235483f92c620fa8dcc42508d546be10091ae929f260447b485392a2214a458c963129d20a641488b0931b258c4c651b78f961faa8dac6c30505243e4c0890e904b209447e488b92ea222a48bc937122d208e4118912a367245c49b88b8a35308048d451b18c3646be2118216a35b10848ce51698c3645a28d4c61d23511ffe3e687fea357081407951a98862085a8d3c8ab12d625da8d2c2a9060d468e05286ef233945ae1e1916aa343035c10b519f847608f4202519d85520b7a8bec7c522f9466e02a808f001a03ca8c0c4372301217e4ba885e909b462c2314827904e21328ccc249084e0b62454c9751151465e18f8346a32b080410981f3014a01a409351938d7646460328494a31f0c8c8c6c2a9084e10128c5c97311ad46265a08adf179a461e214817322c546161108a74a307085c10984290309460618f837ca2ff0eec0fc517d8c121f728bdc17703f545e634a8480a2ef21cc07cc96d10f903de07b801301f145d64c5846311b720a446d489d9052227249dc815127619828b8d1710ff145ce4a98986a2e3261c44cc953113122564c08894a2df050400d516d8a4a15624b9c97512e525fe4c0897e87830f048b5c41f08c945a610080d922cf10b410b5165904e219210ac20102ea08528b1c2010429458637683ff0be5) (ReplayFast.packedGroup 6 0x426408681191fce49c47cd4083a17247640415357847246d29aac785127a221a582c797072d196e1cb81bf161d020e32d8f3b2172429c04182990f6e1eb43d990b7218242fc2af8743160a418c0f1935180620242582c6ab08e2014496a88e3125a259c3c2836906ee424411c92028107429c582808326a14d4e04a8b14a6a300c4658c6dd0121020e0d981e503ba42dc041909126a232c4860535180a64d3e2af92fd260132c681a90b721421e948618651217e0d8c31f833d1961020e0f290b7036611c411c82910d6e0a0c140838f0336068c86086ab0abe4bf4247804d1fce2ae4041930781da006a97ec8df12da246c98352d791a6247a582d0a720c601448508b050366071c0dc90b7206a1eac01690c101220a4498a9090960b418c85090a7160a42441b692fd161e0e5c3d5879725ae42da97ed0a106da1abc0288471195e42dc2b092fd091d2c1683190a704720a4435b828326a202440168b050f6242dc9a792d6960b40d485090bf06c60cf458253518d6e0a4411c828320c6429c657934f20c632bc85b85612142426422d809519994d3e3cb8588a38b1a2c23f848102d6006c15780c301da4712657d0a10f561ec42da81eb218242fc1b190350aca0cf4657534d839a40d29a5c1cd216d4d260e090b6a68f072c81a534583b242da97ad2f5091d4d0e30b8212a553297c554842304210f06850909908b62c5423283c108462b1c954820920694d06621885518914cfe13183192493492443e485588860e441f484648eaf25b442a465b8eae196a99ec36d04c94cee32c86570caa159496a83712667238c999878480f708d403d53358dbe1bd2996c13f032d4cae35a91d6a64719bc00d531f85ca03d298ac47106ee4b5497ed31725eb4bd447152ed820e3f9a922c68709cb00dc273847e89af139426b85f2a41715e42f945538d66154a3abc11f2131196e85c865b0ead1e0e0eb86818c7e169a32dc65b0cae195434090bb25fa43043c19091008a482c85087b7216e4bb486186b5263e20d44698969092e156c9968780a41701141b7826510fa25b4415807900ea076c9914783a5fa1e0c850828f24151e0e35b933525fa43043c190b703b64ce492280788f07011c35b823925fa430434090bb0cae1954987807521861e0c41a52fd8f5642dc3d690a103b601e434090bb25fa4244022932b21314bf63d590b70f5a42840ed8079106624b446190c30d6608e497e526b8f0e19da340c65b0cae195434090bf0f621e943d990b72182428486181db00f220d441988d3125a23944b48885114a4ce485393152122011493553158d6e125c2ad878506d24c548de5339808e4c02995c65b0caa20cc496888504c60bb499553378fe21e02905c7b7216e430411c86b70506482c1b4906312b24cd624a90a692b307143558958927b234c4b4466192de24f43305333925a259a998c23905054c964b6895e92b3011c2388561091e237c470896d12a220ac42b93248eb325643ac532580e6000c0cb4757a17247643ab531b8a624c6a98ac2e5262a426203dc6ad24d501e603c800100f54c861c382828eaf1d5c85c90a7008e4c9484882350d5e4c4c85b92ed0f5a42840ed8079106624b444282630e5a4c8485e532f83be47b2992d0a70eae42e411c86b7264a42843db920b051e1eb485b9063050643042c481c50aca4c22992c6b70472429c023932f216e076c03c8833125a230c86192fda5fa0da499283aaa65f1adc11c90a7008e4c3c3d587b100ea430c86090bf106a1aac3a1878391a625a4996878306d24bf2996c7f126571cb485e532988b60eaa993d0c3264b117484c5323a61e42da3abd0b923b21d5a990c2ed21314c7e35a8e0d1c1601e403a81c503a2007496d9063206a1a2c240847f092e14942aa84d7263b15fc2f9531b8a6a48e481a531985621012978c2350d5a0ddc1324757a17642e4853875725e14c5e11a86af04c94c0e35b920a8eaf011c9878075106624b4452883511a62394416896f12b211c498990910d6e1eac86092d520c6482c85087b1218642fc3a187d50eae1d64298832f067a40d40a081e12132061422e803326060c6a98ac45d06314c4e023930f00ea20cc4968885106a234c4728471046a1abc3d590c125aa0994831836906de4c4c0f390a0a61f0074010930ea6271abc238883511a62394988c48f0ab606aa987d0350a9e4c363458480a4b308d40e1836d24b201e2985c2eb04c54bc697887ad25d94bfe17280faa5db429c85b804721824c0446f896d10564bb2978d0a725fe42443578235216e011c23890a103b601e441a883311a624b4472898f110a4c04247826504c643042ad836905ca426417690bd25e21fbc861845d0c7e204297fd0b7214e08e435b92ff051e482c1419063070e15840e2858926130efc57c52ffa16e429c02390a103b601e441a88d311ca247c98090c126124bfc8315309a14e42dc2b093078b4e4c1631f90c2a6070b0c7cd530188e21aac2af848ea5ff1adc11c838f25fb1b7414152dda5ba221a97dc36d067a489c96552f980161a542a68480a5ef153c0c052f5925a2212979c67b0d9d4bc635c87a30ae719c4395456f8ae615bc2f952efa46624fa976c1d700f1162e17682628b1316242f0858aa5d7019c8e752e98a4a161a973c7470d2a19da972c6950a9a48f2971c067237d)) (q (ReplayFast.packedGroup 6 0x1d2579d0b71e764d9c85390a126e2418c9b98083094a2bca9b9c0831e76429c25286a126ce06cc9b481e1106a40d44698021023e25249698a8b25e619e409d84e521754dc60238083094a11c40e190b925aa43043d390bf0cfa4a749b7c947125a20cc340536d8cfa4a72990c6c126414dae3d486cd0cfa42fa9b4c1b30106129434053679e76020c363829f05461ebc3da83bd07a6430485f869f0cfa1b2c49f894712da24b446f883326664bac853533381061a7c23884a5008e123c96a855b20c6018c0d68141265740d40109327839201da98dc11f00e93ff641a8ffd0d9946467fe8834a173020c25288df0af325b441586808107020c85c86b50af24642662c13f0376065a2bcccc5009e15e485c87ad21821ab411a83770f6642fc3a187b7216e158c3c2896512a2220c132530b83d24c2a987d25700e1482e2be920aa57b20cc18b892d1149480e032932a8a87150c2f95191a322418a662d0b901061ad442890909963013c95e4a3d8c2615624a6c6b5117915e604190b90d6a15e445ec05b092915e64a690912142020c79d8a3d00ca418c1b681c30af24304022807b10fa25b445e9327075515e651e8017001642e404186b51c1a382c345848108fe184c65885790afa1e242f984bb0ced32c604192d7217128f604191d92171253685c808311871ad4428c0670929074e49688c2810742e485381d3007e020c79d805700b2015483190911fce08d4357885121421edc3d687b3216e430485f856106ee1d0c3c2896512a2220c13382eb213121460418f3b10a242dc4a6909890a3074c0418f3b00b2424402b906306da429c357803f21721eac3d890c1217e15943a1878512ca2544441935a8107074c01f800b214e020c85c84a3216e1edc3d587b10d164bd424090a1218242fc81a83630b7616b40e7833d10a22c1c848856500c6418a4a6c1d300b2424402b90632666429a428c1cf067a22fa36cc96f1299074e85380832172074c3db87ad216e430c86084a30abe3cec14c80310122078c1df90630b12194431f8cc5147a0ddc901909083a7429c42890b9010642dc2518f3b0062428484c81d30d6e1acc36c909121820244029836f00f606cc98d41d3a132020c85b90b90d16128c79d80310902428470591c52122014c3578cb12182157c1b7807b110e21f4469896d12d222f43c28743217e155c861903508ba074c1d54cb1a14242e404190b70d16128c79d803108fe120484c8e0b238a424499990630c261e9498781dd19614c3e84c90a12186117485f90b7206a15641b1833d0bc2192404a863f195547163458031090211fc11c829105020a0c048808f238a4c3c3de875f0cee1c7c37d873aa61f0e3c0fa4851a142429c85c87ab0f62214479d909921721ec485f90c30f5643049b3930f21214d9e22e87430d56014c1b7807b110e21f4469896d12d222f43c283a70756156c2b2833d0366418c9499034a61f42e48f8c29100621a2c91e85bb0121214685f90c32182428485c8047261e1a2c97a9035067a214484c48bf86de489c03d4851839e11741d688bf118225bc4a88851110620c403d80712122042408a82391fce47c47cd484592da21129b2d249062d4d8e07d936185ca0c5a9afc6af046a4c5c131836905ca069c9aec01901f54aee1bb856525764c5a99fc235267d4cce029836d038e4d6c98dc87d12da22f4994531383d64c2e0168090a5eb1a2c46251f1806e026c240801b0a62153409e91f102c12576443875b11a62572976c62f0c9d48e622d8318918b153c91c4783930223141f2465b90ae25444184083a172020c01f865b00ce019402d909120c63cec3c187b70f5a1ecc85b90c1217e07141bb86ad0ac61d0c3c2896911a6216c0cc478380ca016c03390911e76428401f80611fce418c0e1836d0f06426296bc6b509211e0e11a810905d601e492b825e8cb7020c01f90b9214e196c3c1805700b2418c84886af0f6e1eb43d990b7218242fc2b093010e860ddc9994caf888e11aa4acc54f24791e0e85c80830cb6429c79d87b70f5a42dc86190c12672157c46f896d12361e0a435c23526151a0608f80788cb7429c238803f21421a0402b805920c642441b686af12b2196c85b81c710d5196e84890a120c60db43d5865a92b3016484886af2142015c831836d08e200fc0d98caf216e21ae2b0848f11c2254442b81988d034284853803f1e7621ac4ac90b703b61a04848891f20c601747f38107214e1abc79d8471007e01e441a883311a624b44728885091e4c5c2ad83690355247e2b092ec8d03428479d90a712b200fc031805f20c63f9c08390a7216e158479d81db21861a0400181950c7e216c96b85a68d0315840ed8073106a234c48f868092b32564031805d21224bd47f34959a14211c401f90630f561ec486090bf0d5615941b892d50e864cca435cf3b2142429c0d9895900c601748488fe725ea42dc86181070c7e117c03c882f12c621ac11852f5820e4c4a976c47125e925668318f3b2142429c4ac81f90366428401f930f25da424403b925726b54bb602f92ec92b3418c0d9935d216e1a2c98d90bf0f4a43041b88958a637158498d85a5123a25444188078a6bb00fc83181b308e24c3c9ae8072a5eb1abc97a935aa6bb20d446988e525aa1eac860535b86da4c5a9acc1eb005a0232041c08301fa) (q (ReplayFast.packedGroup 6 0x16a4850895920c6020c35084710942158424788e3125a251c11c881f253a42f499d86bd24b243024acd0b7214e05044ac88e3125a251c04184a10d424a749b692f3103e19e485f90bb217a155c37191f70ec2496a4acc49700b2020c25086a108e2123c980855b21821d661c781ac850b16a4853849703d6020c2a79217247a19a434888a320c642ec33192e5217e1e0435082852122256485087af218643043ea856506ee1d0c42d8785027a25848fb896f065e1d624acc0830d42153c90b8497247a19a43318691050a42440f588a320c61e0496e8f3a914700b402b891d01190a163c0849703d600b404180590122023414680fd214242643658943128a258c4a888a3118248e4172828506d20eac22e90c2923b0504912801b01a2186c48dc4bd09d11e0624b867912b116a68538781123640d485c90c10f52430c85f85350106128435086d1128a254448e863f0b5142e604184a1269d1e0624b90b70106429c97290bf12361e0484890350d4242e442b9063027e480442dc7430aca0ddc42d50b9810642dc853891b0f02424481a86a12172418c09f92bb240142e624b803103de015c04684972132020c97290bf0cfa00c40f78235206a1b1c70583cf21861b2c49f896d10fa098c1758fe702523e6c2308209158a1cfc9a191e30425215e01892ce8f03246c81a8083214e1a8424b8059051a4b6486090b9216e12842af930111c623844968951128e259c42b828306d20e1466290628507125c146805925b2430411c808305061af485e90c30fe21b2432b8780a173125c48d8c3b851a01640f7935095f719f4364491ba14e49bc04190a1216e128481a891b15f642fc1b1833d1875246e48d84970106428485b84a1206a022457d90bf06c64db419e8535128a2a7c4a888c1123a0eb411685a895f7125c04186a1216e12840188695090214c485c84e521762bec97950b9a16e40d47058f9b2686082486186510c7e2dda57dc083094225144a8891d2171246e85b891b2186194431f8afa9237020c48d86c7053942e698285a89237020c25086a108e2246c49ed0630ac2123c471892d128e42e248dd0351236430404184a10d4211c41c790b9127e25b446f93109237020c25084970abe4c0446f896d123616942988535217e1a5491e485b832e1e1449e885aa4df40d4850849725ca42fc19e80832142125c85392e5217e19f435090992186117493786caa497492c3675333801a03d28e6c239071e4732994c45b26430254624530988b64d4a954d0351c163e6c104811925514a9e30d92a6a5b308e499052af8d7e4aba94bc7850cae1b2a947c931120b25d44824af388e22bca945c555252d496604186cf25e619f485d90bf25ce1b8c40f90bc8af31a7c2bc52018f5e43028fac23504c93cee11a86a32679257e07f80748b03018c11c838f2515125e24b90988af325244b49200892f3cec4af84970ab615e485391f520c616040eb808321821a7c256925911a620d43405259a6e6020a8fac083095a07143408083095a20d446989492172195436950b98da2020a577c04313f2196c6624579810612b423886a1008e123c0eb90b8892f020c79d895f095a2bbc24b925926d215e483191b521221a8c947888710fa234c4b68949105627e481a81df02821b3c33e90bf06ae47d28dac239266515e69b48083095a07148da9091251e15e443e528f81061a8c9bc9377093146d611c91b5070e43042b19308a4b32bbc04186c725c60a7a4fcc02103a201da419c95111824ca224bc95f1e7642840ed80830d8e0a8c57784ad18b24964831806513f2125c81a86c3004242440228832a4b3020c25685630086430435f849700ce01848488fe70d46042492c4aef81063cec4af84ad0d8e429c350804715de4b6414f8c590abe430494790350042074403b883511a64d9a947c083095a31642af90c10ac2418c1c4928f03554b6602380830d4212b496c90350042074403b90b9106a4c0446990c126cf25249b552d9810612b494792d920c6018c1c291eca51f011c04186a108e212b40d981df2172418c579c561091d2bbe79d90a7008e020c350895f0d8e12b485082a303b631642b0906313f240d4010937493f33cec041895f095a27e40a0811f151604e409d805d00664a3a4afcf3b010642dc9b38af315de1ebc3da9369218242fc34f867d0e861b2c49f896d10fa257c9bc9377092e156c2bb878520c60da41bb935721214dde36186bb212242f42c5c2350b152bbe57990b726ce3cec85093770aea15dc2da90c120c6070c1b88aef25d62c129bbd0a11e76075457990b726f640d49bf93772703019424b537f81061b1c9bf5377a142020c363906326ee125c9bfc6bb0e7920ce0418077106a20cc469892d1292221440f9379217a4df635d8496a6f72bcc85b854f007612043318490a6f3020c033806121224cac7f353778106019c97c909125f642fa9b4c04526d208e484849138baa244c4b58924a6d30114021909120c64cce1c291b4a6571a8c4354af3a16e3cec04190a7094a011c57987b5217e4db44a3892d10664cac02384710f5e430404184a50f6a42fc9b6893f12da237c96a90630d42123c2ad8947125a20cc9b4887d0282153c01d818507664ccc0d6909100ba21ac7f3537580ee20d4469937392921b42579cf3b214207545795371822a) (ReplayFast.packedGroup 6 0x22ee46e88ba90cf2374433484f91ba213a465c9371195026649b8098921724dc49a48f3926e242a469c93711e521c64698870906b234c41a4821925a2082471c92d11c521be496886e908724b4421481d92a62072478c95311e123a64a988e8915725ac45548c992ea232241bc975106d23b64ba88ec919b260446648b3930222ca491c95112c921b64a8886c883b258c20e490192c6240241ec96f1079204e4b688128e8b25543a246e192961b822eac92b0ba9248649285d491a3249c2ea48cd92421752465c9290ba9232649185d4883b234420e43e5919a0f92463c8c907c920e646583e4906f231c1f240999072026240ec8370131002640e80089037206c004481390260022410c821001140d610093429fcf1aec2484f9b8b564aca706c1ef2569382e0299316998b128c99c4c59846e4a624b4c7cf24e909163418244927b18bc952446f8f9611ba443c06523b5216603291d68e9f08048b3414b8406052a159c7cf0e9d08ee11d82b28ffb1f343fe48018f9a2002401c7cd10050a0611c828084ff08e413f421184020842109c20104250866100821884b708dc12d4259846e096212bc23704ad09f611c827c8ddb1f4437647e98f961fa23f3c7cb0fcd1f963e587e4865b08f41964255846e09523f6c7cb0fd9205620d917c89ab018c8e6448d80c64c0a1e0c44b24450e3e03391bc871b01340298fde85c7137c23f428387f20fcc1c940838106123424b888700ae4d42050c26901ed020e24b82e3214e0a0c0299091051a12340268fe7110e015c49e80850252216404191c91f36125c17190a70506014c848828d214212344438e0b206a072c10483c1158e0f9c1084083892e0b8c853828300a64244146893d010a216484c90a1009a3f9c22d81291f3613542ad8887091a020c35080571c1638341b4838f071a069413490c1078203ec40a81d9039602841d390b7206a15bc197854b0309216617190a70506125c2468053212208e444380570106128485b88590a9e11f491e8691123924f624b848d110e015c460c03101191356246888703560b8c8538283009a3f9c24b896902523e6c04280532122426414690a1110e123422d808306d20e3426a90b7127a31641e0929d0396251481a8951028223042a790b898b30b8c853848b050525a617190a70506014c8488497110e12340268fe700ae0234006800f01ea09a40d64859a06a0b8c85081cb24dd15fe292858289ab221c17190a70506014c848838f21820e14850848d010612842af81d91641123624b808305c6429c14180532122221c0f290b7094200c411c804d1fce015c26a8089091a06740d1801b01da09f226ac4d5213112362468c5889ab125c44381e32142116c04182e3214e079485b84a103ba0a0c0268fe700ae49c495442e3892e221c02b8493092a15ec2bf86630d76125c04186c71c163834018923d08fe184c2f984d50e71099614691b483a71a8c11a924b04c9066622d81990756074c42c42dd85ba0fac1714967829a07d2443d06312ce221c24b805900a2473c853496792ce221e8318887212125260278235198a4ae495f4887892e013c141805b110e0ddc86086bf0929221e0278283217e42dc85d849700b6020c35192cb110e234c4a48969092a020c35f9297218142fe24b804f0506020c35185a921820ddc85f50bba176125a85fc93d217b4b7496550bb8ab6158c1cc90c092cf125c3ac828292c3043453448df88ba0eac8f586d290fb016c432c6bb09291d6602d91ce8b5315d41cc428385061d6485b934d092e21948318083050606cc705802d028216a433c867d0cf642fc85d85570302120c8f184e7230516a643290630282125c02b8083214e1d6485b84a10b520a0c0d986578d42195c8f7929c90cb1d6485b81c105051d6684c87590f5e430424b8083214e24f42d48235050606cc35086cb127e25b443e92df04c6418c175805726be3f9a272c69109c91e06224918e8eb30a0c8509347092e00c485081b30a9e120423e86690d22228c85e45a9850606cc04190a7092e424411c80590b52128485b803101220a348509347092e06cc018808d0a9e120423e8691123a42f2364c86507ca24dc46645a9a1220a0c4b390350eb216a424b805903664d244b090628b5316a4471892d128e020c85386a10f021b223acc28321424d1485090350f02125c02c82830366020c85386a108e24a7449f896d11be123c2ad90c30eb24302861c083214e1a842388781253a24fc4b688df091e156c24b8059050606cc96a929320c51d663ac90bd837e418a3acc1410eb142e61d3832f0309259e84882830106429c35089670b52238c49689472696020c49e86c88b53125c2d490c1050606cc04190a70d4211c424792d50ab6418c1c281aa92cf0a0c0e590a0927b125c041867d25ca42fa2d4c059051a4b62142c8d3110d0a0e24b85a905060a1485b90a703ba418c2b0808309421a8423892fd091d0a0e04190a7050a42dc25086a108e20a0c49e49598bb2160a141d0a7050a42dc04184a10506125c2d486a100ae050432b896d127e1b4232bc23508e221f446f8265091e0da42ad81ac8507125c84880590106429c14290b709421a844ac828d25b243042af930111c624b44a389670d92125c146805925b2430432b878506d20a0a4b0c385239125668538285216e)))) (q (q (ReplayFast.packedGroup 6 0x32b48b0845b021e06fc0249037211e08c41b682eb10d203e412f4009801233340f78f7d206602247f193291fc1418e7f18fe108b63f747ef836d268140ce66681ef1efa3f8c00480831fc2418c8c04f7d80123df40414ff38846458a7bec10f14ea02245c94ccd8bd233347f2838d1fba3fa42b08009010618f43288cee9a034bbc3684ccd8bd200246668089010613bc041865123413336041810f14e91e9604f80dc80130024015838d01061e947ee8d0123d63f94345849b199a1202680c1b300b626048df91e31fd63f7c0f581ef25ca3f6c7f192fb1fdd32b684d849b212d316e1488059011d1e9600484e50056020c2f48c5b03d607a48488e09021e1a2c240847f02d61304656807d01861e94675c239003532b6041810f1fe5316e004802b195a316c3458cc18b76120262dccad25ca020c2f481ef06c6429462d849d206642c419e85070b7a2f52656c5e900121394015838d010607d4848886d0d16120423f86130a0e13bc85490ad0f661eb485887e5216a194447087d51a012dde30d821296cb1b4c04148e18ac2158c85946d389de4182004c03100121b4c7be88e103d607bc9728fdb1fc63fbc1b18209067a2d9481a82130c3611f2470c38d0da600240418fe911c23fac7f4838d1fba1ba47f285610106430c09b8ab891c33f740d98b771fca01442b086a1091e23848e9863d0b4d2dde7ee805b073246fc7f88fdf06ee158c66083bf072d1b4e0048031010617a45bb81eb03de4b9427783631f32427c81990b1237a429c19e82130c3632b2368c6d30caa1b425bbc5e90012020c83281e916ee43142778b411f3208248194b778106002401884ef1f3240dc5bb91bd0426186c6755067827e009404b881696ef3e6481b903304122dda832c083218617a40048137010613bc8c1909ea06f18f48544f9d8aae45e22f4c05b09250026018808300121a2c24085e90dd23f9424d8ccd8b763fa2374c05b130117a601880090d1612042dd8ccd00b2016c00b803100121a2c240847f0c2613040418f9d020a40dc358872d09d217a437486770ebe15640f487a51c1140de85780829f3b3e6424d8f9c999b0024018868b090216ec0188ccd0112020c8618ff38106141c3288a7c9c13427c24d90a290db419424d906080130e34041886d00b6016400491ea999b04dc0474c5b89de42aa591c4bd014526367038e090be52046833849d20c1002684881ef214a07ac0d9881108e2127402690671f3e425481b836d027e025c012823503264adc004486d81064304018808310da124c7f2486d8366430c24990911f3242740f581ef012e46f481990a5004a082422d80b910da08ba408c1b320c2424485590a5211e07ac972903325f642c21c6c03100ae020c62d8493071a204414c9224871b015c2498c5b01060e34408d23901210e3602b808318b6124c9109239011a04dc1c6828d24490e362498083053a4964277838d1fc23fac7ef86a11646463c3d787b5079e1b447f88fef1fe6250c33e8461131a074c666877f1021463e3208ff29647020c7f48b23039a4a4c8c74b2381063fa431e8651164549668558fe5211e425c351920101f224fc366867b09ca42b291cc1e3244b3f8c911c4ef213d488602b849318b6020c84881e5011a429414680fd0106124c84e91eb09de42ac84786a300960bac904d33f08c242d2900c04b265547be3518262a14b429424e909ea3d73fac24e8fe4a13b425c24e909ca3c73fa42538feaa38b0c64924825e8e8f1f0c3a387c0a37b130426190ad22cf1a4423f5093856619da62dc0570926459c9679093010619448d084ef18b63fa28d0d0a918b718f462d50a7873a0d8c8198f99214e42c2849c08f01fa0e7404190910d1611fc260813709ca030c3d282390d6e006c10191c48f4b42443d2838d0936426c7f490b921251e9684b908f1fca42b422d82eb00964cfc18c865d0caa1ab445090b30db21e9437990b50faa42c28b3c05709260e740419167237a4684249909708b60e749a981cb252640ca8ebc0bf0035473622d81d926a546f6831839d0112460c27791811fc1459e8b382910106430402b8493212207941ce909708b64b94858929320660d8c0e5833d012a2c0a8d0d293231e072c27793091fc1463e2778fdaa3070e7484b918188b645f604a8aa8a2cf0e7436e829ca2c3126c2778fe890db21b442050c58c22084a857cfed215d430e087811b1ef93fb627784ed1fd9430624e84ef1fd542be7f284f1215d424684890a9093a431285fc5e10ab142ee472828504c542e6357845b05d64cfa85bc6bd0501429e104833d16c9428633d86caa133214c0045091894e126c8555063821e04947f049818d6a12620ccc0490331228e0ee88a292eb012c963496f808a4b024b6c4a525a525ae100929e92cb08048c149638d461b4245fc045117d247e029891e92ab106495149538fa245824a8c4a126d9252e020932a926f0114435493580a64c52496c47125a924ae029935a925308cc90449278f8a48823bbc7cb0eed039628180e4924b186c8d047e18f8a1f82121c233048509061198240848f08cc123420d83fe083246ec39f2301099e11a826684bf08d412f448f88e2123a131c23504c5098611a82608feb1f1c3fa47fb8f8e1fea3fbc7c70fed1fce3e387f28fbb1f143ee47df8f8a1f7a3fcc7c70ff1) (ReplayFast.packedGroup 6 0x4fc10480b71076210c409887b0cb248c20cac28d0121022e0189151032a1ba4899808b0eb2455486680572202071c24d808d228a0774345848120ae0b8c7ea82dd206a0af408c8c5b841229620e3d151032a1ba4899808b0eb2455486680572202071c32a86790d0a45748548f9d011a316c24090570366438c298802900a6426c120887310f203e4429886b02ca40941048fe301363f5284dc2bd1faa0b8c8a284ef24e240920e3c75922aa433484d90cd22020cbc91781b303ba078c82b91150052116c0e38246a15747a41d650a583ba078c852509ba2021a2c8548a9f024a046484d9144a153015c819808d05320774852d1150672415a3acd0cd00ae1a84250867f00621d6488a86cf1282477491490a88eb3078c917408b8dd244cc0ca9151005e42948aa8759222a0a4c0454759805e015c3ac90a9a0ae429e0ee808c8eb300bc1ce84a12202053434c848108b61d648a282e31faa40d4104811914bd4296017819500ae0a5c04746e9806206548a880570dd2427e8ec91548dd3440402b808d03c6445422d808f0dd23bb477486c7053a1a648ef84810c261d648a284d10bd215ec98e4759894e04948be46e980ae473a0e3d1f3075906ee02582eb0d464cfa0cac6e92266016c0ca869b092906661698254832b1ba489981950ab617a20cac6e92266016c84681c7204a01240dd8fd5005644043ac90e305d6098c44192b7011a06cc0ca81b3220207a488a836d03311d66374875922653cee26f91448dd342340e39025009206ec7ea802b22a2158479d90e300b2316c047915505121a8425090cd091e19fc3744f3b8ac20124015910105d61abc84f91551e762394142886a832b065482b4f3b9e76428e8a2868b05c5427e35784a12176123a0e3c1bb038e3f5284cc49522653cee2b0849b091d2a4614890e2838f015493841bba11a454488081bb204a466c548829305120a5c88a90e322aa013c79d836d110647a422d81c6952329148cd8055014a440486682dd004e0af4018808d15220f4c88a4a91836600c4866910115223e748ae845b06760eb48f9824095230e748669057027e0ce4548824106c621e434a8853090214c40b04a45823244024d4c6b70d1a4cc414082590f02095a40dc69904b106ee8808103014a42348a8881b1352162402d808d005e00b486682dd20ae0af40dd8a44935329d4521859b14f5206e88081031036415c0f4911508b60254539496787e60b7a3fad2890fe9206e0d991010206025c8468049014a04fc0128967041226a486682dd04660af44cb80b7107e206a4d4d08d027e4544149802f08da023c8ae805b0a6a44cc2c4815d08e215844d49098a13b1a6412b408b80ae078c045509b85c63f527f8cff11e76015c846509790ca456a84ac4f522654246253849b22aa423e4a69132a0cb091c0138fd4a0c713bc812506189de451282fc4ef226541768ee905b92821b2a7f8c031011a06cc972935903ca3fc281bc85310f140ce018808e988b0e741cb836d18893fc6846905725f645727f7c1730852186c8b14feb8cfe1b3a7f4c82d1056477407c82472462098c8fa8411066a0a9c21e8837116a0df27f2c04513f108c607c8fe31c1600641184fe38d5e014c7f0c0f9263e098a590c70d0e712bce18086bd2395152e18090b6838f071c1d545438a96150a0c9c13f0372064a373c05115e50ede1db846485a30b443738b209fbf223c41c4a4d8ac229327eec14123ed3f6e191835c9efb0ac433b4e098ac61e12666c557090532b63758b21813a08ea0cac13f032929360e38a4c961f183c3f24869809e3cea42ac3bd03551ba6919893f25391b4e37192e6871b251c368423186d206b2004c38d001208c437480590da63f74656828d1fc23f8c0df93088da71ba402c800926a2020c1c6800904621ba43698059237e0a347be8ccd213d1b4e02c91bf0da51ba61188009071a21a43748e091fca21547ee9063161e3f6c5904b0f8aca1eb47f8485585323f7c7ee8fe306da3f840df845b161e215458a4fdb83821edc7f44f7d89de020a704c00901060e341188869172613bc14c86e9213e4184666c1bf15bd21a61188b9310d23f7c14e838d1fba08c400485e91fca24d47f88e0903823332704cfdd126a3fc45908561199b1ebc7f44b078a9e1202434c5e90462020c08784ef2156423c92c90970d463e64408c09712e90e661158bfc84630024041881104623f7c02c91bf23d600c4148809084630e344088fdd0462020c1cc87b71022020c0048231071a3f741cc86e925ea3f6c9728fef1fca3f8c1b181b9067a121c5834399a3d63fac1cc86a325ca3fc47f783770cfa42f2408c009102221a402c8291195b0244015925290d3204402c80090062023409b84e50e7d204640882310f6e21a25b2c03111c31a2c23f48698bd2020c91188e10bd200241c6886916c9238640882990bd20e34041810f11c20124277909f211e425c1b682eb08b64712470c10f20c2417c82d905d009a42e2436c5e30c9d21a60df8ad2902317a40418869071a204484e804905d621b408884ef241121b635186af215521a6847849d212908c6004808310d208c48f18fe90dd2126c7f24869806201648df809105224242118c0090462020c1c685e9212221b42778083215240dc0e087ad0ca22384594423181060e342f48e0910da)) (q (ReplayFast.packedGroup 6 0x433426f847d01be153c15a9057005224a22b7c0490056022c0e3911503de099404640498092071c88a828d21c644042b7908d009e0a648aa86a3052643347ea8027057a24a443980f910d6409402a826305da456c17291dd12823fc404581ef10ca44cc4ba9145025a4ccc0464975893a1b32024cfd50116071c88a81ef22023f848a2809301fa04b481280970092016c02c913321c61abc4ba40499fc2451404581c7222a07bc049812d204a03f42b7908d1faa4404985809120ae00bc02490cc9fc3022c0e3911503de4d4402d805520c644ca2b7cfd50116215c0e39115011644041498299051a43348aa90e30cfe0af43518a9110e621dc8ee80f9249a250490090250ade451408e86cd062e1274176913322b61ba62bb8fe68adf022c0968fe1110e44ca28ac1e5245d071e0e390e30a2a45542b786af211d15be374856e9523009c15e92308dd3022c33c86e9219a1a147f146e98a2a455488081c721c6022c0178297213e0964846832f06da1ba454888828adf14548aa9101038e438c832908d06da1ba443f888323ba47a484b90cd005e0a5c3468259065e15bc8af50978a2a455404592e525ea457482b833d212d419628a91552202071c871808b240644cc0299065204a21ac43f91dd2135427e0178297259d426e28a915501164b9497a885722ba415c14b833d219a425e0148246a0cb14548aa808b22024b9497a906508b6457482b8879067a072c8554fe180a6015c04581e522020234006801d005e00ac8668fd5057a48c47f08872a0cb015c04581e50a2a455401892e525ea215c046915d20ae0a5c094833d20ca4332374c04f06da47d228ad101038e438c04586a30a2a44cc02d8ff10d9624fc07c86e9009e4234848c5770bd13fc6045867d1fc51ba6351826305da425a28ac1c721c61a8c045805325ca457433e8515093a451437492dd1fe11ba688080fd0dd1145604592e522ba19f40e390e300a61a8c88086cf03a624fc1b680f9211a480413181e500ae195c81282e526b9071e04581c70512433428a833b1fc74b948ae4c878a762dd648389208a2b2dd48aa81c70512433433f8059190e145482b4c87838e0a248668b7522aa19fc02c922923ba250461986cb0d424262619c69b0d95071e0e3805901164c4c82b8c87006230cc04886630b7648f2643c33d06724574866802f18731a5c12c4c3380b24cc414084492202071c1ce808b00624b3c1ca83e908b6119461c4b7580b247c40454a91a2be47a42b7c45d074d071e04592e5065e01641ce915d038e43341b186850a2b14548e791328a2b016404590cd22021454148915526b207ac0168eed1dd2153c23e8a91093a4514097851909a2136c7ea82dd0b7e15bc15e908d037e2b52548d29d12824774123802704ca3f5228ad3130115071e02c808b005e0a2404885bb0d3248f20aec5d70b0d022e28a815d00b6071c866802f01160964480c6630929022e880815d00b62a4428a81c7219a00bc480808b092a1b0c35d90e322b61ce4176812f18662dd4331825696eb109c8ce4a91929a0572480c15d00b6427c0ae805b0a2a071c866802f0122022c8a884a7228a1a64240812f04b2095c0bb84270bd20b7c29283f924da228e0ce814a8a2b071c866808b01fa4544880828905260a5c871911522aa145425391450dd304b4812845b03751456880815d00b6022c0e390cd052e455414490e30da224fc07c9201204a04b4432873882bb071c866808b22a2440489986e922aa128428a815d01120a4c8e691148a2b44cc0458265825204bc830902482bb14540e390cd005e099412c84270a2a467416f8fd522a244cc374915509421a840e390cd005e022c07e910104a6240487188a3204a0154096926d02ba4512480c3f307f2016413e809107620e540cd926c91470bac61946e9a266071c866808b22a21ba424d91450a36477a374c1c7219a145414b802f0d1a0964213808b22021ba481280550252024416f83f322d6228c88a845b1891228e7ea8515084e44cc0e390cd22a20d4c0f19057042242342c482090ac22dd2374cee91dda071c86686e921c6145414b802f0d1a0964213808b22020bac82f9145025e4674619484380ae078c04846e9852e00bc02c89a88cb31a3412b4515a266071c866808b22a2440428a808905260a5c88a915503b2116c25093528a2b071c866802f04ae09960e3869921990576368813d0c7a250449f894323c248cc48086e70a2a423426081410906415c29881cd041200940ae41c7a2a2022c0e3812d228a04a411f82dd22023f5415e82652266126c31e805500621ba45028c89211a309c0448659039a415c9498f9b114611f2132c05510ca476439c41c7811603f48809025038e423402b8c87228a04bc7ea8027057a210c89991d922aa24a4439887701f24934900831b21c6116c1324843a04a022c6439145025e3f5404b9101057a009c0e3908d00ae00c407e9151009a3f8c8aa8b65098202ec41d884301f221ec91882410caa42944358a9101213f8e33f8929094247744a0929c990f071c846902500ae13bc2789097226509961329114838f40940e3914509de44cc02d875989e2425a374c18b22a244cc2c485610936321a32cd14521222bfa0e3c23f01164544880812f1faa0b7415e81c115aa02245c44049812e0af401380490466) (q (ReplayFast.packedGroup 6 0x3de4252801f012e1a9c41692d1107a251c05d86cd098219e423f50af84aa095c1a88665047610127fec6eb04752146252885122650e36968838c92bf3ff4353c01f0082257a000c6a70001152614391b48003456c846854900023f540248f7923c600fc0228113008e438c03c9133215e47c62bb91bea3c715240248f7900023f5400f811300e9456e2a480491ef200047ea801f00864b84353c54922b61a9c8f19154a11f00f42405037803e1a7408b8a459ffa01d22a4c6a722aa423c8468a45219a19fc2a44a4580923de4847908d008600047ea86a722aa12ac8a284a5226612b48a88a45003e3bb4774869923be00f426884db090215c42a79057036e01c4249882b01f240da847c6a722aa01247bc84a5226612b444391508a9300047ea80491ef2291400f80430a9206f4038454980923de43539155095a45442529133095645140008fd5003e3bb4774882d1056477407c8247206e423c2a4857109a21254331866b24cd152626d854908f6485c34a90570682457281bc6a722aa456c0338061206d423e0248f790d4e45542528493226540de8719095204915c62b8856d0be50006353915500923de400084ab094a12b48a2913322a200dc26f917d23be11f433c86630d2a4334298854f10b245740119057211a0d040db813f033340dc1234001a2b61a9c8aa869d00923de400090cd0cfe0664880936f0d99099609091448333066489980491ef2075c0de9151110e4232000c00100923de4847902500820994083807484cb423c812915b0d4e455434e92d1128e1b3433c917d04c9423e0cc913300c2423c93851eb809207247bc508fa11e415c8ad86a722aa01247bc80fd039201e48f1d2d1128e207a8e2c2872229423e01a823700020664899915b0d4e455434e80491ef24714812809b00c2006c0a0908d0086478c03a92d1128e47ac366867d211e45728f5c19922664714812806124e1478e0248f79239b047c88051c5806a000488080491ef201048ad86a722aa1a74177810900ea20bc968924d128e0c5c36682b50cfa31641ad915ca12b0bdc8f74001a12a066489980491ef2008c866869922fa45148ad84f1204a026c03080f505ca00048ad86a7103e45528d0c2cf0809000600086a722aa24fc07c91ef239e438a84ad15b0d4e45540cc913300923de401190cd0d3245f48a2802120ae007434e80fd211e457433e86cd09e2251c81292d10136018403c91e7037a4252847c6990aae0d6c24180d304b506668ad819909ea13b4812812b2289066601b915b033201247bc908f228a46840248f79008e1a9c8aa908f228a471482b81c900ee20b48ee84df24f24a4415a842d1252458c86686170d32120a8e2cf9d00923de43539155211e457433e91c522a2075c4b651c5a28a137c8dec54f242d468601190cd216f1a648be50a38aae45444a8915c8d4f01247bc9101023e1a9a41dc68b22f91a9e41d910122b601247bc8eed1dd2428c89980470d4e15bc2518fd522a2007c97a9057231e20b441591dd01f2162c871805f1352433415e8a9104821a1419c90b6a31f4bd482b80491ef23f5400f9183839201c2353d15b214644cc35380491ef2011c880868b2306438c17684ed04c6451444292d122fa01d400f8fd4a307456c851913300923de4023883b1dda3ba402f89a9230613b48a249a9807a26a28c1c68b22fa3f5488080491ef243340118075105a477416e82bd152209046138685051e457488a833920ae460601d8f9ca2fb00dc17150bd80923de425492f522a1428e858883aa12b05048465063a19a26a614589a89187065c2ad84988b171aa42c5483ba202456c0248f79204a230c85e911522c201247bc9101021201048ad882b107601d403890a31faa025c8be905720c642528bed0a31faa4584345803b218611fc86684c1057a02ea851c0491ef215bc899906320ae00cc97a91510952428a8b0c0491ef200740118021219a415c861c2950d1a0d4c12c50bd80923de4880810922b6430c7ea90bd003a008c01090cd20ae1a3497a915103b64584415807909520b8c8a2516180923de4461c0f922c213d487188c3226545863548936a1730cec85c50c380923de400f90bca18301247bc807103b6073c8a892f520ad42f60248f7922020424020915b09ea42f4899908d23b2070c033807121c620ac35480f9126d42f627a9133217701948ec509b8d52007c07f909aa1731a1412350b7a2ba1ecc88a50b589761bb2858c6b506cd0ea68f983a8a06f40dc0b050af83ae45422b7c0370add42ae02481d51ef142a60248f79093e12a48999151006e1a2c24080672151310e12e9115211a0e5c1b68c42a15316b44c050a58d0a419284fc6a9008a042c84dc2f7212f01d492b8262a11f13b48ad50658f664572831c0491ef206dc0e8908d240645427f8c1d11fc71edc8a84fe180923de40e181b7222a0d4c82b47598d860a022b7c0491ef2127c851426589e245120e3c049037a3de20ccc4f52049022e1a8819880930124015808b038e44540f782652266016c046812f025245143ac902484cb0124015808b038e44540f782650d421abc8aa90e30532016404842658092022c0e391150ade45541328e0c8adf0124015808b038e44540f791011fe215bc009805900aa438c812920110fe03e48ee893f12ea451409780930526) (ReplayFast.packedGroup 6 0x69a4a5c1c722aa1a344d4481b8a9601247bc881b20ae00840e391550002022c0b090e30d5e011449bc1b700ee20ac91986e71fc505262a5881b038e455434680010d62022c17a82371dda3ba4007825906960d541a88149029614a424041498032052415986770dd6101418180fa8a9701247bc881b20ae0084000808b02c2438c35782f5222a073c4b782e526ba0004045816121c61abc0248f79008a206c82b8021222a073c03b882b2466123c2ad80f91c160da42a581c722aa0bd40d681fb0d1a00f4660481b838e455400082f500923de4045816121c6011401c90c3222a152c0a0881b105642ac49b807690370504000808b02c2438c35780491ef2011407c92331c16123c1b4855b0361071e4a581c720ae00e41a9881a838f252c0e380491ef2008457c835522ba19f44b64af98d3226a601e82589297071c000808b02c2438c35782f500923de4022854b1296415c010807712de20ac17280f92466382c24783690ab645cc07d808a92970bd404580491ef226a40a0915d0cfa25b449bc01f1faa026c8f341c780923de40e3865783aa44520e3c0491ef2071c1a981c920ad071e0d981c7211a195c32fd1eb20ad195e17a80491ef20004045816121c6011401c814104b219e432b42f580923de4045806122660bd48aa84a5172516960248f7925a201dc00f90b71fa9152e000808b02c2310c87142f58002022c0b090e300c244cc02e908d00161a3412c832f1fc20bd488a854792560db491342f580161a34045805d211a09647f0808b00ba01843db83cb15f1058602f854a8173108c232408b82c2022c87180491ef240940208ee71dd602e47ea854722a24bd42a791550b4a433401182f50cbe01d42558f3b242d0bd633f80230d460104416882b23ba03e44948247129647bc8fa831f08220bc417a88898f06222416545a582c200ec2a391510d322c1a2a3c0b91faa058481280491ef216948aa883b228a042c85e85468b4b01247bc9025095a041c2a3c54700923de42aac1d700f1151e04590e300923de4812882b01f2151c8aa894b2201151e41891d301723f540b0803b204a00040248f790d621a2c41d9145217a13bc89984810a62476424880650ab642340e285a48173058401d808b21c640940248f790a8e45543518f9d22ba19f405c9151095a257a05cc54722aa058401d8f9d22ba19f404590e30d4601247bc902501fe025c2a7848108fa1a6426090cd017221fc2aa40b980923de400f883d23ba02e485c8247040e445419781ed0305155649b91008a8f05843458001014a00ec240847f0aaa42643458161007611fc2a39133204a134483045478d16058497a80010d6200ec24085472152178c8ec849100ca161a854c1610d1600ec240855508fe000405290998e6213a2847c03504ad1ba622f915e832720ac3ab836d03250c6619c824082c305848a2905700021cc43744161a0ae01247bc8161222a073c01090250082042c038882f249a440404590e3204a0bac18c845d22bd058682b81610dd3455437491009fe31a6484746e98116438c0248f790042409402080010212480444292d100e201d40db81d1094a42348a886e9226505860248f791fe20582832c731228905860248f7902c24334010902500824404084906320c905860b091008cbf01240838f7882c301247bc8ff1204a022c87180491ef2042414a868d00420104038882d105603e4435865f0d5e44cc3db915102c204fc85d908c82c347840248f790042022c8718235204a010440b80971faa00d412c832f06aa058429a915ca0c71a141a0807110ea091a82fc03921852be6899908d22a216242b08af88e931d241964833906620c2428c0010d7a01244288f78935300e434b835b04b10bf6488856684eb00dc23e408b80923de4812910102120104045827505fa44cc25291a1219a0a1c88a89a900923de402091a1219a00f434c848100923de42a6854f22ba415c33e8021039e25b24d4d151071a01247bc807500f2008c0ed91c521990e0633f8a9086ff1a6401e848285ff027c90a42fd80ce000435e849484eb1b748aa408b80923de481291010212000404591550e6245148af82fd05fe433413a8fd505ba04d415e8a8284eb000413a91150d7a0bf414082e522c201247bc8109008242a403a882f249a118418c42ff9dda3ba44d4427580923de4084804108ba09d417ec06720bd09d60248f7900021af47768ee905020b9418c88a525a2430400e802320c5022e0248f790212000435e804101160bf413a91e3219909d601e80010d7a0a0417280491ef207540248f7904ea426217ec0491ef2019c0319133211a12940e1838d00f109d625286a100f220bc968924d128e0c5c36682b50cf2095a045c0491ef2042400086bd00823bb4774911504ea09fc9ab933105fe0bf4899801500164684866808b080a0d2c196866704b109d688a80491ef2042400086bd00823bb4774838106fe42bc17e8275080a46d48f9803d219947ce0248f7923c7468484c51b5a22a01247bc8109011642628adc38d00e909569268316811701247bc80412342433404583511faa095415a915aa3431a8425291a0a15f0dfc1c080010d7a01247bc80410502004c00580672266129435090af219a4686011867f148942be7768ee9215e0ad48ad8fd5011646828adc6a10092))))) (q (q (q (ReplayFast.packedGroup 6 0x3ff620a875502b60d1c45788ab22ca25dc10687e1014a3fae37782de9fc71c6c3fc4fe1a34e0d1a7eac7f911fa13ea7bcc3f905b53bb6317881c82fb05f48b14eeb878a0252489c90f11d5231e25a862b0a46244c4634ee78ed61fa2583c9070a6d25be31685b10c9925b63b487e8926f4a243fd491f888a11aa472c4450615231e31584870efe164c291856690a318447f948398efe1fda41ac31f0f051ba631686e8906710442ff80b51063056c106481d8b6e182c326481b879a0252374c5ab0c991a0644e88fe8cbf23c4431456f805e02422a4c6bf117912e6469897a876f1bc449380b5075b25e447884ca8753033c10b43758ab20aee01d9166856f0ee404a426584d20c120e3c611235d0646308821681430194249409988860eda045d0b906760ea2024c041021201c2000c0010116026405082f52266012435790e3051e1a02024c3ad038e15bc32f800101160bd489982650142026407380491ef23b9c7758549211a44041698681051e438c970823308e220b441591dd01f248cc9188e0b091e0aec15b837506e6064441c881709722072340c08b00923de413281c70cbe0eb42b7910105a63f5404d823f0132000414d805f12951526880800101160bd48998681105603e42a4805d075a071c2b7865f04ca01247bc82d302923f521d6c3ad20ae15bc342918122b91a060e391010cbe0994024931b1ef10eb62b7865f0002022c17a913304ca028404c80491ef23b9c7758681075a445414790e30d5e1ba440d8fe9264d206e1d691150ade429405046e98002022c17a9133013202841d69115051e438c35786810cbe099402489371ef10eb6340856f0cbe09940248f790672073c03b883123d21ba41d646818ade197c000808b05ea44cc05080491ef2128c8a887b70f62457c88a915d0672073c85c887923d2117c1d6456f8002022c17a913304ca028404c80491ef2433414a91152202206c82b81cf0d0215bc2518fd522a204548c788310f6247a48af915d08ba0cf41d64681814202648668295222a01247bc881b20ae073c000808b05ea44cc14590e30d5e197c1328b0712de20ac17280f92466382c495848f06d21a04846481b8002022c17a91330142026414590e30d5e0a5488a865f04ca01247bc92f522a2128c0ed8b07123e25bc415908d05ca03e49198e0b091e0da4340c55b1885197e000808b05ea44cc050809900923de400e80230042007c8b090cd20ae3f5488a823705164bd404d856f21c6454448f908d0caf01748b745a58282479a2a4c26501160004172830121c60c0e357826285a72a4408a924e84cb000404580491ef2011c17a913281430264045800100923de48aa896d219a09940218045008e423487191330a920c04428838f222a44041b4881b014203f4419807884cb09944639132859f050c196426592da43348aa80491ef2197c00e802120ae1a6413285a5090109968aa86a100923de4252865f003a008482b801f1faa0b3c247896d219a24fc4a380f925a2195c13242cf92da433434c80491ef2455425286a111ca238c41a8947059e0d4c88083030b4a0b4c1bf45a58a9e428a181c0491ef206cc34042cf92da433434c91550132022c00080491dda3ba457d915d06b6155c1bf82d30542017c16742d384b603640c142658b4a099403c42cf81361a6411b801b028605a40b5825b06fe0b4c16780d3080a0c0c07a4f9d9ffa101279dc05f15e5197e8aa80491ef2129458392d1128e012432f8f789983148c29b4c4380ba4d740d8465f894a1b4232bc55b12da433404c80491ef2310c660908d0cbe0a1c32b465f8092026487182a11c160da4997865e998302640248f790386063c88a8e0b050e438a621c08b00be0174871908d031e382a583c0491ef2473403a496d8132022c024823f12da017c14f43e58cfe008c416882b23ba03e4494824723de104415383e492db4554463913312da3f540248f79008e129488089a980460454927838092db01247bc88c72266011c11f91550132022c000809b053e0c0407a80fd2341252e18080fa918f000435d83670115206e045806100021aec24c80491ef2076c0e191510aee42322a5c11300f10f96351804523de47d418f843d07070bec44c883886a31a8c7f540998002022c17a809922650d2e03a92d1128e4a720a4c09b01f502660e38149219a0d2c8aa910122be0264342915d0f66445422e9320813300041a591552202022c0b090e30d5e01247bc8045038e0524866802306a245140918075105603e413182e705d248cc2478e0b105a47742758471046a039c7738eeb24a2091c54882bb061e0c7c46383e5189222dc04c809510260e740c8837c86a31cc4000434b8002022c0b090e30d5e0524866867f06a245141a58149219a19fc0e380491ef2008c000808b02c2438c02286cd2202250449f91dd01f248c418891ee86a3022c0a490cd0002058487180491ef2011409091a08697071c0248f79029243340118001011605848718045151601d4095882d22023f548ee8a90838f022c00080491ef20bd489984a5038e455217ac06110c9071e00080491ef2127c8324149800201247bc82f50292219489984a5093e41948aa414985ea00040a488652265052617a8eed1dd2071c8aa868d0a96052440d908d12960d2c1a8803d04ae49b420283830796) (ReplayFast.packedGroup 6 0x2fe45ff86050de22024265846311b623d25fcc6110862458c10a87e91cce05345fc87510bfe148c26588eb11de233445583e1068d3a0621882149ccf1bbc8db4bbd85960d1c455888c92d71d548e642a59cce25ac5fe822516820a940d98399177a46241978e81172602241e986dd03f20a840fd82a30b0205c412d90c18d2e1efa740c2a512d62ff41128e671682278c93c82a512d62ff41128e671682278c05f80c9172602241e986dd03f207ec150814104d6006a5dece6712d62ff41128b41054a0e645d4840b0bea186c30e8bf717fe1bc440687df12f225f444788f111b63a048608bbd2526029456f529393c649e65c991c181120f4c0fc813103f6050402e80ed238149d639292aaa4df118c1ed8346a183102c153830f246e0b241ce823f172602248604e8192d62ff41128b410c36140c5fb4e6792d62ff41128b41054a0e645d4858f0b6a16ec5fd8bf90c42148c2fb8e671d022ffc93a861b17ee249c937897aa4eb3a045ff85f703664624920d2590eaa4902929c08907a6430636e82a2a133053429c4e819682187421891a922c603440a68bf70bee1fa43a8853b120a24c49334e6792d62ff415285bb17f217dc2da8bfb0a46163c1128b41101a19045ff861d086246a48b187e9236e0294068814d0ea21bbc5fb8bcd8a7624244788adf896a132a4b5d239054915462de864c88ab16f432842a58732114484c8adf04562ff41528bff08aa2b7c30884310aa246a406891631752102c5fb814d014a2b7c5d487e9236e1bbc3a8896f0ed61da45fd8bcd17f2165429185ff0a762424486888f10520b2c1ef83468aa30e947738bcc88ab114484c82a517fe46a40688bf715be08ac5fe86110862458c230845508b62e4c28e87e90c9e194430f862f0c5a15446008bfb17f212d43e392530f6a148c2ff89831d022322152c45121322b7c1158bfd0c220e645d490c11ffa300421d851d054a0c3c22d8bbd1726399c9448bf924ea0644862813b07d20f9c214814d005a2f344b5875524b247343158971063e25fc5ee87f704d21dec1cd527597521474733861101a22fdc493897112fe494e36e864f0e7a187c928c7170ff1399e4f186010c0a2fe45fb80d1218a04ec09b817b02de01fc98342a5854a180494942a59ffa300421d840b054a10a45e683a508c6235c4b9925925250a967fe8c01087608042058191014a03445fb86f1124e25e44be888f11b60b2c23182a5054e0e941d18bbd179a2f7422483231cce10127fec6111ff94306228909915be08ac5fe8611101230047fec62f1197147432743999ffa1144465909921462b7c8d3839891973ff40d988cb24a229d48c2822d16822ff42169169238e18445fb8bf922c646242ff814d03da43045ff9253101219343178c00a4a71d541ce91cd063e2f741dd8b92a4a3494491c8bfca4a3232c1e58bcd077e2f7418f839d1ffa08945a0842d238e0ea4067914517f217d41088bff029a1d5440691cca0c3241c29d46fd8e0e1bf433b4e6388761fda465cffd119630047318bfd044a08b45a08a75085a45a48e383a9019e2fdc5fc85d70bea18741088bff02e620345e6925124b225c44bd894f121604c409d80e709fe188c25a84fb0c861c5c2c887fd0f1e2fea731c8cb18023ff431785bd0c9a18447318b4091973ff4465880b10122ff49278bfe9cc744cc8c248cb9ffa10ec4658bfd044a08b43128b4114ea10b48b491c70752033c5fb8bf90bb2175c2fa861d04222ffc0a68173179a494492c8755026204ec4b8897b01ce13fc4bf894f1216494c3fb8643096a13e43bd8591090a160c5fd48cb8f8e06cc7fe85bd249e44cc3288bff230a145c5a08bf7238e184431584b50c0a2fe48c4896f24b22fec4bd852311963a0422d8e629ffb2fa48308b411ffa2ff410f92749ffb2fa42108ffd21822ffa7fed06116822fa4210860924f2419404a846b17ba0e741e283f3179a0c7c7fe929397f24a262db9132a4f341845a08be914ea086c93ad0cd15bd41865f4842122d22fdc86690610bea184430e861717fe2b7c5fe8bf90b3e2fa46578c01100e18947758bcd24b225ec48586430a062ff2937c90b24cf140c3215259882a1d543ee5061a19a2b7c8b48bf708420ea453a822917fa45846009155177a4184235844301d2141431584b50e362f7427d8825130e1fec3bf896f17f5494e2c78977120e14ec29185b517f5494621680cf0422059c0b8807d011249b48c740c181960302927c42f218148e62de9132a45f09241ae40c18182006a913c5e309d148963488480a44721343ee5221833e09bc1c85209896a1f7c8f9c4b9098947ae25a84c4a3c705dc2ac51e18c5e19328e6c4151fc21f728e4c69508fd4716392844d060e017c18551a7885a469a294c529029546d60778304a34f18441d4518f819e084416f82d902e245ce3498258a2df111c31784690f5220028b0c421195d457e0b98360a2bb09241af51558842247a8a8c5250b09451606791a8a267147432851158c5a16cc3265101896a13ea871c081054543361e88094a187015407d50c18c1e42f638591b6a15f25ec855c90b0c8515be149856ea1531c3406982dea14b01948e450a395be089c53a509996822fa410e8adea11b4a8416449378f8e1dfc18f8936a0cb110c1dc8468a0c311045de5057884a247a812c6bf0921)) (q (ReplayFast.packedGroup 6 0x1a0c548887b25a248342a687311b923aa40e8854b0092128c38ccda105ea3a1214dc6a519d6080c10287191296479c161806907da0ffc16f85df0bda0a6c3d987ed1c2e24ec26087b700761564906493b8e6217c42ef84e9127632324a5c2c30d4a0fb41ff82df0be2177c9bc873109d2020c2618c2892771f5470c4719822a0b0c03486a507da0ffc16f871902c22a0c39881348e331a941458719040a252a38cc6a5022a0b0c034873107da0ffc16f85f10bbe13a409a808309862a52352c3ff07ea1a9418582e519d6081438c893b148a31ce0188d0c98b747744504a4585860c5c45091dd048a280e01e80311a351c661ff83f50d4a0c1c18582e519d600749bc8e330e321a0c9188877249a0c5c1ff83f526d20c2a49dc0fd01e51c6600e85f10bce177c2f68e331ab604545018317114a4b4401d8db90e3201c40238a448e33080c0d981cf036e38146ee8385034d1a9667593791c664e0c9c486a50e32346c08a893b26de380249dd37927121c643528d1b022a0fb41ff82df19d64e0c719801d1276280c8e58c5b051e3814639882f249a116c18d4c73822a00742f885e70bbe17b4639804900e2363c02390b1131931ce0e78c7298b7007468d811514060a8c70883851bba010c62d8071036e31ce01d8db898b71a7433d85f10bce177c2f6882f25a249344a393870d9a363c2528a4586ce2632501c69b0d861adc7038e11008e19ec2528a449277081461082ef01f6363a38cc6a5271233ac9bc93831c6608141228877249a4e1c38c80fb1a211c663528ceb26f24e0c719824510ee49349c39389022a38cc675803b040a03ec1f683ff05be08046c3813118b51a969c483ed07fe0b7c6759379270638cc2ef85e70be217b44a9801d1ab63434341923110e603e49b586a51aba01142c546a58dbe356c341801d246247744a088730eae4e2c6b986b7051e472c6b28d5b046600441f683fb00761a2c6a9835d0cee0ce43a08a0318ca24ec35287191b061e6c639538b8d3a1b3425284ad1ad235bc01d91f1237e0e3c6a98d570ab60da4996c043036e4cb29b5c3ed07fe0b7c102936b18414e260188ceaa70f0bbc0818316a70738546bc801d048a21ec9688031007634fc6ea93758be2179c2ef85ed040a072402480fb1b5d4dbe17686a9008a492618b924904c533ae101820523ce4dd41f683ff05be080c1fa820527064dbc6758306a6df38cc9b7820501f6080c1028ceb1b214dae17780fb1a9d38ce719936b1aed38ce15e82c31c2536466c882ef05d638ca6c8c5f10bce177c2f68d9105da36ba9c2c20501f54e0e9ba83ed07fe0b7c10183f5040a394c6b08e571c060b1400d8239060e386c9b782f726ff03ec6ca537587da0ffc16f8203040a4dd47298d6126f2380c16289d6a6f3080c10291e6a6eb4dd4101820526f20afc16191e71ab5425e10280fb23560b9407e9096a6f7495c03a537987da0ffc16f9377840608144ebc9d700354dd69bb85f10406177c1028d771c5e006c11b86690cde384c24a8e9308fe13a49bc887f23ba0e049ba5379840a1abc029886b04c64bfc6d653778406081467553758e623b3a9b9c7311ad94dbe101820513fa006a9b5c2bf1ab54da607e91aa8eef18542158776a6cf08b499e43bb84d20eec150535f8df61c1433b531f8862187498f91b70eba1dd29aed1a900664b529adc225045629029a9c6250f8e07fc2fe88c8a6a30d6c98d534f8bf22b7a3bac7030df219da3b2c7650eea19da9a3c2a701d24d1a9a6c6210c4a33929a5d1a90c3a10c48b1803309064a1438187eca693209448a534786224d16220871b22e14d0e3128bf4a68329cc99ec223167d4cee30b8769263d4ce62f184e900764892999c6010eaa1f8491f9328a65701fc09c53298a46165429d43ad8c0a0eb494952d58c3a4b52993c40b061e4c228dac3eb07ce09ac8da53218c3a4c7e21887e8a63b022409d52798c3a49e298dc69704b54bbe30e92eea62f1e3c36e87c0a62b0eec137829aa6231134186c78f0c622002184c30d07e60c22985c17520694ace21492b2924f17e48578926a6130a9c16553078a462332982c269072d4c0e3929301889a200a97ec611230d4bbe0b992d4a5c303448d452d58862458a969c4312352138423752cf8e360bea965c0d104254b1e223916aa583183c8db427f8d8209fa95fc0a504212556153831112a94aee3aa8346829714b40a5516f884a183c8b787e8a573111405cc3d101714ad621291b6a0c341844bb52b382e60842954c69304ad1a0617d868109f54a96222916aa547105c419875510ce25f4949529f8c0a1f7a94ec1450e9614ba94cc3c508d14a5e3c88800a3630cd410642a5a3620a9404a8be8a3630a945f483cf1725462628b860d25d91ba630586e8a30b09a418350a3884a3b9a600c6970d261fb25fcc0d123612fde384846e914f0d1c45388af0f0623cc2e8853a97bb109465743998c2a10944b642a587322ea44f1840b054a428c53a9185036608b45a08bfd0c2246245fc839d08be114c1cf8b9317ba16f48f08c010dba194432687c10f86145c30f877b0f2a1d445fb87f7130625cc9498bff086246dc37c8188a5271bc430287e0a4f310c48db4bf997522fe453a4e678c0a249a5fcc5bd0c220c54205896f0ca219345fd84ff0a2e187c3178bf7180202c425a87c70876) (q (ReplayFast.packedGroup 6 0x362c8f88d909acb17c42f385df0bda26346b28e969bbb4de40458d0d1a7e346c6b2c69d0cfe41741c04d0987fe0fd410280fb23a20d9a675c82d00e131ce8e7829e9867153423d4a598ce21c524f1cddd1aad271e09181151ad91c666ad8d690d9f011c8d04579821204546a7454b827646aa247cd291a7e13b4696428580f2152c0918d6c83c7011c24741d38dc6496a045cd610116393c38c81d31c7a078c69084ad03b6152c41692d123ba251c101820523ce31cc701801b0cfe08e436786a31c35078e0458e4f0e32029c15280311cc9074e0458e4f014e1c640e98e650549074e0e987190b1e022c7278d610bce17b46b282851c3615e472f81e31bc2161c4e384a1237e390a4e3cd6514b232320f1ce5f0366078c69084ad19d6152a2bcc3d325b10a166b2801d03660e746848d6103fa1a8c6198de103c6077c6908dbf095a01142a592d1128e00f46468fe91c05074e38c808b1c9e029c10189c70352069c1b483850712386c1428e171aca074c0228e04850b397c351855b04060814732801b046e380c33f81d30af2012c1428d9525fe09824e3c08b1c9e029c38c89c71cca080c10289e3003539962538e199852391a4e3c7190116271a619cc331c2f12b4702c0311a4130ce3518d651ac21b3c52cc94725a200c469081c50a95271e0188e4f1bc2348402184ad1aca007401e803b1c0636fc4fc882d25a247744a382470682396c64687a91cbd1c660458e4f138e3594619801d1c96358405383ff07da177c15280311a4212ac2528e471c8600f401d84dd05b2380c6df847b0a9a2964123887b25a21c6433587e90e29377610185770351359633f803d1c0533ae9688947191b1a7c367425184a20b62639c03d0076380c9148dbe98671a4405349c79c96029c4e38c298d222a5626e847e938f022c7278d61014e080c1028e47003608dc11c8e031c36009c33f86a3138e1b344a091dd048e489452cc54f0a9a36fc1a08e5a938f19a44c0849d0902390c2d684988117080c102808b138e006a501c04703b601da4e3ca031c96022c05386871ac208dc70183ed04020fec97a8dbf0902153472d8365068208244e34a038b1e029c2f385df0e6639943248e470c7627b24c0c203040a4c8a42ccd9509ea395a410c4f51b29196e4108e42891719ac38a44898e66029a045c01d014e358401e80310076380c6908dbf0912122c3998e47022e196c70d87b10dba1edc72d93311c7a0da40e7808a9043391c2778d948cb7011432d8e430d5e127c27790971b29196e02292031302154c6f0855b1cbe06dc09f86a506ee196c0cb448b87fe0fd410286b10d6e1ad472b83071c8613d49bf4489806234843998e4b1c8e0a6e25482a4814f0fb41ff82df19d60a6c7298d61091200f401d8dbf006200745018e4f1c06091443d92d1058a08cc690820114b21c647218471008e1294245807516be053c05388208e3321641b3871894b3393c701824523ba25043418c32940700f46b0803b07da0ffc16f8e031ca60b146df83ed0bbe0fec3d887ed1cb60d9473283410faa31c238ccde11b2a03fc3524489806234847258719094612b4244495f90ea01c238cc0311a4200ec6df8e4b03a200f4701848b8e320912244ce4f23b2390a14dcceb053635dc00e803d006200ec7198e131a76374c08a848909163b1c3528df512be3b3c494887301f2280c2a58071094a011474991f11c5d280e10181b3039e4b140d48e7706d215dc1c28e931c1638ba4afc01d0d4a37d49018e93008e460a352c043036e01c2245c1d10a96012425184ad1b5a3a4c8588ece891335dc41691dd24620e0418c86851d9e39dc3d98ee28207025c08180ba85370fb41ff82df19d61a9414d803118e60b0c1008a030076345408c820914b2219469482a502624e1417283010916122468e826322ee091214dc6a50536257c4328d6892bf0a6c3528ceb003a257c6a78109069635cc54a849f26e52a5600e8109008e01d441691dd26f2356c3418e332462356a4afd369008e00749c282e5060235743578263110a4b4401d80710392354a14dc6a519d6007408a829b152a011c4af834b1b524e1417283011c561abc131887f23ba091401e8e108697011c33d84a50695257e0238471022a0b0c00e809712be00f401d8e111b9e08cc122887310ee21ec409883f25a202dc0a7807092bf19ec25286a112bd2a5600e8865022a0b0c7478a95105a21fc450831705ca00ec6e293851b3a48040248e21036e073c35e91cb1bce0e147344a958be2080c2f385df0bda08148ee824523ce2632522c38d0d4d24ee25582f51d1d1c6643d92d10a951bde09d8a948537045416186a519d600741f683ff05be17c410085df07f60a6c11f82330d062a44439887b25a224ec52284e90dee11c402382d300e2127c75c803b06ca37241a08b5d18da02a40a788128def17c42ef84e912761a0c548887b25a221dc41f88b110e608cc08a82c300d200741f683ff05be1c640388c29026a0bd47428e9d09861bdc3ea8ea4985300741008a9514b2265c26180a90076204c0a78dc88e33001c02080bb09861c62522c7310d4924ee3418a9110ee20fc08a82c3003a24ec05d800705a61cc408a82c300d20fb41ff82df0be2177c2748a95026a0bd43d8894b92963a142548e8a9297127c2518ea89277007401d84c30982) (ReplayFast.packedGroup 6 0x373c1b283411401053e1ff83f510f503c62428d5d1ab603c46b9872d10e903c63578053040a12741a8893f01f24bfc13140bb89de353a054cd6d011604640548203040a479c6b6800701160ffc10183ed040a0b6404182bd13ae080401680851b9202de1048b4e815346ac7128d6d000e022c1ff820307da0fd410283051b420bac4cc801b005e0b6404182bd151d001e1ff83f5040a02a40a780071d0a195475980b7060e03ec27a8da0816f02a40038d2d029e3a1402389950116271c6b680f1070e0ffc10183ed040a08e405b82d901060af405d828f048200ec00d42419cda372438a895f063102ee04182bd1d0a08e410185e70bda081400d80bb091a4b642c68deb1d7a159461540bb81060af4742804707da0fec73680bb12961ec475c835f0676308a05dc2bd00ea20b48ee8319127502de04580a901e2053c1c386b70caa0ffc1fa828b0502152c18540078176230c4ca8501011602a44e380f1029e0e1c05385f107fe080c2f383f50bbe17b410291e70e5a21d44fd898d1d2e0af43ab84f1114222946ce883d23ba4b4407d824100ea0a141838007047202dc00d8155007637124fdc5f10bce177c2f68205008e13b42778e151b5e0af407d807505ca4af243ac8751ad12656101820523ce1b1a05dc0bb1187053c694865509da34fa32ac08b014e03c4054814f0e5a0e1a05dc0a7011603c4054814f070e17c410185e70bbe17b410289c70caa127c4a58d6925ea479c6e2898d057a02ec3ab872d1d2d1d5e1029387062e4bfc6ce40bb803e2284452883d23ba4b4405d80bd0482001c0aa80708cab022c05480f1029e0e1c32a87571ad121d62768d788eaf029c27689fa8cab1d5c46183ed07fe08fc16c8c2719060fb41ff823f05b2022c05489c70406081432a801b0276265232ac3ed07fe08fc16c808b003e02a44e3814f040200ec23c8a9316be321409a86551b8a055c0ad807910ea090232ac01f040a011c27682d300ea195441691dd048203ec84b815b1b7637541348af29187022c05480f1029e0e1c05385f10bce177c2f69379131a13b4461475781160af405480a701e2053c1c3875709da4de4461c72d1c291d5e15e8203040a479c70343879ae634dc7568e8f138e011c24f801f040608148f38e11057a01d4417924d09de4d8c6d4414f815203c404580a707fe080c1f68205029e08e400d801d23b235cc69b8ead138e1a448f3803b05b238446e782bd0eae13044618a0b1d860744142882d105e47749268319062e39cc172838f06d20e141c38df11db2158c5774a0b840a080c11c801b0076373c8f88df1237e11ec0db85af15fd230e2608205040608e400d803b1b9e479c70883ed07f612a428691bf08f63b0c2a685ab1dae0d941a08c6e8eaf35cc102820323ce384415e8239003600ec6e789c71d5a00743ab84a91d8647c46f888c30d491d5e6b982050406479c70882bd0472006c01d8dcf138e00743ab8df123e23b0c0e88285118720b441e820901791d5e36187570d4a0da441791cb249a4d823abc043027e06dc039882b0eae230a4ffc75d056527ee3968d7893f31cb4053493b8076372238acdc9039e39b2244c045261e162a0a7d1d9090a02a4078808b07fe080c1f682051ae634dc7568e2b003e0454022814f1da6479c16c8e11053e0af4541813512760b4c32a9096829f011408a8203040a0bb42c58881249a0c5c15e91e71c2102a605480f1091234dc0458d73022a1c5476983ff04060fb41fa82051a120c2c6d482ef23ce0b6470882bd02622a3a054c0f1091234dc0458d73022a1c5405383ff04060fb41fa82051d1e011c0a782e5060e08e434891e709ba006c16c8e1100760af46e780a918663b0c25192bd13f1278e101820100720d4c0f6817e829f03c424487151da6081427a80fb1b5102a66e78e11057a08cc0238471022a007c1f6820107f63b5c1b286850682418c5488c6d16ba053c43980a9102521ee18393848ec7116c2308e828e2b1cbc05346c78046007c6ad415180724d4208ec047248e3312078c0a701e21cbc05380f10dc60a9404583ff04060fb41fd85ed040a1a448f382d902a2343468d8d2d057a009c1c0849d094e047443b8d291a6620fc35d82f526fa344409a857502062654260867708f61c543b182b282a30fb41ff820504060a948f382d901e2022c25584a5138e35b40418e85057a0bd409a8a6a81e3080c10291e702a20a9404582050d8e343469f8d1b1a5a0af41c0811d10ee49349c383171a220b9409d80f08d8f080c10284ad095612944e38ea91ada4b6c75980831d0a0af41c0887710f64934968831705da389411c91f1003637ac01d85798d4a37220a8c2a50116029c1ff83ed26f20b646ee84ad094a05446b78d5b1ad2008c34884dd057611ec6848d530a9a15e46a78d7f0082418c0d981b713c505461ff83f5003e3594684830b02a238541c084dd057621ec6ea92d126e9054668481511c1e1b1c6d241519a120fb41fd86911852137401d847b0a9a0d940a88db91b0e1b1e15e838118b64e1a0a8c3ff07ea34241858115003e1b1c10089fb057a363c04b804105de27fc05a8c9702a2055467549ff98e62d420a8c0b502a2282c506881693f7045400f8d8b107a47741c08d8f012e010417780b713f627fc6328151102d362e08a801f105a22843529387062e)))) (q (q (ReplayFast.packedGroup 6 0x29a275c6951865116605d8eb107fe080c1f68201040a479c01b84df09d50f9601b84df24ed064e1ff83ed0402081406e80e1006a0b6a082ce131ba639dc0e78071105a20ac8ee80f9217201ec77187a71dd102ee22c8dad0dee04146bb80370326016c05d419388b2064c0828d7709fe0ffc1f682db02720f92370c203040a08e4033801a89d70b6c07144599ca6064c70981051aee0ffc10183ed040a0b6c1f280fd025234ec01186e100c21c5400d82391c5e0a9427582f51bea116476f4715820a00dc6bb46e1832604146bb83ff07da0b6c1f281291a763a4c32cc49f05490f961008205006e036a0c9c193054907f61a98dd2832707f471781051aee00d49bc803f07ca34ec24f84ab095213ac7498ecf1d8e37d403092f525f236b46e9810b0042196414a86a5032639da32cc68d07da0fec2a9c7b706c209621f2d379020a35dc01a83ed07f6016c749849d09363b3c76382970d1a19645b292f525f209640698e0d06c107f6101820503fa34ec02c91e683fb0a941018205093e3a4c03391e6820b041427f85f10bbe029427491de820b1c5469d801f022e041468581fd1c26154c76784ab0cfe1b847178045206e01d44d483e48dc304146d680a500be029a2a9c2a50d161c5469d84ff0be2177c05284e90bce0fec2f6849f09521b8423f920d1d263b1c4a9800b00221ad42a9854d21251c560828dad014a01540534105820a34ec27884ef1dbe21f47494105814a041400380670def13bc7494105814a13c476f81050dc313fc2f885df09d2127c25584a91d263b3c763868b08fe483400585ad26f9041604b8105008238bc353882b09860bac729465586a61562275c49f095612a47498ecf24063b1a261c84501d50ba684e8e12820708041748201020512367238eb30b163892244c13b01ed11660de8488883b393c2528e42870f0cfc18c438180ce1d621b9c88f11b10cfe27884ef1d2d0c662f885e70bbe17b46d08daf09da3672174ca55044a29f2173c20304024bda160c35114d1091638c8d728417316c18b41ed84161b74003800b03da344402f820b07da0ffc16082df1a7634340308d291a3a017468b86591a36091443980f91256382c69283770f5a3522160c20b000e07b468880611a52017c68e86af1a1a34841a8803f00160b0415e848d1a360a54692872d1a3a348469f82ed267e11746a642c18416001c0f68d1100be34746908351007e08cc3968d3e84670bb49b2858a8417001c0f68d1100c234a402f8d1d0d5e08d4238805d1a2e341c6868d2106a2005c0fe8d3704660ba417682e71a7e0c64696849d126a352435c83870dde1b8c34892e70cee35143a0867d12ea250449f894323ba198407c9233070224ac70586e71a3634941b98d3309d6278c3708d15119e3534160820b067e11643eb841c870f0c646968d211a1a0d442f883ff07da177c16f8d3b09d20b0c26186f68633001c0f68d1100be347469083511a1a08cc1768d3f05ca0ffc1f683f501ee1cbc16f8d3b0586146c6a6846b23be118414f8c248467344402f8d1d1a4234dc0308d290d5e017468b803f0016098c4408885249a238c1198d3b06320a841c380ef0caa1c5437387af1a651c56694849d185234b232acd171a3a34a42f383f507f617b46a4839b0b1a15941bb8c9a870f344418c805f1a3a00fc0308d290d5e098c440924d046634ec43f91dd0702346c349805d1a2e002c1008387056a096c1e383531a2a08240da8a40870f344402f8d1d007e018469486af24910c665c580ef14d10a3e1c8836d185d07b600381ed1a5234840338d1d05d60fd407383ff060a1952119c2c3062d07b641e87570e2a0e1c69984711a1a025c003800b07fe0fb41fd81ed050e1a64614848125f20b7c2a7836104b507b600380631a2e3434690803f0016346c1198d1503da4bd415141ed840608040f692f68467009c15e8233027e204c4398381063234dc1478d24907b13bc696475781ce34840988960891b0ad4246465581ce195238ac0e71a420ffc1fa8d1d060a0bac32ac351026229b21c3c0e706a2001c098865500c60e1c68e46558b1e12142f385ed1a2e16142b08a7a891b0af49548d1a870f001c69086af007e21ac07c84ef09ea24fc6968d3f070e1cc44b18d36870f12843988d3686a3001c1a88d610226040469080551b290d4608f8119021a343402a8d4e82074d04557408b9c2a13d46c74007814e001c04580b78d2200c454a408b800e022c11c835081530564999408b8206053c08191ab0206022c003937907da0ffc16c80a9016e0bd4120c5f10bce177c2f68d69057a263205bc20126ee00b417a80851b8a02dc6b4410381524de4003808b014e09041c38d910e5a123401382bd0a960e0443b883f0d2200c423f84c1020603c46ce454b9b520bac715448d9c020bac6c74387811609041fa83ff060a02a41f6937905b20e1c33789fd057a12547034387800e0d4610182050062006a120c0a9000e35a4078c0310177260424a40a9815203c405d83ff01e20fb49bc82d90152001c04580a707ea0ffc182824104060814018801b140a0af4142c4ef1b1d090610182050062006c120872d1b2227f415e8fec81e30fb41ff937905b202a4003808b014e03c40a789f904060814018801b054a09061f683fb093a126c9128e111d8615342a782bd1dae) (q (ReplayFast.packedGroup 6 0x80c1f68205091e3644015846b01b60a643b18a090035036e101820513ee006a013c48f000e0ffc1fa812905220c2c1404017804a1cb439980670016005c045802700b2017c19f402781b6009c69040db87fe0fd4183848f00aa36441f683f500fe11ac3db87631861022e100820501b61c3406e4017804a019c0f6801700160fec2f692e522ce0c649af4067804a0fec2f68067050a0a9420e8135011608e435b9167244a4d7c2a683198f560aca045c02500ce1cb40128285054a107404581359852252a045c025050a0a9420e845907fe0fd4183808b00ce01a417184e525ea001c1a8803f063204d402e848d110a4b441c3801f0042354a246c58b091a127c7104387870e127c6e286a51bcd0e1e2bc8dea863303dc1c3831909ea3a12244c0fd04be0d4222cce97093e30a4759441d81160a140338069004a0ffc1fa86e105a6001c1a88061060a1cb417181351b2229b2171c2850e290b4e272802481c7038c15a831681170094142808b1c860a9424f8e1881170a14012808b05a6392c2548e1885a70b4c03080651bc20a143708e1b008a019c35a8025040608043968e570d522214968924506a2358400f80710d4a06cc6df81810b5a1242045c2d300c2365414286e11c36011403380250e5a395c84d86a91ac2221404592d1213e01d472380fd04bd0b4e0338025248a001a160c22515810a160058037000d09161228a4702ae296a122c15b02b22902033c02509ca019a045c201040a00740118e0309ce0b5c07140678116019c00383ff07ea017c183800b00d2009407b8c290275019e01286e3000e022c02e805f00ce00fc00583510e5e0b4c1228285058203bc2f88667000e022c02f806905c6001c045805f00160d4403480251516477c150870d0792096a171c351053e2a2a122c0070116017c033801706a201a4012820126be19dc349870705c60a7c1228b57184e02d462b42d3804a1cbc35c82d31d1e35a47108de71d0a3a8400f84ab26f64b7a169c02505a6007c20e85531c5637c449a8ed8883b12948ad42d39ae6355c6ae8d83094a24d2160c08b004a1cbc0348488850b3a3c6b48e85003e12ac8ad408b80ce022c1428e8f1b3a35a40128a4509561bdc7424285850a0094160801f1a9e13d42778d790e5e35b2160c007094a00fc1a8915a850b36a422c80248117019c003803f06a2009436382e300ea20b48ee808b1d1e390c12089291c0d022e160835105a60a14367808a850b01a4012872f0d9e0a1424b42d3800e01a414f827300c60d4401f86c7004a019c1718075105648cc00b8e4f1c2235cc6d48df105a613d449686851da63b643698ed685c7001c005841d05c617c625285539852127c75642e39d1e35a42558e850e5e3592160c067058217c42f385df0bda0b8c261925f06a2091415e8b888987216472142c180d2154a033c00700d2019c03084c3053e0b04003800b0e2b30a401246a98d52162c13182f71b29130e01286f700d2001c033871505420184032803f00160d4438c82a5098636a42558da0898700943a084ab095a37ac6b68e25244a3aa400f809705d6153c2618dc910561a923a0cd731be2152c756801f012e12a42618ec31056278c3528dce8e33001c030806700ca005c0128e1b1b2a393c6b08de11c8e1a8c00f84ab213e1a9c72b882b25a21b8c35d80f9128e4b7c72f92e715f6396a38ac00700c20d440348715026a29a238ac0250def13748ef4553804a1cbc160c1350581138671282eb1b41116627a84ef1da61cbc75643e589de34a219fc3871a590ba62788d3e85cf1ed43f442e381162632081c20126ce040a12fc4e124ed07f60948006833312841524105a4f6290a05dc00b0056001a013c055004d029e2778da8804f391c19f8d94804b02ec75880a700160a940128dad00c2015402e8e931a7637d425284a31d9e3b1c41d868b25ea4be46bb84811ba63b8c013801f0a6204fc0db8e130d0a0d040cc402584be38bc15280a7007e002c05d8eb1004a37d402b80651a763a4c25284a31d9e3b1c41d92f525f235dc00f80ff004e1edc0824027a5ea1a2c41d83ed07f6009c2a940498f6e0d82013c3ff07da0fec14a82df06c23162012c0a7001602ec7588049004a34ec011801f1c2635dc34c82e2804b0124053800b01763ac41ff83ed004a01fc0978d7705be009c1744025814e016c74980490e2a062c00580bb1d62179c2f683e50e3235dc0408027004a384c6e9829305ce39dc76385851499012605d8eb10dee1164053874103fa02040248d3a83fb02ec75883e51aee080452a82091ba6029c00582e714860704763404981763ac43a083e51aee025c073825f1c5e029c01f800b07fe0fb41fa8e53060a0b7c1758049151e130c73b8e331056316435281fc8e83116412f80a7001602ec758807f0e8220ec1718699053d1d06053845900fe039c09847198316097c71780bb1d6208041fa83fb07ca024c6bb8a550412374c0f48e7707220db4538471581763ac437bc0fd07ca04046bb445981ce097c71783ff07ea394c18282eb1715097e15280a7007e002c05d8eb107da0fec02f806700b2018c6d68e931a7637d425284a31d9e3b1c41d868b25ea4be46bb847f1ba63b8c00f80ff036e097c3db8e7706c2146c19e8a8684bf0a2c8318e1280930bac0e1836d0092495c12f40a788b2) (ReplayFast.packedGroup 6 0x1b043e04a9d8b6a16221adc1f706b61efa54ac42702f203541084a9192e225fc237436b80ae069a178c36b05e12836015808c8feb14bc2f9434d869a1012178c43d06de0bc43fa499986160c1435e838f80b24cc213fc2a3053a0164946427d890e43aa031c27f071e09f403185888f030c8c4cc87810f9e28324adc95b0eb52a3e20787dc950f1dac990479f9122143c3cf4a5b88561dac142870304ad29362158bf6948b10342058b60941b0c8c3c084490fa220aa37dc6fb2169282e3b8817706c5282635c87a2940b092416e4a038e160a12500c76f049e0d8a4fec70d05b927ee11f835e85c30fcc17049f98c563f8a4fbc269072505963b0865a82bf1b7439e400382ca000c0af49e38dba1cda11ec23d1269275e154844d0e4a077446c86c12349271e2eb922693531f4415684049333109c129876f06bd1e7e46984c881b303643cf49958a12121c27c498d8dba092414e49818b5e1494958497584060c948c6486b9cce12e4435428180c60a024b0c16d02f2006a435c6050de221aa171c52305c5257e21c8bc492a71b8c16d492587f20fac1ff892492970c9c159425786be0d8401c825692770c9c3b09212926b0c9400d492d8ede1eea494c311054e106430286f10162204444888d310b11e7e30d82188f371e7c3cd48d9860e236418548c3a2c6230c10b4925a33e3df420248e3886e2f9246cc05f2661230e01980de90430c9c202436590420d92452c037090521ee00c81ac8e971d2c33b48758e5219da3cdc79b0ced21ae05888598a0a2b7a408c6f11021211615690b4907f10b406c82de907b1c9439b4839911e4c9a131c24904c60d720bec42902f920b638b82f8905719dc4098277072520861fc82e090271e2c3ca8676902302c416547d78596132c3e4c8d311211d8e3ab87368eb310a48b147578e3e1c8c33b47498d464bca3a2c4a314050476251811c8e831a844ba4719801a4a9a38ac67d1919019e342806681531054054471381024c52370c0ef26551b4e281934e8d8f18ac9a346a9845a4d6a352c0210d49196e214915e8c9712b47f2463b808a4252025c04b10d517c63e487448bdb06e497d446f887e11ba142c42b0509040e31a81028607014c18145d58c0249622bcc41925250ea621683a882fb185c0be405180a224b22a9c20112490d3e2118214826b1a4c09a40f1869e03c206dc69501b5152e01e909c89c3109496044c3807a316224bc44d0e5209b48d2448fa3be139416c448d842e4d7406f448982f60862237c62910711166317844b1001107630685170c910fee06792b287cb09b439191a4870f0344985433f884e080406787810bba08620a1c6dd02850ba6214821484cb112413242e3896a17fc2ea42d38ee2478a142c76b0fcd098e1fc83e904920b6a12fc427079209247bc915c84ab1e3c3de424180be4a32102c03b251648920fec61b042d07b6389846e83bb113439287fe829f1e349354143819e10b412483c923320a8c1fc807f010a0d740b6926c826b00d416b825a82231a3c0e940f182861d22071c04523dd036e01d8ccc8117015c0a081dd0359019e1a08246804f002c24a4017a496098a003c02500ce001c00b8d1105c634b412a800700ce0b8c69680171a220f94033800705c634b469b8d21002e344408881ed004a080410280270dc2347417592011102139c92680e2804f00dc0f6401780ce001c0f68025004e002c00b812b04bd005e0338007004e018469480171a66017468b85610bce17b42c285df1a5a126c3248d4d0c7633ba013c067000e07b4938801700ce001c69981ed0bce177c0958d2d0c9618f41018205006e27b400d4007800e009c02a81fc804f009400b828500b6009c7458da5016e13bc7544027804a001c152828500b201fc02b805b016e179c2f680170b0a0fd41ff8305004e3a140a78deb0ac230d2013c0250936129c6ce8e8f0e5a13c474b4007802e00941ff85e707ea17b4045800706a2016c02c805500ae0c142c2802714da03c47278e431bc2392c06d8561157103c600b808b000e0d441fa805907fe01541828a6d004e016c012854b14ea036e05b814f093a129c74540278116001c02d85e70bda005c02b858507ea01641ff8055060a0d44012872d004e364406d82971509009e02d802681b7001c02d805507ea01641ff830506a2364409a8a9b153a121c12040bb87a60a72045c0250176022a00bc0db002e016c0784299811a023c0f7829c84ab1cb417440db80ce0b4c0f640a7821a095200bc067004a005c27281ec802f009414280a70176005c01283ed07f6016402a80db053238847428d9d24020bac0888881249a0c5c34892e5247a139415a82410a9e095c12d829306c10a6600b80a700aa0a646d08319893a0a9214cc017014e036c02c8057007e009418c829909ca0d4218cc471004a12747128deb0d2248f427282352402153c6b6887f20ce372214ccb9300fe29d206dc0550cb5029e05b8024802f005c03380251c9e34dc74780bb014e036c24480071ae6016402a8e2b1b521abc40840a7802e3a3c0338d37004a3ab4053828589ca001a053c055014d053e2708e46826b0d441ff83ed151e2a1414b82d881b704bc12f40279c86395c02a8820802f1b54012872d0e66019c00b800701b6009c045802b091d036e0a784c3029e0ffc1fa8307000e))) (q (ReplayFast.packedGroup 6 0x11044fc40678052019a1f6c3ff000e1bbc1f682de9dc7008c041423180ba08c249bc43f126d3b7e216918e988b062c622485b80a6216a73bcb4d043e2baa67ecad3043e2cd2624cc490b2e313a678cadb043e2cf21afc35f23020d72610cc211fea406c1768ffe9843308473b90ce936708ac4d94ced97b611bc5fa4a0b941633c42c88cec9417165c2ce8cfc864b0f2c505416982d20c9276cc6250c42306276bc6251501113e22784048d871b0c33b48a5806e11fa273c4e71149135626a858286cb0d9423e4ed38cc61262767c31119013b1e1f883e706bd3b0e05883ac9d7b006400780de830305140c047ed8c3a1fb275cc59718193a1601b848099a317e42fb8cd08a5b2e447428a68864b14b41924abd8bf217dc55e4e5f9cbe29aa1b1d1df08f6485c34a83629d6718748d4809b09191a26344868d06bd05e60bc847c9d6317f42fc85f716f10d9601e83649d5b18d43298a43043e2952754ca691c2f08a45694179885205e401b82108237385c916811b024a3bfa52cc66714b13a960578b36914711fc0088676819b033400d4325864a228a245c66309152dee2fd85fd0bf22dea750cb91044a2cd274ed117227212947af4e9797d608945a142c185822b7410f8b3e858308ac1604e938d2211ea452c6911149292602d802f011d02b605880ad16851aa631a86a90fd6297410f8a4886cb109c01b803b06c93a0e7348e829d1f19b42974e8ba6ce29cc1128a549d0b0c545c44e578bf617e46044a85950a395a66bc5fb0bf2335a49ad19f126a1012741cba717760c445394e579862395c6124c2185de0bac86d4a8598422a1273bc2f721f539ce5348e6d97220c4c5c541fd81a207f2734ce6917420c4c5354e69861e0c545364e65972208b4534434b803e04541a5437b886e0dea72fce6714fd396e4aa8ba69caf0c445444cf58bf617e42fb8cf49ca718d493f8a43045629ca725cb8b061e2e22542ce4b1509308618a83131841393e310856690f7004c43d43ad8de210641d64e4b861e2a0a723c6170751345e00a800b030d1d7e3af8d168273022409c4d4f8c2a353a721c43b183938f616f803922e538ce30a87730fd138be1bb82f89c571a1c34787ba995f108c6574d079a0e2f92712c617042d0a0e1de826905060992710c05d0351386e349825a9a0f341c5734e1980320ca47ce4a01879228021c5c0d502e208420a3c38b028d385e9168f0302323d1a70ac00d001603ca3a5c74b0be5384e3888e118ece1f9a0a3c1471c212e0e5c1822119cd38463a6832c89f718ac07484fa84f709ec1cb4831882620c2707c3d303f120c630188309c1b07fc5a44de78c3605c46f34e0797e208845a44e05a2ea11ba701c40f073e17546a2d18b246d1fee38d87fa866707fc6a283330419036621680d88913185c21680d509112df60aa8b7c9c0302948d44df5884a41926f8c2f721a137ae20483469bcf035c1094de1881e1f7a6eecfe11b59375605b829e9ba73d247a584a11e89373e3c487930df937260ac83469b8b34245064dbf8d7e48ea690c8ab1a4136ee0ac932898cb0a9c1888c649b730a9c2088836907f1c3441f4daf8eaa303a27dc71b09f536b620a87e08ae719b42b94da98c6617ca6d2d2d526ba061219bc88b106e0cdc16441ed885e07b2126c24d05b93686126829c9b3b0f4c6cac6dd054135b63c78d6c86fb0e841be45cd85f61a0444b85cd106d20d621e88349b231c2c61c87e6868705341a14d8f86560e4a1a2c31f0689362e4048c1a9b0f09a422491a48ff710fc3fd877f031e4a1a6c1c5590eda11fa6bfc7550c0205648e647fb8c521fea5bec15916f9021e1258087054522c645886f4847308dc11c829c9af309343bc4d3b8b6a1e5c3e0496d8c2a25b21efc3df063a34ea27dc4b50a0a13ea6bbc18f1a6d35b62d692e89ad310842354d658e121f92387c6190e1d35761f58d0a9a7f0a7469f82a09a3b1da468e470f8e1e356e3b387e49aaf1ad433b4d5387d20e526a6c7691a99353e3b487e486670ce41998fdf058d35162088d44866b0cd41634d4d8b761f0a6a2c85d10c61e0c44783309a7f00bc98d4d3b8726097417c433187be0cc41634d37887e1dfc943846e9a671f548cb4d2d8d1a0962694c32b1a4b1d7c4b44d21847e0d121c0c79703462c141c08a9c9a3b16ec3de4d1b802a05fa68bc76d0ced30e616f82db006a30e268ac42b253121d639388749a1b102c1654d0b86160c1c02f92709a13004c00580de98e705cc63992b28993132425c8e6685730ae43ed4d07831e30525a7c6d5169d0b3695082cc99df09b418447fb8efe1fea415c3230ede1d844154ccd8fa24c62410c7cf10411af618583050d7a4cc264bc42b1dcd323630991e486af0d5c9904c858a5a17ca639cc73211e0d724fdc75113f5320e225929698e70d7434b836098db1a8c3654c65888203a438d862b0a0a12d43404c59829a4b5262bc35f0d26095a32dc65b07e245aa61ac29d054601648e54c338596222444885d311a6132a617c2a7058d30ae2d6916c98471c5c9554b93888203a49674b618dba1cfa5aec5b50f812d5e34786890e692d4639087fe8df71c7437d41f183f607c42da81b086af0d5c96a4b4f8d821eea57dc62b1fa922c6458894286ff120c1bf803705b12bce385873695df1b543e04adf8a561e243b0894a9573) (q (ReplayFast.packedGroup 6 0x17742f586630d72076c74684a70f2a3a1c0458ff1016e45f42ac82df0ee2096a0edc40107ee0c1c1f784a1093a38a47388eab1d960bb405b917d003a119416f8d7108b60b0c633412d88020fdc0ed8e451c46013435c83071d320bb47228e6b07de0fdc1fe87a70f2a119c7538e9f011611746e383610259076e24e804d0f2a1ae4331802f0a2a03f420083ef07fa022c3d3836104b60ad40a881db1c9202dc14cd17d05bd076e01186cb1286493418d845b1c3e39ec0e2823282a319ec33e8ebb016e3b92034c29305120a5c20083f71cea38b472881511d22076c14c836f1db6013433186b9060e3b541768068825b0cf464a40699ca213b427a8eaf1b5604b48be8068853339d401783f707fa0a641c9879500990a667168e911c16220c8f48e5108b60eac1d381b303b2072c1978ec51ba2022c0a085ad0309076e14b82891c5a054474882931cea37cc495836d110647a47288e7508b606fc1d54151852e39441448e2d052605440ed82ed05d63b5417a8daa83b738b473a8df306da0ff41fb839108020a6417a830703b50a667168e751be60db41fe83f70722100418281db9ca239d41f783f7053105460ed8297051238b41498e75241e3b6c1b783fd07ee0e4c728840107de0544183829988ca116c64c41db852e39441448e2d05da3b540a8d20f02a1071673580531c3d05461499091052e1f443e782370d76430433b40699aea39d41f783f708ca046422d8a98809b1f443e782370d3219da011c6a10d46388a00ecec9016e3aaa00bc5170a3a1cbc39880e1002e008c7e98f0710fa3efc0348f89009a03847e78fb31f3e0afc3418fd302a23eec22e801d08fe11f434a860b1fa21f943ea833b18fe3b1c638401d803a07120a8cfb31fa6054400e81da82a305447d38059051a023a0a8cfb304ba1abc025887f23ba090c918832f00523e4c0a881e91a3501367c4804d1f66147417d8fa70d5e0bac230810d267d01a639880230a3a145c07080171e0e015403481508047005c28e851701c21cc4397802305323c3c78482a506423bd417a8f0109423c148ef864709d63bec78587e5057e11843ea8c2d18fe0f3c15143219e1219ec78783211e02128478291df0c8e13ac77d8f0b0fca0afc0868a9686434bac77e82eb1fd90a6628e85170e620a64190805502a10f3633d92dc876b0afc9184151a3be00c423f847d2066054404686950c160a740f48f5f0ab10c8614c887d0a3a145c070801700461cbc15283b5006211fc19086791f823ea435083cc864319ec43e83211f461a8c1e643218d42128419040a7a4020bac053888086430c847d283cda5ba48021dacf8309423e1c190c0310b6e11f214cc51d0a2e1cc402c8299006211fc8198695051a1f0a17dc059005e0a24047429980b205420edc461038b0434918816198b60c6a011c7310a3a145c77f887d1f5a008c7d08059054a12847d88151806202342dc847c80d30c0407b402384ba0a9443e8fad1ac2358c2508fb123be00c43228647053211f40098541242a17ca00bc51d0a2e0384398872f02c201a47d98fa11f6a005c25284ad1f5a3ec435d8865092216ac005847c802f35846b187170c6a1d244a291d3002e3eb435d88650922004c032855b242a3e542b88fb1038a169a00bc6a3008a1d2449f80f923ea251c9689233128219ec00b82351f6e13fc2388f7d004605443678a8282a3189c21e86d90cf603a40a882a705f61a0444c85cf096a12dc37986610faa0c843be85f082a3309c5af8221043631e41e68afe80d3145c28e872f0e62038403482a5094a3f2a034c51d0a2e0384398872f00d2054435d88650922004c005862d242a0ed46ba8d7303b515c63238570876b12b41da85ab08f90ed63168d711ade076e23e847f251606ee34a8f4682a33efc7cb84ad1f7901a60b080690a3a145c07087310e5e047c4d08a93156a297c0dd86f11576183c8db84e10fca0f9c1f5842b15522a7c1878a8b15360a7c38f8723060a05443b982f51f22056c55b41bb9fae3f3c7e08fa905ea3e2c23081ba82c3147428b80e10e621cbc97583b518d23f1c7d68fc10cf63e5c7de84ad0da2251c96881611f72076c46f807906d2042479d8f8282c33e640848f831e760ef40b04f9995162a4c14382bf1f313e5e7e08fc70a3a145c323811f23be13ac7cc8fc30fca0afc54bc7d5152d31a628b851d0e5e1cc40708ff50769008e7db84a51f56008c7d8809508be07542de8b148047008c541d1df1f2d0ed69758fd31f9e3ecc7df8a831f960ed41438fbb08ba047c5498ab515521bc42708aba876b3ecc03482a31f3e0afc54981091f123cec18083b518d20c4c63c4fcb9f9e3f4c2518fcb09d6477c3238fd11f3e1f943ea82bf023e2a5a541c1611f12042454182bf23be3e7a7fac4a505493fb635186cb127e03e402583031dea0bd47804e639016398a7f4c3c524d13f962118210802f1a8c00b4ee78856183c7734fe3888e20027f0ce65173515f62be90249fbf01540464fd5803e4dc2039c01f022601ca7cec04500e93df635792649ef344443ea910c9d8f107c76384689ebf17843264f4b884a1f9a7a3c60b0b5645b26bbc31f1aed3d163848d4e9e0710945fb4ee9873e118a709c44d0ffd26362ea875520c1196e1e1865a8e8b0f244c6402380461d1238cc2010e3127e62178e1287ff) (ReplayFast.packedGroup 6 0x6e470e801d1a3e014c71484a5008e013408e80751c724b4435c8947103e38d2029c69900a6389c8be86f71abe0d2c71840538f6a38dc33e84a5008e013401e84ed0e82048c71a893f128e1ae491992d11c72014403a80791bbe00840d98dbd06a6153c7d740058372022c00e8005079207940299243038a34ba029c005003a06e4034893f01f2022c69181e51a56014c2c58d4106060b940f386b91a964b7c68c83c907a648046899233052a3df42ad8231038a1cfc09a813a83cf1f443e6872a83cb022c1e48295009a477c26181c50d762c82034c1b90da2001400e808b03721a8c365867b0cfa34f46a386f70f6a34bc2538d34800b06e400280f9127e01a425281e480d3001407c893f0372079c11982f51d5601a4255881e85eb12b44b1423398da19ec36884ad0dee3b220f3c00501f224fc44292d103721a8c04587b50d96011433d867d00ba397477284ab1faa13946c04005808a06e40458005095612941e481e6822f3924900858b022d079e0f381c51c91079e900858b022e071607184c2822f3ad474382f51b45038e01e840107de071202ec67b0cfa3b9437b8eba800b06e4045804d0466001402e86bb103e396202ec0051c8a4db472e838d0d321f3c3e583550ef2155c2a68dc10c963932002c04d0d4601148fa8369127e251c91992d1000a396435d86b91c8a398496f8cc51bc639340f3805d1b2e13bc35381171c9101769198f7d0ab60174118932f01fa37040e48078800b038c172863b1b2e0cf40028e48867b251c9688045067a42dc0898d62867b01d400f8117a16e358a002c94725a2250436c8699008a1a8c11a87d10bde100c2f285dd046e0cf426182b5022e01d4002801f0042358c6e081351caa19ec36f84ed0dea198472284c11b7e036c73087431cb9045e07e81171ac6026c2768e4500c203d219ec3531b8200840908074846701140dc86a301160a542c58233067a3ad409183a706aa0d4c7778dd70cfa008436691911f390e9e022858b240236c434c86a323ea1f442f784030bca177411b83ab1de236fc74c838d1faa01e46bd81351dc21d2449f92331efa063c6fd805d074d0eae022858b240236c4026877b25be1b146fd8061074e35ec1c68fd4874f011409a809b1dc2479c3a48141128e375c968802100e90cf60dc86d10372022c351804523ea4804119804d0d720cf407182e5071a0e9c96f8fd506d224fc9198f7d0ab60f240458295079a310c1d58d50879b35641d5c1350e7d0e9e0228fd506d236cc75f8d85024601d403c80210366376c1a9813500021d2449f92331efa156c0c78dff00ba47b219ec04d0d721aec9008d9f1d463a1c96f81231bd20e3402e80451faa01d46b58021013616946e34233808a162c0f2894725a23f54119808b08020fbc39790b706430b7c1e484c284671a648be8d7a83cb1b440dc41c5a16e30a416f41b981160f2414a801d1a72130c71681511d220ad401e80451ca210041f781b91aea0b7c08a8c291dba3abc24f8fd5105e4934230831a83731a6416b917d0e7d054615a804d0d32011472886bb1daa05446ba917d1d5e048c1194151809a1aec76a82b5008a394408a8232825b1f443e78d5681b3007c0108d54811700746ca407b9c4e1bdc71840699d1a3b2c35d804c80473b142528d34803b0a2414982a500d2022c03d8549025a0ff41fb8391005e10043e785e50f9a17ac01185850f461a6423f86b9060e04fc00e8e451c4637a474c8e8d06da0bb42538c9b1d0e145c2cb8c9c803b128424e8e29003a0f3406c413f9ce21284735412d8b5201347f892e50a9e04b47358e23064237a2096c5a90a9e4b9424e815107de0ff41b086b900460fdc2dd84670d9624fc07c812d1c82387c73d81c50b1504b606c8e1d1bbe36f471b8e3b03720cf422e8b0281b3014c4958de30b1637ea03dc08b00d20a941498289052e04b403d85e50bd6163401783ef07fa1a647f8847f25ca14c42a7836104b6036409f8e7f1c7237fc6ed85ed1de504fe1f783fd06c2008c1fb839103ca387c6f28e6b1b8639f41bb8565027e216c651815516d5079601181e51bbe388c6de8e3706e2159419e8ca283cb0dbc0f28dfd1b6e37a433e833d0e86257470541e590d2220c49181e50aca0c8674f85ed1b8d07961b787cb1962331c65187850ea6376203dc02300f63a347f88e6b1c4637a475185631962371c2ab87be825b022c2f285eb025a161c2f4412d80b60a4c01783ef07ee17740f284650d3248f417d9163025a02342dc82c2825b016c04482c109263e6c09642fb8d3223120f2c05b052600bc0f2808d07ee016c1f784650bba4d648b182c30b6617a2161ce8b1c0e29f20f2c3f705260fbc2ee8089025e119410b85e90b62076e160812d95ce2fc410e8b488117022c44384010116013435d802f0d3211fc91e8293241e0a5c1f781db016e45f416f812c83b72c84096d1fb04b5022e1448293054a01a4045804d0bca17ac09687930b0504b60178ff10a2a153c0ed408b87ee0ff40458393025a07940d541db805e10041f783fd0d3211fc97283612152096a096c3fd07ee0e4c011840107de1a6403d8e6b1c8a388c7518e8d06de129c74380b722fa119474a82df1ad6116c1618c7480f7128424e8e291ce23b3400e8053079a01ea045c12d009a022c72284a11c99022e017840107de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46720f2c70b24f1078e384927883731874218927917ee06e20e7c42f0e161f9a0e2c42f217906e6385848c82ef1c2c95a41518e4a0c2a09fc431043103d620f80f4823b186c96541178ed610ac1b0411587860252084c40f244503fe20a884d0ba903d619183af06c1038e31180d98a06249a05ec6251cc5022e908864280f7179c326406980d243aa03cc62d0b0901de308864c80eb1a0c1da4073883e3fa2038c4b523e501a687e856520d9012e025865d0de901760ac815516b1014e61e8b5302ae2bb2026c0ff00e10126211891e807b00f408f810d1e3100f67ff81071e91008e27380db043100867508b9a803b148c5ba9328800b13cc4664003854a000c02686b30d6e001457c832f1fe2008400e85e507ee0ff42f5802320be05dc97a83930b0600f40248d4b09463b32024c0491a6a349c68f855f03b20dbc5884049894639c471481d5117d00f66958ea31d1a388c73581d7117d008e1f785dd07fa17ac3b880490ab1000e01e8021003a001469c8e910a962be48ef8ff10946127c15a832f098214c40118eaf216e153c6ba8dd101b2044c10481c9017a000c429884080a3194c7568a7c808f394c93f8a7c807f1fac3548a4f155e0874531403d803a0084921803d094a01dc697403d803a008492180771d0d00860028af9007a00141f783fd0a96477c7f88079012605dc01f80211c92126c72681ef00b900860108059007a00142a5804d23be01e4049803f00a23fc402a805700a6011a028ce27093638a40f78074808f024c1fb8401060a0ff46c68da3093612746d3804703de1eac2d786b107220142029c03f000a008401e854b009a477c03c809307ee015402c805707fa13bc6f684f51d6a1ac4023806900e500fe002801d004200f42a5804d23be01e404980551d0e367c0298e910d6200fa03cc40107de42a201fc4f11d3100f6002840107de00f4049812f007e152a03bc00501c6152a01ec3f70042015402b8059003a1f4420087cf07fa08dc01e8d9f1c4637a40298e910d1a19dc1828e450d660bac1cd8ea306ee2ee2029c02100ae00746f480591c4600141fb83fd00d239ac0f7805280d30e741b68391171d00f601081b3065e015c02c803d094201cc1ce80750a8e0fbc1fe80691bdd01d61f783fd00d238a2039c3ef07fa014c0f7806983d60176972836080a700742ee85eb027e3fc42368654807b008403e83f700aa179402b8059003a001420085eb060a00f402386b30d6216341e580531cb213d46cb405387ee0ff41cd80511bf613d46c6405180a6364c6cc80511b65014e0298e1f1c7238d42b2837105de326a029c4f51cf63bc4028c5651889011e1fb8401060a36ac7288e2d05d6011c1e18e72808f37cc71683f707fa0a3c73a403d87ee1004010805500b20c1403e80050fa21f3c11b86770d1a094c728916b15090086002802f01220fbc1fe803d00422be201fc0b705bd00f6002802f012217742f58af905a63fc200ec01d007e00f2010d2e5004100fe0028a4908020fbc2a590a923bd0076023801d046e1a6401f8e2d000a05442a54047895612b402380050fa217bc20185e50bba08dc2a5869915f201348ef8ff1056a00fc6df832f0d361aec260853100a2014c7658ef10a9a3bbc3a1875b12ae03e496f88871bf5014e026869b0d9601148ef84c1000a152c15a8941127e1b6407c9335090a045c2f282370bba1f442f784030d3236fc37b80011d924b7c4438df680a301ec71a86df11624282023c00515f23fc43b8805c807b00740028d3915f23fc401e867d0ee2351a01ec2370d3217942ee87d10bde100c6df8d4b000a152c00e8d3908020fbc01e8d2f0dee0a6201ecff10a62013434d800515f20cbc2538d350a9a351c3a1875b24e6416a010d31303de0d8200ec2370d1a04b2002c00525d60a940108005051600746958e91095612b4743803d1d1900fe3e887cf0d850086002802105160a1c01f86970f8500fe002828b00420a1c11b87d10f9e2ae433b4021800a007401087d10f9e1a6492d8d41007a13b4697403d800a0a1c1f783fd007a3fc2010c005050e0a2c1f783fd00420a94251849f1fe23b14757803d8a9a153c1b081c480431294368803d000a0134360827304e209b43e887cf0d32496c2528047128e4b440108e5909da392485b8d6303aa01ca010c4a50d4224fc91981e30ab6251c9688021094a251c968812303aa01e2010c04700a6007c01080510316047c03c81b3035a00fc0a090b71b9901460348d8500a23562034c06900a242dc75f405380ee01d40d981cf038603f408a8109007e014c034d0b71bd9014e43d81ad01ea05046c4403f9aaa47b46ac403d800a1f443e7869924b600f41438e411cf613b473790b71852359c1a58e78800b00740028d1f011638740dc840107de1a640298e23007e389c37b917d064100fe2f282370d3217743e885ef080636fc71c84ab024601a471487b505f638dc6de87150042251c96886a500ea377c01f91da80d3048c255804d0d7638d440f894725a21552029c04d003a001468f808b1c3a06e425280531c5201a471384ed1c6a1ae471c8d01198901a6002808b0372387400e8d1f00a638a4252804d0d3601a400f80211abe36f426f80db1c6e254449f923303c63314373855b1c72377c1c481df035501a60028e1d003a347c08f80050116) (ReplayFast.packedGroup 6 0x44cc4c9874f269627ca3a7c4c1101221ac4ec82750e9d298e110899293fb27f453189f495171f5429b4a638b7a298c52442fd928a0bf2541c7210641298e2de8ffd14bf26d4113899294b711c403784b093fb16c42db85bd0b1e27a44fe8a49936a08744e249fd93fa240c484890f11d20a9423a8471136a27ac3148569037a140425849fd8c2217fc23a8539029a1d644da815913b527b65ba853893bf46a475e828e93ab00c402d808c93670d5429b49a189ce003423f47d18fa211f24cac6090c0628e24c6c945122215a24b5ce670de225a64bc88f10999258e48889050a7125860a681fa92bb28644cf92e11395170e58389208a7b14f42e1853e92b70aa43ab89e318712546124827e928b11cc23a88c89287059c1d344dd89ba3a4a49bc4311d6524ce385873a92570abc051417f803605fc0c280c51c4924962168216923b0c7c4b548058682201247bc7431c1120164ad82468023004440247eb80221faa2b8c0110ae10fb600883ec8cfb004433e4033802200ca335c0110cd50e9e00883a6819b0044066412d802204b23a5c0110e95237e0088e32919700444b0475f80221d7a45fc0111b9d1d26008874890eb004443a471580221c523cdc0110f35053e008814e8dfb004437e475780221d5a3b1c0110ec5204e00888129163004498f477580221dd2451c01126bd1d960088764910300448e140c18022030243ec011238121ee008891c831300440c44677802219da00dc0110035013e02792f08fc70fa43f182b2909b12d43a046a98c32359211cc44122e100464ea86a90472004442689de90b7183c465484d936627b2422c42903f921061e58a5a87eb0fd42f38802907f106473386f1211920be31685b1083920ae2fd90af0ba9207e92a85f2902325dc4be88ab11b649ba402c617238630aa400c80b157d13569ab84d48dc71cf4371873e8fe71b74017c2a1005e0a72105c329029501d603a82bf04151fb6301815b0a751fae30a87691a9e1c0c37c87e90f720fa436a89690ced1f46005849289931bc426444d3813e134c90a47858a2e19423c0c4310fd911662eb845889b711fc24084db09a215042f941ad801e002c0d643ed840603041f6477d829a08323b9c721255519f62dd92ab077e1e4438e87210ebe1ef22b8c67d0ed215c23a4c3b30e911c061fd8ede8a9b16442a6469d874235da346c69d214119861df868c8a8f16ac2a344eb889a1982200c3f30801136626c84ea87bf1c04422433788220cda199c41706650bc617b82f087b70f6c1ef4753840638623a4c44910550f5e314893686cb3a4c1b2433187ae0cc23a0c62713291c7e20c88108e2b0ecc3c042d38b760b4a0bcc17d02f11bde9b38e068deb0efc69d440188022492379c76913011b9e223830c8dcb0aa441f46df81a627f2177c2ef204e0bac87242fb885a0bea368c39f063e37aa367cf03084a18740bb88c287030efc1c046cd900e11ba03dc5df00f51b2631793028d870c7c6bf42378bf608da35cc6250ff104fe30e813e84730f3c11c42ef8e2e0c0c17782ed1fed19be36488328cd3150426b40118cd2004433784808ceb072c78e41d98cea07340eb81d91e3d19d633a8f4f03963c9233ac1d5039240ea339c6b90ce606f40e4902c8ce71ae479281b51e6519be2db86510ce619bc33486750a2e228a35cc1cd03ae070478e46af8de202a2354c3d30471169e1e985a686970d2c91b46a78c164782350c77f06f91a6e24382a48d1b068c58242398dba08e2340c6311ad90df618f837c8cfb1e343c387751a9d19ee37c867b1006175c2f191b707d61bb233dc3e707e646dc2ed86ec8cd71e6c90246618e4a20120e9c30b03a60c1232ec50314ed0376009800b01b9195e8ef8324871f0a241c7436186460ec41b046558f8a180446445cf898e173c29c44fd8c4e142424384fc8ca71e343948e128c970c3c91b463b8bfe13322f8c5bd0b4917be1e185d48bdb0f2c0fa45eb8c5e3f8a1a5c34b11a9179631887fc8b5f183c31686491a9e1da415d8f468b5318444b745a7811207ea2d2c61123c1162e3f485d70bbe20048cf814e8aff1e5c0d18a9c8067026c019865688b30f9c10b40618f221162026c06109250106020801f009915c64b68d4f07d20f9c90987ff0e421dd22aac791240d153629186210ad1151e316857e8a33183428c864e89e720742db90be89db04ac94844eb8dca027c25f44e7892a19ac25f44b78c621e3c3fe448d876647e2236c54f03c23f72232c5b5092111762a791f68807148c1fec60113190f760fe81da879b00c423e43c3869625c215dc4dd0575086601d930c805b02340168218876b129c15243af805a015c85343ab871a2ec2066c0c301990e9e06491d680bb48ac78f81b51e59014e02e80528737003c96143919d2e301a1c6cb37044a2e9a1b7c173245d0db684c92d486ab241c47740058c521f1c29185f70c8624bc4bf890f0fee1fcc2b383dd00090d4e217870b24390d2e4bf83fe867b1bbc93c43218c5e1ff2181d0031be2440a17dc0cf05b10bd64038e66856b108c04c429988821c6c0748afa852b1804291815913190a3e5438da4851702246ce428792f6163c85541e7885a079a05cc447017109ce478893284a7121c27b4237901a2a3a0a8c44d02a108ce47b86428463107c223929883d7033c09b41e7819e)) (q (ReplayFast.packedGroup 6 0x2576406862892930294067894588e627844ec89e7101a25aa266c47508e211cc7f98fe50bae029406789f313b2279c37884cd11d623c448789791c9e0bd43bd8fe313e924862fb85f91455170e07a8a370b862842089c2fd01ea186c089838717f203448c391a9023a27bc0a689f313c22034473c47513d20ff44ed411385fa078c089834f0992264c234c22d13c1044e4c989e9099227cc7f78de713b618842ad84710c52170c3aa864122f23adc74d84df08d235f40898d428c53180454d45c38f8a11d423986010eaa170a2b4c47508e617dc4f642fd85fa26d2119c23309ed0bf64e284c905fa187c314862108e6239c5fc89e913ce185c2fc91af014a15a4468c8d10c85239e114899291a309cc26346a7935a201c4d7462993d20e644f98807195e27d230fc22b13c1180e4409034899303d44f742fd81ea27bc26482fd0a62156c07a84710b7e3a242348d310bee11d423881bd0392258c2a642fd8bee18a43e3847505f911a602d8ed324790bf6234898d12060bf22c9c5f708ea46a47f289f3029a201c29c928f0c85132607a847313de27144fa82290c4208ac2fb899313c22fe44f384c90ad2131c26280a5235227cc37889448ad303d428189ee899311d423888eb11de243c48384c88a1f053408e44c98ad20bf60da8538838711d423988d081eb25244f281c301ea143c4c8859313ea133c26485ea81eb26440e184750f8e2524314861f03fe180c234890313ca164c17e85390a6e1dfc0a6815b0ea2277407a89da8c3f187c4e244558a2e115230fc6a70c1a187c4a486290a1e26440e184751fe62fe40a689e51326164c4738539136a296c48446a793ce187c4a48991038611d435388ef120e27143088ff313ca05342c985388d4f143c4c88473098e02940e389c48d43259c6b4461f838617fc4f389910386180478189f28a1f070c28786010c0617fc4c8861f13a6289c51881c701a214244d6461f9322109428781c30bfe2fdc4f3450f89fe143c3508a25124228a430f850f144a18a4328858f0c22273422a86a69243143c3508a2509fe19442c7899122de17ac9768a270ef618443e289cd03fe189c17e46a189fe1a8497689f509fe1a8430f894891cf26440e1847508e23fcc211814d0132239a30fc64f0c3e19442c78991038611d423884550d4e27147f98423029a4194473c5391206243c2b3877f13b91a9e3e38991038607fc35382fd131a110c1dc90650ef6062c6a946a78f8e11d423981ff12420bf4483877f0a72055c4dc46a189fe19442c786a70c221834350860f09fe19442c7899111ce189c2808a33146217ac3e2877b05f9239e287850114591a9e308860d0d4213fc31589c5038611d423987c71242241c29b87510a7205344c8815702b61a9c17e877f08aa26dc07a89b88d4f143c22a89c08d4307fc28089ce8a87257450f44c98e2e1dec2a1446988ea11cc3e386291199070e2648469143616dc23484c9038628843538a1a88d3070c2348eed13e9150e23a847108e6189c27b93490acd0bf623a847105f911a686689bf0a1e288c53181c3147645bc51c87c508d227444ca81ff146a018450a818f0c4e2632234c1c30846150c51d85eb088e16943d784688a8716dc2d289f4887f19143088ff3038e08043e684cf09a6150a0e1c9911292070c473847508e227944f489c502fa108c1a789db20ca26d44ee859b031e10fc35091b30ad1252628789ea91cf143c31489ea8387070c8668990838726444f481ff0f8e143c23a847108e60e642db881d0ca2187c27f89eb13ca26d44f9859b0c122524464818f11ce23e448889dd096213dc2b383b903861fc48884991899227824a4c7c70c522632287c5b10a1d25168b089d891a317fc1aac4c706aa14e2374c377129112ee25d86768a1f18b403b8a490c5a132423a8473150625144c887c70dd2272c50b8a1903fe143c05784c711d618ac46646e9932225143168a4915061ba40ff89e7015e1f1c23a84730c56234432888f109fe131a374c9450dd202544e889cd01fa43341e283cf136227240c1809300de16840ac8f24932313244f086e713e925163168a49128a266c8998651134a26444d791612436265c05a8016933713244cd4945899225144cdd133133d25163e3862d14922a0c23a847108e644cc4d289a31322140454f81ff0c5626b44a288d111f223c427b84c5098e1c6c37786f1014a266c8d68996950717d43264a498c5a10724c6c47508e22632264ca8324722a0c2648a4895531cec3ae875689934a2426489e70c221474549c0d1023a4ce428c4a8389922a0c54989a50b7a089c4de4a93950616c454185b7155227cc54989929553145c30687090e1e193c74289c695272a0c2de8517152646244fa4a93901211c44f289b500de142489085e91ecd2a3e01b917895071e1426489e694b723a452d49fd8922124c331800b08fd13264fe8a8f099227f42d24a6394c616842cd8a3494c726fc2c989c094bf12448128a8289931324549474f8c1619242f0876906ea353a264c4c90e9e1474531933b138913262648a930a3a297a549c9fd0ca113263a789f515264c2c8e380a513e620244f289d90a02132254fc60f0c99240623e847b0016240254dc47524812a5e2c982a4952727f4547d13314c627123a7c74f138a2924110923913251d3e4fa89fd0982) (q (ReplayFast.packedGroup 6 0x1ffc3c386fc905311248c245938d821e8a135c221168d020613580811b39021e36e83d3010d09fe1e986dd0f82164c3e187471af209fa0e3c1c7182d1e862fc8cf88cb7037493841c7838e43340e387a10cb61b245f78455105229ec1108a7b113621445a3489b980a21ac5d748518716209e8e3847c8cb72fbc32d822114f5196e5f787a1038e209c53d85bd0ca2145c32d88299012306232dcbc30cb63012413c7a1038e17c45a347a18f421f6240bc6fd1a1646723eccc150fb22fba1c5c42d07151f661168a7a8f9f0f4493447a1a19a071a2c0c5810f810e0e2e983828d4f1c345b041c7982e071c57246a18dba1eea0e3c1c7044e29ea34cc7cf23fd026604c88168cb7187c60c462f9012187a0e3cae5038e29ec10d8b468b4b108483244d38c021d546d6443f86220a9c38f41c78b4a29ec5f781c710a210fc052814d009218bc8b48c1917862ebc26980e9054e2e4c44d882717f601bc28481268c5f30646028bc30c0a24a428284b50c3e13ec5d788f91ad222a44768443012a3bac2658be3073a2f4c3ec8d32852f0a5c39f462984ea485c862433792e61f146f092350b8e0cda30fc4fb11fa0ffa2f5c807101a33922d2cc1514f608a457244d3975e0c445e1443f90a2071c30882010f9a18bc26785eb25da1694269843f253a17ca2e1c6f11cce12e625c86d28b8318740bb435786ae02522c9c6dd12a21f022c5c757061515e629586768ad3092492941ed885e07b423d8e931c21150e34a847a89931b543ba40998132132410f822513c243344da45378ebe1eec36d8d290ced13363c88c830bc20cac0d792ab0e421c743ba8d5b0ced0cae19589fe88eb16d456f82850ed60f2c3ba87930f7911ce3e58c97050a10ac3b585d90bae1c0c37c858b029e0fc415987fd0e421dd21efc5bb07960c943b886990f7a1f0c0a786570dba1c741ef854a88d31fac38186f9069f1e4c3c4867684e71bbc6a740f58e3a19ea06dc7a109d5026607a89ef138a026406d827285fb12dc35d88b081af031c06b801a81b7036c99d89f28467165c15240db81b617ec17e834f238e4c2c05289e1128a034411942fd813209ce0b889e8846708b44c9421382e605a495983a7034201f40f941718b3a0a9206dc099136a168c4f24099938a08cc264809902e2036c4da88070c4a17ec2398993045a27841a789e90c52276c7f792b313ce029428888d081b709cc08e85fb100e084c10880a5019e036c4a24213823a108c214821313b618a44f44273900e09cc4f48629136a05cc4ed427382ea26d20b8c61f0452264c06dcbf90bf611cc06d80a5019e279c4ec86f112d20bd206dcbf913ce46bc30b862513d2140c2c94099813213244e2817113e626d4114899317f2036a0e1c2730c85036e96a80db264105c604c84c902e2287c11589c282e3026411984c9138a05c40f1880b0c4a11cc23481c30bf2190c49888ed05f911a628181c3845626f20b8c4c9138a05c450c850303864cec50d4171898202644dd84c90452150a04cc475138a026496a90cd143d02664e2847502e2026450f84312642078c9424099813211d426689f3138a0f4423444cda19a287223ac4c9138a08b44f989931d024b844f489e7038611c628682a488d322c42da879315dd0f860d187972609084e30b85fb1c8e084c05289448467271404c836d13ea08cc1f08caf14390f8637389e0846727cc07a83e113de17ec406846913d611c423984b70e2e188c281823288d327ac4c989e7061a0f9c0fe43e181ea08b44f743d99cce0c3c6a2436d886225b45fb934a838717e423981c305fb380426341c388ea23bc483836c82271c8425b4099938a132408989e705fa044c26683d90132144496a814d02ea46a405281c313d10f6604c89a50a064b540a68175134e38040e1409993e6170c04c83d909921884234899f134a203428184730c86249c498899711da10b495f84c687b302644f985c301ea11cc7f280a507b226ac51783e10a0a131a1f0c0f5069e28dc23a88ef120e14dc3a887550cb628421ecc0991fca02941a789f30b8611cc31089e907b2269428184c711da02e449886a70c850f662e189e71fca029423a84730a22131c47789070a6e1d443aa865b13b502664f9814d02ea05cc35085c10af202944f488e70c42108c2e187c508ea11c429c8569120624141ec83e1121e24c4727854d01322a6c3218511141d02662e184750a72243441486410132070c5098a0f06e24aea473c0f5146e28bc28281c28d4303d44f7817502e61a840a685c311ce269c1168a1a91cf188423a8539120a24c44738a9b0c8614444ce48e7901a2782350c0f5145e2864515895d141d15e64f985c10af2279a2e0c17302ea03d44d589a7133a18a405c86a68af3108c0b98175029a170c07a84750b8228dc50885390eaa241c4bb85791b5a281c37786a08b8305d4288862113d2164c4b144cd82260bf407a84cd069e3a0498585c10b8628c42fc8a3e8b8703d42fd8605145d170607a85c113dd067e0cd819f074d17064a489f2899b0bf408984cd0b8213244f492d52352053405284750a72242447880e513cd170607a8921146e17fc51744cd81ea13342fa85c10b8e33d48c385c3147d13364f984cd01ea27bc0b9814d11ce203440389e112c702e44fa44cd93d203d44f784cd13e6252495989e113b6) (ReplayFast.packedGroup 6 0xcaa0c9c0fd03250bc63e382f0800b164400244f38c1613ca2d7c5b70b5d014e0d98052851f4cec147425f84be1c441158ae084bf097c4a9c50317d524b658a821f16d91d9621587650fd11c46281825e8d03140c58b40e5814a0392337ccbf1cce31d2234c5f90bee2c921b5c4150f8a167c0ac8755114d0bfe2d684691a9d097e1b5822b0582394c5708ad70c460bfc574880d04be2bac1ff8983131225cc4858e6715aa391c571864ba43e0a9212fc3c10bca2b8c18683f3081e203456d825f15b24a5418f85d50eaa0f644bb8ad51a420bea12fc113096e1c742f28ae30f1e2b7c12f8677073a1b6c496425f885218c43c7880d0c4617e41ec8ad50752033c108814d05be163c321893111da24148f5853d0dde1d4412f8ad285ff08ac72982ff2352451457580a515aa202c1ff82a7061e260c445833d1a191216205864a87b3103c1ec436b8cde335c1608e5315ba2eec5f58bf30c460dac5fa84410e36201c3fc8983131225cc48582f50c862e9c2cf8e4717d90dae33782c11ca62b745f98cd70e2218c43c783c1061a0f9c1b58bed0d0216b40329281034d0dae25b8717061a0f9c1e08bdb0c621e3c5f584b50c46394c2cf86c3124e190c5e58ba7125e0ea4067894f0bb208444a984f702da039c242858d06d604c2388cbbb0c7e0f041868bdb07ce0fcc21a85e517da264c5e583a1063e10543aa81590e220d1c15388ab174e25dc06789629327044c25b871d0f1e2b7c12d86770db61eec1e48b9092c73fac3f047118f8a1d541d0831f02b2229a337c2c125aa05348d480a5086249e4990896d0dde1d446688add17d62fb4369859f11de241c29f4417882e07fc18f866e85ff1f2c31884b7058218748d492d526ba0bfc4c987108117022c1ff476f9d9e3282247c5031555096e56f876f0ced04fe12d8039006a04fa1a8c73f0e761b5469683510e550c0e4b187ba85b7477c24782da85df0bbc18149538c4644021a8c2ad12a5064e00383510dde064a150cf3b0541082e018808d00ae016c8a841a5834a082a37fc7890dfd26d64d885868dff1e4c3d486fe8d2f1f0434b87c28dff1bfc3f349b1a176160a02fc05f00aa0a82101c20323a926be06e8a0c921f2e7c4038b9c8d2f1a5c1a742df8bb20574852858285b30b7c34982d885570aac4874413882a104c5b949ad896a17e407291a3098926ae36e83d31b4126a608980f50ced269e0748bba934b0ab433b4263884e098a1b2c47b0d2a0d92032c5250b06019497444f98c4612d428184f89347141c53a40db8c62036a4cfc5fb0bfa2dca2f2c5ad0a4a18c43c786810bca464c2c1499d8bfa17dc5b7499b8b0e160c0d08864932f3fc416e499587021b7437a47798ef21ee24c9c203190909161228a61149605545504991885a458a196c991065a4b224c8c66d0ce24b222bfc57f25d619820aec5d902b92636376867692d747244c0434d80060d324b4c7790daa1ee2196c32d1351258e3318778849700340c2813e81ab035412582dc92a306844a848018bee20024aec5f70bf2300a400c5f919ed13ae0f28bf285fb1d5460141698c6a05a4169c2c3219a014213fc5250c260b4a0b4c16904fe4554729416984fe05a48aa84eb05fa20049888ab289d709fc8aa822d085a13ac0f2879997ea201c5f94169885a09fc2758799042a29e48b48a771dae07940b48a7f14de17544bd895b9216205e152879d8a1a487a3ccc42d04fe1f3c4ad44eb855218c4226872509d61e643ce881692b708b48b48beb0a2210b410a8bed04fe07945f981691796256c9888bf492b718940b8c171105525460ce801a92932a044038a7e924b2bac4038ae884ff249413f8945812a0f3c7544169952a05a2492d0cd04ff394c492827f128a0bf6406880b14fe0bf45404945924a29ca13fce53071605a413f45ef8c46140c41542fd87160bf213fce530b6a2494216821503ca17bc3188c8314e629e45368a6f14fe29c4701827f1ce517be5408a7914da29bc2f78a7e924b394c1c58169124a18fc8b4822d17d614442168e53042a16d45e58bed177610b40f28bf3100e1d545fa83c1096e0c341f980f701d2404480e872f04fe30e2492ce53071624940b4c17302d24acc062801b034217b62da85ec924b08b4729892517ea0e2c4a28bf305fb4b548d48167018a006c0d0878f05fa2a724a2c22d179624945fa916917d610b41168e53042a2fb42ea8971129e2eec31885110f1e1ff438b862301d24402492d169045a2fac30f8bba90031fbc0f2880092431d540a6831f073e4732487c0c50146176c49246c387421b0a400c90f101a2002487cab3100e2ac21b7c42d06dd070e0e186d291fb0fcc9418c388fb3026c86681c70c3a026c781817710a11e6e26c8da88f031e6c0ee426b802a002c0c24265a63604d43c0409b94f6026c1358bee81371f640e38a7b25aa46a40a680a511fa06e40f192792642026c04e86ef0ea22fbc1138baf180a2b9497e8e8117a630342ff885911de23d445588930da24c9c5f18bc304ca2e6247ec1c7249e1f62473c42f0e16073c4fc875d12b502ee13680ba8cf71c9433d93030bae07743c6878711361dd46ad48d193f2053a44dc14f1c25214699d89de907b0cf436943359116102421c82a7066a36e2388c431150e25b40c246ff8e221bfc33b4497892e1c9422686dd107a)))) (q (q (ReplayFast.packedGroup 6 0x79407a843124f21c0c11dc66b0e421d4c46f87750d3232b4125823a8b4b063c5ed45838646112c3c892ab0766077438e87210a6e018e2df806284bf119c12f82510b4a160c54387988b07097c23385a504a217e401c879917de2f2c93c9321267646a4377875117da02946dd85831211169612885f900721694775843588464194024859923764a0c04a8435073a243c1cc932125aa1d440a68b9f171a2e245c58b8f172e1f1c208831f054e229a2d2d2831731044636e83bd0e7a1cfc371870310261eec3ae81111a7d119e23382c0892f10ac3b5828507660c8c38186f918ae204c3504467843e4a0c59a444599421dbc98443ed8eaa36ea1a8c5eb19c5097e12f870b085e49e450182c11ad24a0c1f98d90865b16940e7875d0e22280c0e285df0bae10bc38587cb12662d8439f8a091b220d4435883f3001e0cb212fc25104be1e6423382291291097e12f8395843e2d2a12fc251100e097c3cc846707290f9607a87810e0646da177c0f5038a073c2eb89f911a21d743fe87210ced0946115825084b31c9424b92ab13ad0946114825904a20b048d480a500722fbc2cc862124f21bbc4a985f90385094601c825104b22fbc2cc862112a6270a12cc03904b20f942cc8caf17ba087c1778b4a87cb32bc16f42e7831e29c2128c2e704a229cc16081431721094617382c114e600e4723914517962fbc5f6829517e503063e6844d12ea0aa42138151238a03b41f680c104a224d2173d16104b308ac12c82e7045229ca173c25905ce0e561148a8085cf096417380390fb208a41ca8eeb14dd0e5611484230d3a419453842e784b23ab216fc21f168d0a1e052883c84b300e414382e717de4d345fa82df12a62fd42cc85f90c8624bc4bf846f04b22f6c1f289c285bf166416f8bba85cf0a1c16042df8bf20ab6281808a850f00e414384231dd641948dd8095250606ac1f98ed9055a2e642cc82df05ce0e5460f42e78c3a0b9c843818f171d0e565f3869d17ad0b7e5cf859901b22e8c34e8ba4800b140c3bf8004850f087c01c8eeb012a0ee45a38b4d16761a7459e42598092096467642819a9e1fac06dc7030df2204a031c7c1072a0e4c36e86d5050100e601c8ae1045600e44e08bea8073018c06d844515ba00e4405931115d500e62228e5300c64c4406d844500c600e456e82c125aa46a40a680a526422a1c93c83e50ea22b643778adb02ef05dc368403995d62ba401c8ad51cce25e447886f10bf2140c8f540398c4a2b742fc8503058200e4067842d03ce0ea410886ef117e175c16f82871bc1111606d8063088a26b437391b9124926b6031905700c6036c574915515aa1bc4733897911e2012456080b50da518ee34886951e95167e29589fe89d72a044058a7285ff1c8c67742fb954a201c55140db81b6018c4e280491ca50b66224926284f3295405a8a6a81b7018c98880db138a27042fc80630f321c441f28a8711624c8493c87230daa1d44377873d09fe4b540a6822b17b62f2c5d383a1063e10441a391eb0407234c45741d384f20c2206dc22b01b627044e285f900c64c449a189530c86167c5f682ff1c8e2fcc5d3817f896a399c37891f281b7036c4e089c500c624c44548bdb02fe2fcc275933b150e4c845d38bed17961d441d089be82ff24c44b98e67174e10b4281893111da26b206dc22b01b500e62248201085a0aa4067871505f6074c1088003007203bc101817e81b70b644e085f901b6168c5f440db80c6036c9a189530c850b6611582d887cb10c430e88b10e461b5413b83090e7a04ac10b42d9926225cc47689c51382018c25a8259174e399c5f9933b24f246a45f686ef014a18ea12cc449040210b415480cf03ce1c5417d82d90d32084437e803907ca09624e4c17b02de0cfe07680ef0035074e2248201085a0aa406781e70d320b640e94265867e099417d47998f32202c4068c1e938b270416049c397e6249c5d349c180c611148dd89ba937f0c7c2088dc884bf201c10f8b4c80c7097c373806293732b8410f8b4289731bc425c42efa2c2038c59b406380c626e41778bbe9373018c60542ef85de018c12f928315e90bbe03182ef100e270460442ef93820bbc72b862507fe26244858643069b141c15242ef8b460a920bbc5831159018e12f806325062e2a031c25f137210948328177250602544dd861d24f24d748d4834d137e0b9c39784ed0c7e018c17749c184be4a0c15285a319fa26fe04a928302ee1094832861d24f24d748d4834d05ce1cbc2768063184126f62ce882a9373097c94189b915a526ee9418cfc9373097c94182a50a1a168c4878b9f0bf2189404549b7959e088c52848fd8de202d425c458391e21b4a2a8c7c90595119e8dd83f31dd60ab694182ac869b3bac1cc84250c3a22c4147809526ba4b5436a8793002a0b9c7d7873d10ca1622156c423019e0bec71e8fe482ef10940e7870b140623f40e7875d02ee175c2ec89f91406109493e84671b220d343da82ad0b06154435d86769003200499d8cfa93633ebc108499381623a924b1cc1f1cce2ed2473c1350e710a8e8ef82a28dff0fc462b455182ee2bcc2ec85d713620572247c311176911062208ad686b3142c247434d885e1bfa132c359069900d601a8264878f18442a8436f878e0dba14ac5950529104e20484128e23280c473432b8f16) (ReplayFast.packedGroup 6 0x4334010419f88220d3c866819f081a337466a8cbd063e0db45b8883302b62184455890718a217fc86686dd07a6494c11f83490ea21f0c2c785b50a72148c670440d833e0d3c86681b3006a0e441a781d30e261ca20cfc34f219a2fc41a7819f077743340d98035072103d630c87090fca1d745fb83e70e1e03d40a78b510ced0db61a790cd022e494c628416b865205ac294434f866a4a0c5cd433586da076a199c6f90e061dd41a7859e804710c40f1861d004649e2171c6190e12146c3878aa90fc9033606682e2863b02248bf42e389d211e425e801a84f702240f9413f87461e0208bc4310c3a300409f40358d6200d413d867b063a0ccc0ff8607022e31dc6378c9308ea1ddc3e38c91191e231c64441178666181c0ff81d3148a02d419a87c70776022436e83d31b3a35341368bd50ed60a1423a87bb0eea1d3408b862b029a08344338c0f05c630521ddcbd507961dac14288410e060fc41fc83270eea1d5c5a78306866b19ec60e433383a62da41428c970eee138a18ec0350d62074c010832f0595074e30e843122c646a445889430e4603bc0e942cb8986494a0c4c0f503ba4c0c2eb818884f700d43588b9b026b022436e83ba806b2f143588135006a0ccc63740358d6204d401a840d0c0e07fc400827b0f8e10e418782a7016a2f541e582850dde0b2c4448891063a45943be8116806b00d45b4833388560f2c4b68362806b46a4977803524a630fa13dcc93197210ac9778b85016a0a144b686ef19fe33cc993889111a6131a09ac135176109ce3e582010c3a10c48b191a924f24c8416880f181e2113a09ac409065e09ec21c86b110020c3c153876f03fe181c05a82730f8e0cd41998897026a311c18f841711121bbc6a78c5e826b0f4c09a43d78e360f5a139c0b503fe0a9c187840908721ac4664831f073e201420b888904e633fa402cc6307a638fa3b7cb490e271024197861d0862458c8d49321029a029401a875124a60b1c3688c46867b1b44163c2a7061e22b4447833d059509ee358880104f60b1c24b8bd4858f2ec4197860708720c3c15380b5058e1f1c1998335112e0efc5cd81358112494c36e8fab1b3a04d412e882d0e6d0cd6187840d03fe217c19a820c858f0c3c15380b5081a036c67f883310c6223c163823f24a6318a13dc6b1176209ec5a492ef17a909ee3898b48833f187421891632352067c4a192790df21c0c45883bf04f5036e1df8d4f01b63472389c32f0c3a10c48b191a9006a250c38983810c3a10c48b191a9128601f4052814d1d0249e499086ef0ea24c9c446890718be17fc63085230a76163c3b7427b902609ea400cbc517621334400880508e62f52402c2a7061e102c5a480b50ae2303c4198863111e0b1c11f92531735200630e8e8125de10c493c9163264246a4377814d0ea20294993888d112222ac4698bd50da2330c26382a48e534bbc9ae93212636494c61b470185521c04216838b019e08443948167067d1e0621d8e048edf0efc0cf81f88ecb068c2da81f88eb316ec9858175033e07d23a9c07d00351ca604481308e4f0264675432b99061e4495583bf0bc2175c3948727065619dc3b38e2b0fc9140628082a48d631ac437fd28315a51ac656e8ae70d622b8408286ff0c222ba431485b723c22bac4048753085a1d6456b861f14851d6615482da8ea72024521886b15a91bfe92788508dc70a9c18793448d632b9c28e91330b6e14da350c6f11cce20e44bc46278c4e4c1a263c5ff096a1404263466b8e4a07743c688d884a7189c25a850104a5083e2ed820f119603b44954599889209a41de88131b1d15ae70a8fde87cb0f9424845379d26483439f416d88521d640b683a7042d10d62ff885887cb01341f1c6bb25d60c22190c25d06f5092e3c78320847749e438181e50c3a03d421882010f9a112c12583e504750df636d867680c71e441dc92ab088e1c84392871d20ca14dc1f4806286d71a14402425f8bf63782128c22b17d5092e07a87650cc6092a054c0a9040600741158caf17d505560aa8b6702b22de20aac15502ae32ca125c7210cd5080e00e824b0152080c2fd88008497080c054824b0c720942125c2030bf6007460442038496007405482031016201c604861d038a00e46028a87086a2faa128ca8700720074602822b003a2fac5e7869d2372110c5ef42038456080c125c01d1815080e054801d04063bac5f54203807200746028beb179e108c34e906517bd06be142876b0856280c1e28d1525061bfa054c9b9003b08ac00e8e53003a097c31a8caf00a10076233817904be119c65782510bf200e45f78599015206ac2d2864117962f6c1d0831f035e00745dd81dd054a409424390710f5e41d20d7ccaf03ca49e499092d523522e9c3778751029a029420884b5068e080c265401d8c8232bc5f984150f8a10f418f83a10b32188465785f9096a00745f68e47174e0a9c0d7877b06fa22d445c8837122e17442b541af995e12d420a831f074206bc390824a803b1f14310815906d61d541f1801c8497391c5d386f1054a124424390790e5e41ca0d7c7c5087a1ffc3fe83e70bae085c1d480a5174e0a9c3788c33099623ac459878306f20bb46fc40a9995e2fbc93a8caf1796112c10087cd049632bc5f98791255606bc38e872107522e9c37880a917da14dc1de8b908497)) (q (ReplayFast.packedGroup 6 0x17d48c383251d16428c5a54325855e17d48c385f70bfa0c945a242af883e0abc72982af083e18d433780a900722b5457081db02fa20540718a8715d119be1578635083e1dba26ac5a30b2e2c62157c2af02f33fbc0bc42af883e0abc192876a887f2f6c1128b3c860b0c145fa4361968a08945f64305844a2d32174cbf3044a2d2a13fc27f17dd0abe20f832f0206218c977817d1fde210418282af05d208e431083611262197426a864286c3222c4b98e5f045a2fcc21f8ba6855f3fbc9598d091d7a461c2eb817308520f2c22684c903e200ac06f808f055e2804410887526010c164318fef02fa4bbc20f832f060a0ba411c884106c213562c88bad1822255453c4361883e218c7f7832f060a08e417488190c4a4acc052817302fa4bbc21483cb09aa0d847ed8751047e0a9428986431262222c4828cc10cdd21065f5822d14ed19be5d686a717d913562ad88190c4a19ba182c8631fde4acc6848ebd230e175c2ec817308520f2c26481f100564b3406f82af09aa163c0fa884115be0c1226ac8630992107c40c86251fde4bbc26a809b0cdf0a9428986430b1619bc444c22d14d5135643192b31fde342475e83cb02e613240f8802b01be0abc96691870bae17642148adf0b6a17b4182c35d18e613541f8830490c7107c7454861844608b45b745138a26143453b465d8cba08b41ac481997ea08b454047e7815220623b5cea11d161a267f8925285eb12e417a407380e6195a20fc41f065e0f1486692690cad0dce1b986a68b1724bc498897f12e60e3c7338bdf180a11bc605438f97ce307c2378c1686bb280417f84010eae162c18483f1071e0d72264c1730852080419184490d120d821a7c725069e384a215c42b0ed61fa42ec87e70f76252c264485f8e4a1cea056c993015a2eaa428c48b0e6d2126998830890834acc7f78ebd1a1206c2132c44905520804132483f9656203458c483d95d2203456e4839965a202c58c483795d6202c56e481981862bac5488ada902b2b8c2c88ae481872b845748e6715a9028e15780ed097a030c0514807903238823a4c5fd0bf22b2235cc43b0d71127e24f91228d1333343a442578d12095a133c84904cd195e11c8eeb0cad201646582108caf195c160817d0c422b8c2c886351ca61dbc57085030c6a394c3b7880515ba2ba4570880d0582249c56a814315a5201654382c08caf3bac32b48038a062b8232bc22b0c6a394c3b7801d17d5195633386630f450b7e16f8ae48a672cac4038b2c88eb2dfc4038b8084733bac11c43fb8dba1f0a1cac73b0e7a1b54451435b872a2ba211cc38104720d6c04d8bef08ea14cc1128b47150e0fec9598c17175e029440686a08a6700745724475847230141adc239070200e42da847504b61e641ad8803007211d4299865502d215a47504655807211d429986351d1608941c68b4b054e0c3c41f823f24a60082299c21302d208b49598a7f14d60294350435b807216d412d84750f32200c01c85b504b64d0c23a8bf317ea0d6c1098657167e2fb40ff85f90a0612d41ff808b130625cc32a85331029200e5f580390c6a08b41c8821314ed0d6e0b48e5b14e50a8636e82a10e7908e611c8a4d06b62fbc3c5c80d182d0d6e52687990c6a09543b7877c847308e44028bee84ff08945a342398702293431a877d0f161dbc1e585b504fe0d6c12d86c1071a0a9c401851b0c6a188c41b8225061e2d3438d823901ce04e4010483797e62fd420c83ff130625cc3ee875100421b74145860904821efa416cbad0b3a2ea212dcadf0f1e044c25b871d04b619dc36d87b8900b08943c58b46900717ec2fe8b4a900304dc861813a8f1721143bece531fde3a2a2acc0a916310e065db82e98efa43343c58bbb045a08944068a6d16720ba41fd8fef04262f045d08bbf0ab22f0a12ac3cb0226095425b871d04b50d6e1e585b50f2e068c1c080890dba0d6c92947a98b6a4c5a12ac5b504a9084e2da82128f172eec5e3822525de2ce23becbb71dd61df456b44979406125a3bec22b1775160e1e085828edf21140ed474d890e445a394c29d005e386a389c229161a201c585466f925e24c44bf897308de19bc65d470f8b22165c665455d896a4d4c2ae84f68da74c9c3e486d28d833fc436f4085810a04ea353c40b061e30ba304c51b0271152e2c882ac864b0f2c19285bb22f602242a5424f8792093c61a45598b22038a29ec621055914a63c58d2889c7146c35344bb95f21b7a250cb1316621dfc59442cd8c121f1420880b5059a399c4b8897b0f0645948d843d78a36034409b434591460f5a15cc31f0822235c15c88a9068911e63c892ab0f761c74390875e882f1c9439e440d8a36034498e42cd8de202d41668e6685731f1446a88d70f0625cc15c43db912a0f6a202c3ff18390f5e8fe847709750cde19b88d687770b3c0ba843308090eae7b08e9d09423d421b6c03b08fd0d1e40187ff0bc2175c3d4855883db050492e419f868e168445788f30a7900d601a811586a607b201ac19f149a067c0d780350366067c54381da806b067c3588115150e0e440cf86b1022a00d45f8434f83121b04184419f869e43340cf836d03c60eaa1b6c34f219a067c63e81b3006a322a0cfc19f17a90d2620882a707ad067e0cf834f1e8a3a048668bf107760d3a0cfc34f033e078c384851b16c2) (q (ReplayFast.packedGroup 6 0x1cc05fc22d14dd01f60398897003602f409a81c3047e16d415280bf001601f40d0896b03e607e40a683d3172e17e42ce8407173902fe09a80bd0b6a070c44b82ad014a032405f8943074e25440f9814b034a022409483f107f226645ce86a117150ab605e85b50386225c09a930b055a3044733897111660c0418e83d9178221f45cb431d873a07e40448b968603062c0d18be1086e0c7c1cf837904ba0a2c5cb42ad912e4c2c05e81c3026a17e400d80730b3a0c04431930b0b6a24c449c897311b60ab418e8485178e21f45ce431d86420c745ce43018b3a04d405e81c30bf2006c0c581a30602218a190c39d073e2e3c5f3808912c2101a180c073125e24c44598973055a2f9c21b831f073e0ff41bc423f97ae399c378897912f623c448582a50466059c5e842338a1a17e43ce85cb0989070e44b8e8100364d2a0a8c5f90a1a16740a889310c86172c2e4835482a323b448285ce826b04d400d889700e602f4420815102cf05d481a803712d505466048bcf1cae300c5ca85b507a602243b281fb12422f7a09ac01b1082006c44b80bd25aa46a44a1807d034216d40fc83d3172902f644b80bd026a4cec0ba801b00e6059c04d8c05182e0cc410a903507ce0fac05280c90d4205445e1416782ce225c09a933b02ea08b481a80a5038608cc53f86a114d908ce44b813502ea40d40528073017a059c99d801b0b86395c17e82330641070e44b813502ea40d4052822d02ce4cec0e18a7f0972397a0e1c0bd089a006c0398897026a05d41988215206a0fac064815082cf006c0398bcf112e02f409a81751082085481a833107ce0fac05280c917be0e7c0b38151177e0dcc242415182a219ac2768300826b188c039801b026a225c05e895d17a6070c60b82ad12f6242c60288171819070e602861d08624b548d487e9029a49e405287510a0612d437784cb11de23d445588930da24c9c5f1832b178504d6116801b12ba225c0398621026a08fc5378a790b22070c53f865d1055070e8d4865d24f2029437781c2847f02f409a801b12ba08fc119807308e20c8631089270c862f5c4978939129e22cc46d832117ce4aac38b825305490c8618f839f090a2f1c5ce87251c260a2c3bd8320872710dc774423f826a188400d895d112e46a493c80a50dde0a942838597038504d6310822d0036257444b8073179e29dc60185230b2204d4604834d1055059e11f9253172904d696a91a9029a49e499080a50dde1d4429d8909111e4c9c0e98bbe817b08b409a809b02ce225c0ba801b0c6a20647408215206a210453f8e5f07d20f9c05289710d4225fc53686cd017a29c43bd83bf072609a47f04167826a006c04d8ed900e629bc53c859102ce29fc41585130549059e09a801b112e080431a87cb0c3a10c496a91a91186059c04f88b10cda14bc6d4438f8bf61e8209ac897003601cc09a8175206a029474085bb06620e3c2e18bcf180a302c5ef831f073e34dc0c5827b17290e3e60f8c1717ae0e3c5f38985063e0e7c3bf88b706f60ff62fa8b9c86630efc3ac42fd8a06302209ac331003601cc76c813507fa0a9209ac93112e604d4156ce67046e0bf45e741358b160da44ae8ed91812307c60b8c110b220ab409a8bc687fb2574283921f1d72190a198c89704fb18d40b8d2d502ce46a430e87cb040249e4458863309b219b43fa413398b214ea00dc1330036031e4448ba68103141c4de401b8036188c44b8de7026601cc5e58a730a1602045f9853f04fa031c0b88bed02ea0a941e985bb03ea25440508bef0b2e137c3a6427da61605c45f6408183c6225a00dc133045a01cc537840b112e379c0f18a7f0a7e02047348a6d01ee0f4c36e801b014a031c1988a7902ea16ec15281f503f625442f4809b0b2e09f2198c22d08720a9c3e2840b0baa380c07f897112f225f4538897f111e0ffc353833110320ce446785d10aaa163c1fe401b9bce186c5bb821708a6059c1f483e707d60e7c5918a712442006a040c5fb045a188c325808114f208543a982a513461ae44c1898912e6242c3ee86430ea2165c4c0809a8103192c30d85d512e225fc35c875322c6059c04080d68ea70f9c6ae46b98e2e1c9435c88188c9708b4311930b14f217544bd890b1346192a29fc1331cc9114e9858b7714f205343aa88110ba9101e3aa85d5247e14fa099c897026610345c84133912e07f41f58407023a059c0a68de725c203441c387530a36103409980e7067e2e245ce8b971c9622943aa85d5102225c4229839f1716225444d8b8e914b01cc5c6489b98464a6a3a9c1fd07d604740b38de701a2146c206813301ce0cfc5c48623173e1b8c5c5413396461d4c09948979d1601cc1658ea083370224707416b833605aa09acbe7026a2e72071c2a50b2e038a446c51b0e4a07743c383949043208498e430185164c74180882090eb494439c485f8e4a226c36d86910e6d1d36283874c8d0f1c9420b885f0d0e226a1a7c15107d60d3a431c62324cd208692986dd11cd1dae5e58225167519be2dd92b10eda22922fec59701150eb625a83ac8abb18842ae45f7844a2e02201c409080517d612e828a88070e7c3c043258b22100a157c591105501ce15785fd0bee17e419285f500e605f44228ae3045229e2039c3250c6a076c19780728beb02a4564817d16490c9615785fd0bf6) (ReplayFast.packedGroup 6 0x2fca095c523151647aa055c20701fa06cc117886f128e190431f8caf015616ec0ba80d38b4e2e42055cbe917d6156c5f680ab026a02ce1e583628157121c4818909129e23a44788253095e1a348f5404581a6011421881dd0e4a0d3c0c486b30e7a04ac8d4404582de034c0248045101a223400e8ae8808b034c39293030bae080c8c387010bc207743bd816f101a03f417e81b30ab649d40bd8cf514162f5c5d98c11181227c45ff8be70a46121c1cf831f1c9e244448a891911da241447488bb098e14e4258837b016602ac0a980450e4d08ce25a862711d647aa0b7c16f01a601244468205907a007600e82508407146c1c38de7244a1cea0b7c0d32606175c8c387010bc20124446817b02de2f2a0bdc66f261505be66b855b17e62fac5d38bed082a1d5437887e1247e04d2069c0d300921e62071c523096a18843e388c911f22444291859104a6121c3f88e4e81a7034c02481d3106d034e024879925c2062a066c0cd01220014115821f01a62fe44228bca81a70a8c31a81db083e2cea048c0d3000a05bc65780cd01c60a54151822b01222fb20b7c0cd0546119a069c0e3019a0a54002851b0ab618d4115816f17f204740fe83ef01a62fb20b7c0cd054618d473b81db0d3a0adc678414f84562fca071c0cd000a08ac0718bf903c62fca071c21f0456001415180e31e060d6a071c51b16e61c245b08b5481b34b8400240cd8546033406c841f15b1036600282a30c6a1dbc56c40cd819a00149418bf9054633f2066c0050546036407a82c1023a0534574832515c6024608e816f02f607f41f586fb01a2146c09d8055019a1c140a785570a9e024436e87b881b3001410181fd07de04740a692e10a36156c151863515d20c9457180d381a60156068851b07ae015409d40d3840222040b784bd019a18cc10240c38a36034c38686df09760a5c09d407d995e0b7a002c2a3007202a4061807d15c6205400282a301520dac01c8ae3102a038a03ec2a301522b0401c80c3102a2b8c5728ae101b201f4166916120ae01cc56a8ae925462b6203ecac115c606941b5818302b601f45748bdd23722bac221809520a233c43d7877f20b1036615180a9018600e431a81db15c6205406c8005854602a401c8ae515c208cc56c807304ca030456d800515d508ce15180a901c72b842f782ad15d224c48d488ed050d036615180a904662b8401c8ae515c6205406c8aeb15ae0dac0d282a315ba17bc1568ae91272451411d88db15aa4a5424240d9854614f456b40c381520a8c06c80e320ae2b8457482f522c232bc56a80c311fa2b0217ac0d901c60124166c2a301522bac82b8ae915c22b048aa82f515a9036605482a301b2038c6578bdd22c22b045708ad5018623f457440e384060a8c05480391c8e4cec5708ad515ca038c574420385460b0206cc0d904060a8c0548039059a108c572839920ca1f9a166c0d904060a8c054836b15822b8456a8ad715d611040ff82a7059a0e6457442f5816a0bd206cc203054602a41aa86370c7a0cc499d8ae115aa0364574435584060d5415180a915ae2bac1ff8983267625cc0614203840602a4151880286630cc411286808663140c56442039c8e0a8c0548373040600e431182df15c22b5c1988aea86e70a8c0548ac086631c6c045833107fd0dae0d28ad886ab0a8c101803901520d541128b1f125a4d3458084d501150d561518203007202a45688acb15862b1c31285fc839f10bc501870b1266073c4fc8b610e7e15cc61c86d513490cc64c18987104a1572195c3d317210c863c785b5133612da151c01b0546033c21681fd238e485c10842a380360c8404483d30dba138c1514321a19a3a8218ec5970e9902063118080860300e42ac40cd8c260332165c6011239059e7a28166855b17e4431425f88120e4a11fc0610b0508e63338598846f18041f6423388d21ac2101c0a90e91070e3c4859e834b0cbc32b41a3865e08e20c5c1b304050076260801c815306cc05441678b6e1d3a0a8c02906d500ce98e80330271052e781863b08f5039653782231675006e866801a817b0e7404a407d82b60c9200dc07d174e01f405e801b03862fcc4358a728037225c00d80e502ce01f40a58073059631320a5c0bd029601f40e180730596314a072c897017a01f4072815103160a9428689270b1e165c66d81750b4e31220c5c62117dd054605e80e50297399c4bd890b12f223c437881a2826b2f2c5f787550b223302072c07d03862fca05ec07d00362faa03ec07d111201f405e8bb301ca006c5d585f900e62e8c44b82a50a1a059c5d6882d0eaa17544de89770b922c1a072c07d017a2ecc44b80731746006c5d5813511ae23b44b985d5175a05d40729034826b01f45d7862100fa02f45d9889700e62e8c204801b175617e4152850d0b2e26f43218bad125e24c40ba85bb066240d44bf8973174a19bc11b825f073e1b341c985e10ea2258c9818e4b07a63de205ec89700fa006c5d58e8125aa46a40a88bac80fb069405e813500fa052c2da889700e618d41168a7f1cbe1bc44b8897912f625f445988f11216236c0c58fe107a607d40ba8a79034708cc152418b8b6a102c0c581a314e210dc18f839f072623741bc852d0ef609741e986dd1a7e1efa0d2c13500fa225c1168e8125aa46a453c8151829a02940a882a48297))))) (q (q (q (ReplayFast.packedGroup 6 0x11f2088c7c1204a0442059c44d03ba1c9432989e30f0e228c28f80b282571e3c5ae411181ee29cc5f489a7090e4022055c4b70e3a044c31886db0af20c8203ec01d101a08b453f40718c6a00747f0404594da08b45dd401d803a0114866803917f202d2022c071003a0114866807d073206bc3e5863505be080493c861d2352094496a407d803a433403880450a66062c5fc821f08e901c6038801d0dce011403e4071a19a007608880ab05c604ac405801d00e200e40e985b5026208945ad412b8222011405582e306020444055812b0b6a2e44098c28b07a6494c36e826d0e8e1a5c3ba86650ec504ae095804504fd04ae088804501560b8c0e983008223044431a81db003a01c4088803903c61e62088c01d00e2265405582730b6a3a8414583d30dba16040cd40ab803a1e62038c0450156146c00e80710e122d840f18111101617da088c045189d02ae00e8045031620e4038863502e209fa038c5eb06a2202c681401d808a02ac988867b111a01c400e883e80e302ac22680b309fe0114988867b111a4c0c2eb85e104b21e2c0228ce319a631ec378804519a6338c1c7827f02f6461c66d811100e2134a055c045015604c407a812b0ab208ac5724131815618d4098803902730c341f383dc826302ac022883f04562fba055c0ab008a068c098812b17a504c60558045034609f2088cca9101a32da055c045022202ac13f812b82260c341f883e703860ccc70889a8815704440558111008a09fc1e0812b008a044413f863f0c6a0e442f286230c62267c5f98361167e12d40ad81ff02de1484190411182ee0114088840d03fa0f9c0c4830d189d04460988045101a305c2da811103362e72098c641008a04c41d485d90bae0c845f7413197de16d4088819b189e16d4318878f022612dc186871d07ce04440ae8587042e14ac05286770db61ee43a88c53184a0eb46254111861a0f9c318819d03420e9c10b85d90641038e2f087e281b7228c06d40b3a4ea105c34382b10dba19aa022c0b3008a02d206dc73b0e7e034e38e837c816b4a0c8668cfc8167036c0a48a4d0eee011406980b3016a202c3e381ff050a1bbc75886350c820e441198bec816b08945018a4d01521ddc66f8cd9163e32042c880b5079610ac667877b026102ce0a480db0eee011452680a901c6202c0598ac481c701140698b4c81b7036c40580d3008a0c1206dc14701c616ec0a48615038a156c06980db0fd63d146a7876906ea149c2c9828b12da2824022811103fe0fac1f383070ed631546128c3106923102088c1111a9e1ccc6a683d316a9038e0a480e30c321c243f2851b008a2d845aa899d0c421c3c626852303fe1d44320876b02b61fb4481890d10ce20c405284e9230212cc6e588cc81c701144ce80d30c6a04e40ff8bf506c20e4407182a48273011459f411182a62d54145811102723cec41041538e22073a0a4c79901a7034c0a3c045058104d61f588d88263148c24384c71226393a069c13101a603d402285711d621334177867b08e618d431f864108c2089422f845707220e343b58361087e2ce4153831f1682148c24381350e2e054c3bd87ff0ffa0f9c2eb91b70fd21bbc3a889b323d504c63f780d30fa6203c4c788710ae203d417784730366011407e822f0c6a0e445d38bcb17da2fa405a88330cbe131a069c0d3008a04c4095c12b1d4104c6446851b1d420a2c304826f02924c72095c51b011218241e982a081a71f3402280d3089a0774392825924ea1e1c1fa812b0b760f7c42f84330562333433583bb028e09ea069c045015604ac02283df04fa104c5bd8beb17e619f43e280450b76034c0a68bbb17b610f418f8b3f03fe18d45f4825310ba0834052832b0042022414586dd026209043e040d38b76034a129c487129e1e0c12982f309f104ae02280ab008a2dec59f8beb17e62fb40ff87c50b22140c25a862711d6240c095427d979620345eb40ab901a0ba2022c0ab24f218743e582010ab618d40228caf06ae46bc7f98171073209466d281450f3505c67408170808b02ac0f18045031620dc0558e81008a156c13e42038e421cf2022c0ab03c6080c00e8045034a08ec30e81c526421d4456c8add15aa2b5c56d8205881246a496a80a5029a0cf2101c0ab008a05de93c861d038a078c37793210ea246a405292ef022e13349298b9102ee0e045e786d3174505de96a814d235202940bb8203171505de5d581771749080e20492d5029a46a405282c70da22e3a0b7c7c50eaa321a055c0ab02de2fe43cc416f8156062c49290cd0f3202ae102880d01560114101851b01a205bc0d2855b0c6a16fc128831d17fd099628d80d10e3204dc02a80fa840b02ac28d80d1040a05be0fe83e907ce0fac0b786fb0ebe484c1a2425189224094336866312d108162ad8635040616fc65780ab008a069428d81fd023a0f9c135816f09320c745f44203815632bc2068189172105be3c68b50815732bc10280ab02de16ec0ba85a7031320345ce416f81562034022855b08ae118422f82a5178e121c0b78be7077e1dcc24890e682df05bc5d9838b08f905be6048c110a46121c2ad8a0b054e04d413a871725662f5c18f81530ef61ffc22c87fc82a7393c48a8919104a22ec27c82f706f504d629184870c42094c47d88ff104622742a68e2f0acd02ae6578cd70156) (ReplayFast.packedGroup 6 0xb0c0228003045a0074151801b02d229ec3108451020600e48e3916914f22104540807314fe01f4537871514e21b344ad898880fb000c228801d003608b4151816914f645a48e3807314fe29e42c88138808b000c116801d0546006c0b48a7b0c42114401c86350586011454091c722d22af453c854b108101c61e5824906de1b74871823c80ab1e5c4fb400380e201540018207137501c602a8003040e0b0202ad0cd0006007415182071d15000e00180551376015400182c080ab01f4024807d000601c400e8e53000a034442280a3179601543018bed01030204152407d8006022c03e894481170d340018bbb016a00e49a18071054a022c2d18adc811700742fd808a8007433400e82a300e218d400186f714b9000e00e82a30fa6006c0b481c70c4217ec01c91c722d202a45f68beb0b2202fc2888002817f00741518a7281530074151801b22d202a405a8beb0c3e011205ac03917e902a600e801b22d2471c15187d302d2071c31085fb00722acc5568aab0a962a62001c0f50c86000c497897f19d901c605480fd045201c405a89b7219a2dca05ac0a900e2486486680a9003a006c03880b50e222d8a05ac01d003602fc05480b50c4a142c14c85c5011502fe05480fd02d2026c038859106a62182038c22900e22ba403890cd17e501c607e8073029203f403840a9803a02fc0548a6505460d6a054c0bf003a030478180a9000a433452040c1817e007431a8a5d0546076a05fc0bf018201f453f40c1817e007455882a3026502fe00e80d901820364038c01d00e2394a05ac039016a2d3411480fd007202fc67490cd166502fe00e80bf0183170400d8146817f00e400e8071163d02d601c80bf016a007405f82a30072036473b40bf80722afc5338ab3219a294c078818a816b33a403e8b8680070aa42168201056a2f2c0b983b11fb6000c16c4073803a01c60f2801a8073007431a8071017e01cc01c80c1016a0b0c9598e528073007405f8073084e00e403886350702068c0d280cd058645a40b9814f25de4acc67a80a5108219740a9822d02ee2fca0a9ccf50c42007431a8a7914fe164429187c5055a12d449788cd0a3e3b0205fc01d017e0a8c01c815304562b620a9c03900e22f2a05fc03900e202fc5e540f58c4200741574039807201c400e863503b60a8c16140e581ea29e2048ca5501d22ce201cc039003a00140fe83e701ca08ac1518091061a2b9201cc071003a00e472991c70035053e10a8e5280730cbc00e814f0c621e3c0b480390036186c25b830d07ce154c8b1826b1f5e06140a288650b19053e0728071003a026c729822d003629e417791690b2229fc09cc5ef108103960a7801d01ca001415180710c6a04e20a7c0e5003a01c40488bee8267053c58e40e580e2007407281690036394a072c0710136188400e8e53003645a48e38cd106b22fb42c885231056190c5f981331261036600e80d88073007401c8169003502d6154844d0e4a342a03ec01d17f20012038ccaf00e21b9c00e807d019a0b7a03ecead00e300748b0801a803b01f403880b5003a03944058a8704462d32072c07100fa02d40728a87267901c600e80e500e22f644058bca816b00740b7407d81ca1e6400ec0b5003a01c403e822d08e629ba03ec07d016b03940388bcb08e600740728a7300e22f2c05a93030bae088c59f91871ca502d6072801d14e6142c07280711796068c0d2838117e617ec00e8635016a05cc0a98beb256602940bbc3cb14e605dc49484b511d62e9c26586ef04c63f820bbc94f14e6269c4268be882a703940388153179505be072818882a7039400e877c81cb05bc0d780e502de3c0c0c5807115b205bc78180e5003a18d40a9817700e205bc7818bcf084a1f3c1c080e517b231945d1415382d2054a0b7c41f01ca05bc03890cd0e2505be038801d05f503960b780e5258e01240d2416f80e205bc0bb822915b105de038801d14dd05be05c80e580e2007411880e482674c844828751026503c61cc87190d9d01c6038801d016a05bc07881470f3103c60b780b5003a05dc0f188b103ca24dc0ce822d01e20bfc5c840f1833a08b405a81772352029496a801d0372027493c86ef2642078c74084310f9605bc1008071029a1d4432086390c7e00745f680f110810676038816f0313007427540f181e2265404d8523179905de0b780710f3105c64a788350ba61d020b7c0b5003a43340a3807102de08a4866892482df02d400e90cd02de051e0a381b882df01c400e8948816b007405a8e8a82a7147c19641498d9e051e00c828e82230efc40987c081eb03a45e040c780ae06a2038c071088e03d40638423017249f470b40f5803a01c422380c7084649f453440c7816a01c60888071003a19ec177857101ea01145398cd11d16031c4208e8324f2104415380b10dde154442c4111845a01c400e867b05de133402280c714e23a2c99087510409021e07482a706220e0c2e6407180e2007472940718c6a0074197807101660f4c36e812b038e01f40888bdb0cfa04c4539807d054a007407b89a7010e121c7418ffa822301f400e8a73003a011421e831f00fa2fcc3e2832f054a03dc31f81c70dba0f4c4d38487022216ec5f68755010e031c09890051b3640346dc87a71222403c1b8854c82631244812866d0605021e745808722d2)) (q (ReplayFast.packedGroup 6 0x433401a803f01be00d401182c2807f06cc0288081006a06bc01f420d806a051a0d7c0350366051a058c71702bd01460408035007206bc0d98051084a247c781821b01ea053c0228139029200cc15383110162104493c932125aa0c7c1d086ef0ea205345de4051806a1704028420792e6222c20c87e113f60b22102c3e3117907fe0ff8207040a08347a94229837a3ca2073c6f101cd089623f803b1e8d05be4ac864c82af0e8c1d2816e822f055c08b4223a5de01da0cfc4150eaa05640cf421f88720a9c19b8484841b081c24e8f68840f07fc10284a709363d52102c4ab0952127a0ffc3ab1d3a12b4251911883fb2fb410e8b4483db153c0f641f587ce0b820c3d1d92176005400581f903e60f2c0c341f18bb621b20f2c519244a271a0eecdd303ba43ac25690ec83bb128c25290f883a73a4c4cb41cf9dce4cec0c241c592a217b20e1c05d245619d20dcc3a1063e1d546ee41a98d161a4439f41a58f0e1d8449d83270f760f9c36e82568347145c8ef4003800612820cec00312bd066e0018b7c806b000c01a418b80061ac20c4c0031a0d05ee0018e4282ef000c706417180062b9a0b7c003194905ae0018cbc82d3000c607416580062c9a0a9c0031829053e0018b488293000c603413980062f92099c003163504c60018ce68257000c5844117800632d2088c003195504260018b128207000c56640ff80062cba07ac003176103c60018c7c81d3000c5b440e78006317206fc003149d03660018c1c81af1c1c12640cd8c22461c03b40c58eae100418540c187ce259a05fc003170500ce0018bc4804348e40198689004100ce91c80bf006648e401040338b76000c603851b006502fe91c800309822e6c05dd1df24a500ce2d38033033502e638486a9151e271a03bc0050fb216d403b800317e2027600287d90b6a01dc04e4071800601c204ec0050fb20274055812b07a63f8204ec0030046027400287d91c86011460d8bb1183a0c5440486c7178a02ec07f8c0f13021d442bf80b917c902ee001839d073e2f941f08fe0804700143ec86f300464c8204fc09f01bd02ce26f8274813b0e2c8b4882680ef18b403b408b87a601ce0018b9a80e3362c60e4005800a01cc952807100e64acc7f78ebd1a12022c1e58005099205cc21481f1259a00ac1ae808e81170f2c193816480e301cc97e92b3152a03140388fe0810f2024237407380e6006e02280052572000c002801b003a021c4048c1d000602cc5cd40878006021c00e801b082a001401c808b0dca238c5f28bb1073e0c5407f80b90f02303c3a88c1d02ea16ec51e85e12605022e05d8003082a096460e8be5180e181404591c71b5d021e001801d00360014043880924ea3072043c003000a021c372809d1735021e002801b007202ec0018449040210b41548699010e2e6a05dc003176221ac60340b9882a118c08485c7057102d61e983fa8153124435a8130813b0efc13486dd09860a72043cd8704d226ac3ab401b8006306c00180050036045c4588b9b0daa02ea00dc711000b021c97e8005176e4334054801b010e4bf4002809d016a45a45e5862f179d02d604e80a90036021c97e8005016a20243638ba2816b4bf42de8c6b12521e1465340a9810e17c400292fd17b1006e866808725fa00145eb85f125fa006a04ec08725fa0014537408780062f14866808681172a443ee408780060014022807d00724acc7f780a5010e0a9400e83131762301c153871f0de21e7a043c003000a0114959838b018a01c45cd40818006306a03ec00325de306a022c00317a900160398003008a001420a87c50ab6257c5e28a7d0626020430b81750b7601f44048c1d0cfa2f9418f839f238e2ec41538bfd01ee03a4243850902e2021c4258717042a46541f380a1068e401203ec003010216ec0ba8bc5008a29f41898005082a1f148e38bb1054e25546038bfd011630742018be5077e05ac03e930a8117000c53e83130cfa2f9412f80e902e22352040c003000a011453e8081178a0c4c228845f01ee03a47f083d31ff102060018c0f178a0c4c70185d517ca25c44bf894f080a000c5e292ab0e2e03a427e8bfc80fb07ec0fa805701ad011603990cd003900160228bc7000a000c5e28045808a01ce2de83c70ca2178428b817b0c5100160028451065e17c400dd1a925aa49e4168801a808b000c60d80050072000c0f281e31762301c93c80b10dde4c9c44888d3267610d46074039800629f2002d0cd000a1154001800503c6339a002c00517e61fbc197861d086246a496a801d249e230c04e801ba4f21be4990868f08621f2c10085bd11621d7436a8111003500760018bf080370b3c22740058006006c00280b91e0611546824005800600140f1801ba19a000c00292790dde079474091a9014a006c2f88ab319be33646408505096a17fc20884cb0f92111200dc00319aa2abc64f8cdd18fa141425a85ff08220c4415387d6800b339c2f88ce88007000c112822b00362b0400e8045000a006c001822b108a2b6401c80030456011400d801d000a028c08e81fd00e62b8c44091b515a501ce00e808100e500e6022801d000a45a401c86250036000c1158ad515ae1b8c07383d680e7011406c801b000608ac57440398036000c115803915d5011600d8003045608b4521401b8006114400e86350546) (q (ReplayFast.packedGroup 6 0x70479c400981060024090810f1e2109363088005222a1f62125c24b049311440fe8a7902d208841138b45019a2b8a0fec1fd175a05a48d38b450492092e1258bec83fb092c5f681fd180605a4306851d24722b8c10e8a931689092e9418b9683fb07f41248b4483fb07f4609800718222024733897112fe0ffc5e081690a3a16a460683e50d36140489041fd82d23ff4228923903fa2b8a124c22114f205a410e923915c509060a480f507b200ca11fc6bb270108e634d822f201105760ae9114846300c406f4079a22a17640ae854900f107a611881e9079907be31685850bb219320f4c0730c1608c40f781e900623d7c11c423d86122a1211cc60b1b0508ce87f90fd033243ca081c5db020508c60f7878500e501b603682a480d701ac152422f8b360a92116c4a3054908ae24d82a4842712b4152420d89560a920b3c32302cd02fe35180be80ab112402a41ff87ba011a0e9c27503a507b60558a5e819710a44024085819602120f0c1e103d9033607e80cc80ef03f403b41dd8ce208e20e2c68b06d9070e04d8399038d06e604d916f038d067e152920d03b902ae055824b0b621e3c4b7816f23260572055c0ab0dce0714023415b82e2055e10e814e81871b0c0b440b982ae056a055c6310156320c01140ab8372067c2f285b501721e3c06181c301560c343dc83e707e630e4383837e833f0f0409c81ff02e202e402283a50172011418f85e502d2067c15241ff8dce00720dcc6e7003a03d40e280b9006a4ab40f981ff01721b9c2f2830d07ce08340dc8044841b0f740c541b982d218040ac81b907ba1bc40a441ff878204e20f9c0350101071603981c387a61ea205cc6310dce02e4981807c8377168415241078376404c0838f608377048493041af81364ad40e341a980d215842af906e80970afc34182eb062e228444f86d901f2012a0cdd06b00d2158c879416f8c5a05ba037c06f054905de28482a481ff49ec07f8a72826b07ec0ec818a81f707cc09a40198032005407d41738d2248f20b3c3b306bd056e084839f0255052e3a18150828f06a4240411382f20074543807108be00cc187823f031206ac03983c920d101f600e807d028e044c07a814300e5044e01a8081042605c4422814908522b7c0a58071047e044c25b871d0cee1b6c1278072829700cc3508e6707b202944b883a3042e25fc09c85d7190602720a3c01d00fa00d4040840f033a00cc0ed81770296051c07a82a7061e095406c809d0c561c6c4c3898b0dc6226446d82f9246e097417886610271052e12a8070828f15a4039407d806600e407b82c3008e01f40b98fef029224a407a838b0556071208bd28300e5038e4da87c0817316c412d401b8b621de4003c7d3022e008c30780070b7a02e400d86d50f5a1ecc58787e90e661dd407186488037001c3e98117004616f400d81af0e6e1f4c01184dd0ca102e605c87d3022e008c00385bd035e07fc3e981170046001c2de860f0c9a178c328801b0db61b54399860f028d02e63e981170046001c2de8f450a2e02e420e4147961e46dc3ae83eb131902b6056827914ed001e00383990295001e00387d3022e008c9278ee70c1e006c1ea86dd028e1aa458787e9127a056c2d781670b6e1fac1ba85270b26130c6ea415f9dee06f47c7415b8fa6045c011822f028f045c3e980231dce001c1ea86dd00361da439b84dd02bd04d6339818a800f056c0a3819b03861f4c08b80230a2e062c0ad924f1dce183c3e58183012a06ec09a820d0b62191411586ef0e061be400381ab00ba024c394826d00b21dd4046875d001a1eec25f874a8457066c04a81bb026a006c39b41358fa6045c011860f00361ccc36a86dd236e0f9c09a420d8336070c3e981170046145c0ffc7c30ece11ea0e1c7d3022e008c3b485b71a9e1ccc3e1405d80ba06fc0e141bb8fa6045c011819b0a2e062c0ad8ee70c1e006c07b896f035e026c0d5818303fe17a40dd41ff80ba070c2d2818f074a2f220ddc18324f603fc12285a520623f6427a902a83371f4c08b8023033616dc307801b0c9e02e423d8e9316ae2c3a0cdc7d3022e1944011415b8fa6045c011851d0ca21f4c08b80230a3a183c00d815b0fd21ec439e415b8fa6045c011851d00361cf43e9811700460fa436a87b10f562c3c3ba82b30bc2216a08bc11702b61c240dd8e9282b737d401a815b11621b5410680050dea026a0adc0350585045e93c81ff00361cdc36a86db0c1e2c3c8db875d0f620fac33b86ed0207178c326401b845600d400d86d511620b4a00dc1030fa608ac0118df5092e00d437a809b00360b4a081c7d30456008c6fa833481d303a4081812b02b60592074c19b022e03a2115c22b0ca208b439687b1161d08be3548e93161d08b611585b70e7e1c24749422b84561d9c3978d4f045a145c23d422d806a1cbc93c82d284571cbc111d279161e07fe01a82d283c71b543ca872304ee1b120ddc5b7050106be3b485b71a9e13cc15d865081ff087452a40f1854a4bac0ff40df88fe06ec23e40bfa5ba21a204ec03307fe0362028c5b303e500fe207841901e1008e01f802300a202740c580bf03c6040a05fc18b1e060884099409d80e6008c028809d10361bda04ec0fd1036088a028c023007e03fc866805101fa04c404e80be80a3433403e80be8047020401f803501be) (ReplayFast.packedGroup 6 0x25c44bf86dd10e900fe0c580cd007200140ed80d10022186c48d81090102211408e83d7100202e4095814d139200fc1658af68023076c0018461002205c201fc18b021202040668039017204ac01f81650a1e0b2a01fc0cd0072062c05180d1000a01c2008c011000600fc07a805f061e00ca02fc13900be033401c80a300e603440028081008a030c038c6e10c05017e0668845007100fe06c80110dde020401f897112fe0ffc019807300be020401f897112fe25e44788149019a00e40028139096a020430280cd0072021c0a986e102da01f4052813280bf03340b58081029204e402280c30a0202ea008c6ef01021c34008807101b200fc1e18032807f103c94f81488023062c0668039000a02040668039019e10b406e83a9026e0844077820e8007033401c800501d201cc04080cd0072000c2078415007e106c0888143029d000e00e8073019a1b7406c862b0162022c0408039000604e409f821d0746054c0a790e908c6097446a88d7006625fc4b987f90e2e13c439c8ff90dde017c07687df0fb618043a880110495000e03986dd01b2022c040818b01e2235446b897f12e61fe43fb87170ef6000c39c86ef0fbe1f6c300875102ca16b43df40f18116033401c84630ede02e2058c0e9073a0074039808b0102103c23188d501b225fc31580b10ff103a6038801c81cf391c4d84071819a05ac03840dd819a05ac01c813900e2056c02286c31c8e092a06bc0f10b763fc2040c0cd02d6020203cc03100f1033608b80cc81a7100412b40cd81fa0332064c3a50089008e21187d308d6110c0118423012a18743f487b501fa09342e092d526ba46a432892d31d7a073a05ecd17092902769418a6880f300dc09d40778b6601e201ac8e506120fac1469268804303fc0c540058a3a035c00e851b0042062c28e800502ad008600280d70041001606b851d003a147401a809d00e2147403b80f50a3a001403b809d0a3600d405580bd08c2034c064877325561cbc38e875f0262048a064c51b0a3a01dc04e8461006a02ac05e80db00ee146c28e8035015602f400280d3042a05d498585bb07ce04bc06481350b4e0d1c39880e704b1036e0d58189026241aa06bc51d022d034e28e81f2817700fc09c801d029202ec07a8605029e1bc473384b502fa25dc4bc897d008a22ac47888db073e0c7c265825f014a0af41a190348177181c04080f5096a0eda04ec51d0a36052428e809d0046181427f807702fe03d204ec2b70a3a01dc01a80810a3613fc0a48605013a1bc407a409d807e482203bc0770a3a01ca045c17b003901de941851b0a3a02ec0ed81d3019e122406b847e80c719fc121402d941a00b2023c983013900160028063007202ac03b85bf008e00e403b817100de4a0c15b8093031206ac7994005800a1f4c0558063038e2a5c0b4406380c6022c054851b06c502f62488fe725ae2142054c06302f202a404581a50e761cfc39080d28153022c0318179034a3a4c06d87210729022e031839d07960f1406e406380c632bc00e80ab017a05e400287d301ea054c022869b01d204e41cf808b0152442423081a881d302ac0a9869b000a1f4c1df9275015200cc18781a8817b05e40028063195e00fc05580bd089605c43c8927525561c5c00e81fd033a1f1430080f502a60114019830f0b2a0e940ac82370eaa0a9c0398903114e0ef41ed40bd80c632bc05c80dc80c702ac03980bd103603a40c183cf00c502f601081da80c7018c0c481ab017a40a206ec0730dba044c20b84dd01b9044e05581db02e205e40028265003a08ec07a8113048108ee12580f502a60524357804482f31b040e941318d36054a002c02303e6001400382b70261001601180ab08a205e404d8005047602020d4d0e708be43d20cdc1a9033509d62db87c2849f1ab41274273a4164092137d07f037a3d8a0afc36d2516004e331815f00261252136cf2706323c82131c61102d9097620788090695096e7b58659224909668b381a2848b495c02041a3834609140cc8ff51ed509167ab8213224908a677687b909e619541b641a39ede4524116912882bf199423b84be82ab057c0e481b51df1038e07181c9036a3cda071c229205d023e29b81b301d214740d9824501d20554749920d03a6023a03fc5d70bb2038a03ec611085204ec108807f041e01f20bcc1db00420b0a0b5c035007104ce28084ca81bb1c944f140b981720374099412595d605c48c4818a824743c487787d521e9047e94180928237089c0c540dd817205ac1d08110819b00e403b8046811f1cdc4c98016805701dc866817901fa00ac08f810d023239b40478517019a3bd470a851701fa068c8b382dd0a5903368cd82051f0e3e0c0cc8b651f11023e07e8f852336046a015c077219a033407e802b0cb601dc28b807702f21942015c077219a03340bc80fd024600ac047878501b9048e0868077219a03340bc80fd024a048c12c851701ba20ec8be8663092a096c80b8ff52011096e116821320150966808822d0426401c809803711c220bc96b412580ee433406680fd024a3c5c28b8e6d01c2037415486bd07ce0b6a03bd0cd00ed095e3ab882882f343340bc4255800a1f620bcc5bd00ef1bdc0bc807683d30f4c0f442538c5a3232128c5b50fa1093e027837726a907060058480824316dc912410f83ae)))) (q (q (ReplayFast.packedGroup 6 0x2fc07e90f3057e116c0b08062817f1454046907b00b202fc869404b806248941e68ff1187642cc86990f30002130402580d3201d031e03a80310052489400081b3079a13047f880e900ca0c6404181012216031c80a80d381a63f7a080c031039606fc825908103c211b402b81230a29031e61d90d721ee012e086804a80530194074854f020202e4298807525ca00c40d981b50396043c18c913720f6441c42b851518760a4c06390d3216643cc09e83410052019c439887901f2214c9008163201e08240948fc4821f4b94018910b228e42044218c3b0526145486b8083018e43dc1a0802900ce04f4439887901f2214c9008163202a08240948fc88203411418c904a81d301d40228089079901d6032805b027201d4017c02f1eb6083488f4075808a01d47ad81c9208a026e04491bc80eb13740008ff101663fd47868f3f058a01d401d8f2b0196082459b808906ca023a03ac08908f9019602d81b3229644ac0328f710cb2450403e81bd0392422c82a81e10a9e00ec0a080b312c901960328075000a00c40a1922480eb019402d914b0062489428a854f211606d482a4065a25606cc0329141006201d47ef84ef204501d603a908b00ca00c4000805b229606cc07e90ff013641542a791bd1fe2130486581bf22260564870804b2046034e09480e8813701d40da908a80eb016c8a5806525ca455c01881b310ae015c28a809b00ea415204dc54f10f646f203ad0ff01fa00040d9814d0396444c146856f21c2432c15f802900ce01d443b82eb249a408c18d8129043a032c16e8b3680cb016c8a591590366001403e800100624b9428a8fdf0fca455c84590230faa06d482a8a7f0a9e040408680b31f65016e0d9858f045e00e402d80650136043c895822b01a64502087c58f007206641da911f01a700c405b808d00ae1624038c1c700e206ba04dc09b1eb606647b8409b845a084c895406583ae016c04d80c301a605946a58d4900ca017c0b440d38b1e00e40d989d4813717a4117858f0072071c04d80d300b606cc0b28c290736043a032c0c30b1e352c6a4816b0116149403285f3002626820b5d217039a3caa0b4c4d10be615ec087416582ca45041098f6482cb0ed414d8f7080b7059402d816a82cb163c02d816502d23d6c11580891ec905a62c78039045e01bc11681d114f6411406a821880b7163c0b281690b1e00e4117805700b616240e38f03013505a62c78039036623020b2c169129a05b40eb816482db05a47b6816ba176043a0b4c03902ca08bc90680d5038505960b28b651ed905960e281c9209d05767fa83191e45056e896820d1eb900fe117803e82b301640ca40eb8e86093a04cc099031a099a04cc2350132211c0754157811602ec2a0814882a7030c04585250291053e1de81ac829317cc040801987de00620a1c045010d04fe0e58f2282733db48a58ff5224d04c659a813117210416061820a81ff03fc0824137a30207ea099c05f08f504c61108a6880ef030c2a2400380ee000a097c275000504ae11480028247098c001405180a2000a090c121000504761188002822f07bc001411382ba000a088c2530005006e00d8002821320bc00141038206000a03dc07b000503d60b7800281e306e400140df81be000a077c225000503b60f6800281d3079400140e783e2000a06ec5a90005036e314800281b30f1c00140d78d92000a030c061000503562a38002802f005c00140d389c2000a068c1910005033e4b78002819b207400140cba18a000a064c4cf0005030e31680028177191400140b98b56000a058c5b9000502a62d98002814716c4001408b8c16000a044c5170005021e3288002810b193c00140818c9a000a03ec647000501ce308800280e3183c001405f8c1a000a02ac5bd0005011e7cd8002808b16dc0014039a266000a019c663090100be18c8ff51ec900760e681c91ed5006600180190b7a0fdc28b851d08d6008200cc0030b6e17740598216802310b4154916905b5000e03980cd00721b7402f8003077a00440ee826900aa0f9414e81e30d26034a008c01d08a2033401c801100060ef402f86dd02d600643ca8271005e122c394848d07ce07fa017c003077a00643ca8271072e033401c86dd005e0a7400e801100be1d1416b82d501ce056a00cc05f00321bf4001852900be1c1c06680390e1a001404284828033033401c801102e2007400c80cd0072004400183bd00be1bbc02284510102036440481db08b603d401980c9054e0c8c0be8429049218041038046808b007422880190102033401c801101b2202402f86ef03b603d40198241061e211410f80448033000c1de86dd019a00e400284790151000e0668039002200742288003000a1b7400c807100be1bf4055873d082e3f9c07a8033061e036a038c0cd0072001402f8011003a114400180a90f0e34941f483f900e2138c16d407188a203340b581ff14b10076941801c80bf033401c800516c101563cb83bd00aa09a414183290fe60cfa01fc69b20e9006636b82028023001404486dd0516035c92940038006118400880cd0072001404080030116036431581db007e01cc09c801901ea0c3c01986e100e2034402f4071819a00e409b80ed0196180c06180448033033401c8005085a033c72381eb03ce035450282110032061202fc1491cce) (q (ReplayFast.packedGroup 6 0x13e04a805501fe011403c8146809b025402a85df0bce080407f80050109012e5c8822715a5010e2c78087020601ec11781bb01ca054c0e3401d9e6a0c64798400981460022009c04b00c6410432c904680130154004801300d6062a009c045009e019400480cb009a004c1dc8857003a08fc1d980530086012a004c857003a08fc0278013071200bc026804500aa0ee400f83850f6a019402c83691fe200dc27284810446201c33c86630cca1cac172807514d201bc083800900961a7c3658941127e477407c806704c23d0a009c04500aa007411f804f00ca0164026885700da13945478223056e007c009807595d62bf44048af08027004c0bb8a6880db011402a801d047e013c0328857019601ac0c58363011e012c03181d5207901ae073805f00d613a200ec05500d9004e009801c80db1cd4035c39b024101967f881e108da10a40b3406380960574106903e80b30184027402f805e45047b886592255013e05180550355013642b8045008f04ec01b8146808701bc544821d14ad00ce0458201206a26442f98037013d009e2a0808b0be619a43d240258cb23fd483e401f804a056c00f86591ee500968a191211fea3d9a00fc31902b5007609f8f4c802707240ea9038800300740008013241a017c98680370049004e000801f0026196411680452275004e00f80130002446c14d804504b5007e0098f5700023d8c115825b003a007c01b80452619007e00f805f000200964e38084803f004c000801d1eae3d8c115825b008a483200ec001002600747ab8f6306323dba00ec01d041a1964894401da27e3fd488d40018026009400f80010346007404480270315005600c807d017646f401d854f09be134426d81490cce00540a280a90a5d007603e80bb004a06cc0e4801d237a153c26f84d1002a0522013c08900fa02ec05480b108f611f43338665001a003c25f852f029100768298ff52085000600e80010f5a009a00ec68b008a00ca000c001003a1a2c0668133010100760099125000a175c061801c8003000404491de8003007c11680130002010c045800501aa06bc11790ad0e62011c116912f0002010c045800501aa06bc2b19079045e460489a87bd0fe2077c09240478a62410c023814b2261011e821883b000a1ecc3b891050672032c0fd8a470dfe49ea021c68b0067022423d401f800a004c7ab801f03463dac01987b30f5a3dec7bb800100861d0c355855f1fe24c3479e803b0d0a3ca429a83410eb6255c3989325266e3dd2021c08b000203542af81ae8067007c00981a3004f02240e28134803f01f400280131eae028c00ec69b035d005601d814512ca0602009c043002600cc013801d25d6437c012804700c6221c957908900020ddc027887f1106477495b80150ab6030c2b680b9265a135c7f890531f9e4324462801f0cf2198c1238495065e09aa00ac047255e000497590df110e4224027888525a2009400a913f00b601342a7902120a6042c3524047a5d6437c02f80250072452414d913f09a201640008047014206bc2b19088808f1ab4012855b018617cc2bd908906ee013c44192b712464cb447b90532302454a00ec043002600cc01292d723b2002c00e930c8087004c0198025008327f4061804301be0034005849509ce198c23d854501dd00ce768868b0259009e0098f6f0d161ad4019802708fd00ce3458d3d004a4b5c8ec800b0902007608884d1008d004e01280131a7a007401c8f6b076a3d8c0198f7723023ca4032805f09a2016497580011e8201042ad80c30be615ec3748f3680cb1a542a1847f001a002c4fe84e700ed00ce00e8f6b076a3d8c69e8025006600042be80590d7e409402184950016037a02cc05f09a209ca019c01d1ed60ed47b180391a7a00943a1803300be13449758f410082156c06185f30af603ac79b4041835e02842b18f36806734f401291df1e7a240429881511e5227f40618042803b028c0324013841a004c00e803313fa009400a805b0a9e41240db888720fd00ce009820d004a15dc019801504dd00ce8de80e2803b084c009806f00d601b4106913b0066030c764802525d64364020801d0087057c90b40418186156c109820d22763b24012805f09a217cc905857b0002420c12781b70e8641348c0914e80674b8c86c86a3014227f40268fe72106137c80c914d1f9a0bdc04b8098803b00748264013841a084c021913b00264b8c86c80a1204a27f402690830002137c80c804f048a3f32009c213041a010c89d8ec9004a030c019808b0a4a17cc268801308fe003400584e68067240497590d901663f34061855b1d92009402f84d10be6482c2bd800121060ddc0278883110a4adc968932d0082413480c803b00660d9a021c20d004a016400a806300ca156c05c85750aee3fc4000907f01063b8c97580430cfe43541bb804f10fe220c8ee92b7048e4cb40cb832f209204f422e4065808a016e249805b0921018e05480b108ca124c02dc663038101660c580b104a1005603e80bb09a2055c0a4856d0926124400a8e8e809709b4791402980ea019402d81b3006200a401c9127012602347ef831900ae016480f913d210a437405b800100960a4c11990c7057e029a025c05b037e443a014c075006201940d992e501d200a47f8923d244a19e400080c7226e42cc02591070676) (ReplayFast.packedGroup 5 0x22400b8003003d005e00b80030112062c002821b0121005e012800501ee000c044818b0436008459c8b43003a005c38d801b09f604546b488f91696030447686050dde1cbc42c8119200100a61e680b90209009e1178f18804b02240018005003f0274010401d800602240c5806f000a03dc4d78d131a22007478a80b3107600dc78d81991e3202ec013401d9a22344c0448040802f005c044801d0e5e477c16e401d802e000c044818b00de001400e801f019203fa00fcc0b015e2d3200ec003000a3bd47c680931f020bb47bf8289016e0b7200bc0890006001405680e1002e03fc064848f1f01006e59b8b3918ca2d0a00ac007009900365f58ba712522eea001c00100120014001801b0e6601c4004801b011223840068005241a002c079873323be20ec16e800f16ca0714345800325ae005400e81b1077e07ea00ec1f70f5a066a00ac6dd0e6200148668015003a2124542401d8dba14a454284490189006e00d801d026e1f0a00ec0030012001412a83d107a604c200dc1e9001202243e180312391005635b86d70479000e06180cd0006042405480390a8602d45344003821202a406180cd0006150c05a40038afe00ac06780c3019a005400181a10152007400f8495241e19b4331807f0796006a00fc015018602a40668109033d007605480c3019a03640848187033d00560018109015200e41d7811c8007000c05481f90796030c06c80a9019a045c08980510f2602f2009c089015a005a004c0870003011400a87b7009e0164027801500aa000437f80450f6e011c07f8053244a1cfa000c04f002a1edc051804500c600043e8847d242e0024009400180c6013c00a87b50f5e1edc051804500be00940238065244a088c000805b035e00a400f802f003a06f42b28f590faa05dc53f4065801600ec2498013802606d400e4063809e00543db804500b100a602780150f6e007402780150f6e007c3d780290146071c3da8565031e3d4488e806f0faa2a9c1de8a8c80b305cc39f4009809e00543db80a300aa053c0044025809e00543db80a300aa2154004401d804a0072027c07d000a005402a80590126013c1e780ff1322032c0448dc480b3026c02280b30196137400280a31fe2018c02a805901fe1bfc0aa8065084207d42354065800a02240564063802a028c02a820101fe1bfc1dc81ab1b69013e00a8055008a024c1e4804e80bb0a442b58308809f09ac9ac404d94fe2024540401d803a3cba012c02520ee08348394015809a028c02a8045009e005402c808903160f3402e4059803201f405d839b090211f433384d1103d013e022804f028e014e01b803b0195))) (q (ReplayFast.packedGroup 4 0x1e0018005001a02240c58011000e29ac1138ba6800f001400180930dba001c000800d0ad6035c044801514ee2a045398a7f009a10ec3158e6712e225fc3fc87f70e2e1dec184828d0f81005600280890006024c36e8007000200342b582ff01ae13fc18a8beb17e612d47618751079a00c4014847f025e1ee433383bd0f45003600180890316001407b801700e6003400d801f1d0639cc2168015005a002c36e80b705b611fc39b86eb0cc600743954015800a003400f8e730036000c044818b002a01bc00b820101ee344c00086dd1e323c6c0cc80411e29007e00d80030112062c00a806f002e001407b800101ba4a0c3ec8093004d006e00a810d001b005400b800501ee000c044818b001a008c00d804300024a0c049803c80370034001808903160054037800501ee047c789400d800602240c5801500de005c00280f709fe007c4d38beb1776001c00e8bf317ea003427d842d11fe213c00d8126803f005400180890235007600080ab01da08e4078401b814a034200ac0050112005c001818b14da005400d8a80802b00140448a77096a13fc3f7871b0c56007c539801507fe261c41284f70d36007200fc00303163bac211809508d629bc1ce844314e20c7c3fd801d81ba29ea00dc001015603b403080f103560b9c01f4017800a) (q (ReplayFast.packedGroup 3 0x64c00780930ad626bc01a872f235a004a007c00f0552108416d400f81c202b40074011800e001404e400f9e0e3c14687819900823c02005c0010112005400588e0800f00440078007018601cc0404007800e004400280030112003c02988e108fe1a5400680db23be005c14f82690255005e0258a68801f022406d8005003202ec8de85410065002e01d800b001e000c044818b01f607641cd81a70712030c03d80f501021774020401580060014049800d0e620172003c003000a024c36e8001001a15ac10280d70112062c0088007079a00c4014847f011a1f643b68057045e01a409783bd0ca90046001800501fd) (ReplayFast.packedGroup 0 0x2400180890316001400680070092002c000801100de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37016 : (runProg 6 (evenMask 217) (s37016,get4 s37016 0) p37016).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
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
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 57] [12] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [12] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [12] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6277 := (m.poolC false [10, 54] [12] 0 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [12] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h34 h39 h79 h80 h88 h98 h100 h103 h120 h124 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s37016 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3260 u128 128),(R Z7114 u88 88),(R u1 Z3 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4318,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1497 93),(R (R (R Z5276 u15 15) u79 79) u100 100),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2335 45),Z6350,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z175,Z3501,Z7375,Z175⟩,⟨Z985,(R (R Z4783 u15 15) u79 79),Z985,Z985⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),Z5463,(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,⟨(R u49 Z2527 49),(R Z6529 u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u16 Z355 16),Z3691,(R Z7680 u88 88),(R u16 Z355 16)⟩,⟨Z1193,Z4968,Z1193,Z1193⟩,⟨(R u39 Z2031 39),Z5855,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2770,Z6722,Z2770,Z2770⟩⟩,⟨⟨Z507,Z3881,Z507,Z507⟩,⟨Z1391,Z5182,Z1391,Z1391⟩,⟨Z2235,Z6092,Z2235,Z2235⟩,⟨(R Z3020 u60 60),(R Z6889 u88 88),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3325,Z7158,(R u1 Z37 1)⟩,⟨(R u16 Z791 16),Z4551,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u93 Z1528 93),(R Z5313 u20 20),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2383 45),Z6414,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3546,Z7514,(R u65 Z233 65)⟩,⟨(R Z1040 u88 88),Z4831,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1826,Z5541,Z1826,Z1826⟩,⟨(R u49 Z2578 49),Z6594,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u16 Z371 16),Z3733,(R Z7775 u128 128),(R u16 Z371 16)⟩,⟨(R u29 Z1267 29),(R Z5015 u100 100),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2083,(R Z5982 u88 88),Z2083,Z2083⟩,⟨(R u120 Z2818 120),Z6755,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z547,(R Z4010 u100 100),Z547,Z547⟩,⟨Z1416,(R (R Z5208 u15 15) u79 79),Z1416,Z1416⟩,⟨Z2257,Z6138,Z2257,Z2257⟩,⟨Z3044,(R Z6959 u88 88),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3376,Z7259,(R u1 Z89 1)⟩,⟨(R Z904 u20 20),Z4733,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1568 29),(R Z5352 u20 20),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u16 Z2455 16),(R Z6452 u88 88),(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z276,Z3585,Z7544,Z276⟩,⟨Z1109,(R (R Z4904 u15 15) u79 79),Z1109,Z1109⟩,⟨Z1924,(R Z5666 u100 100),Z1924,Z1924⟩,⟨(R u113 Z2616 113),(R Z6625 u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3794,Z7806,(R u65 Z434 65)⟩,⟨Z1327,(R (R (R Z5063 u15 15) u79 79) u100 100),Z1327,Z1327⟩,⟨(R u98 Z2164 98),Z6016,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z2893,Z6813,Z2893,Z2893⟩⟩,⟨⟨(R u16 Z572 16),Z4099,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨Z1450,(R (R Z5228 u15 15) u79 79),Z1450,Z1450⟩,⟨(R u45 Z2297 45),(R Z6188 u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R u124 Z3103 124) u128 128),Z7004,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3454,Z7311,(R u65 Z127 65)⟩,⟨(R Z958 u20 20),Z4761,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u16 Z1626 16),(R Z5403 u20 20),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u49 Z2505 49),(R Z6488 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z297,Z3647,Z7621,Z297⟩,⟨Z1146,(R (R Z4928 u15 15) u79 79),Z1146,Z1146⟩,⟨Z1966,Z5738,Z1966,Z1966⟩,⟨Z2705,Z6676,Z2705,Z2705⟩⟩,⟨⟨Z483,Z3852,Z483,Z483⟩,⟨Z1356,Z5097,Z1356,Z1356⟩,⟨Z2198,(R Z6054 u88 88),Z2198,Z2198⟩,⟨(R u124 Z2976 124),Z6857,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z595,(R (R Z4211 u15 15) u79 79),Z595,Z595⟩,⟨(R u29 Z1478 29),(R (R Z5251 u15 15) u79 79),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2318 109),(R Z6246 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3183,(R Z7083 u88 88),Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3268,Z7138,(R u1 Z18 1)⟩,⟨(R u16 Z682 16),Z4378,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1501 29),(R (R Z5283 u15 15) u79 79),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2339 45),Z6368,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z184,Z3527,Z7383,Z184⟩,⟨Z1018,(R Z4788 u20 20),Z1018,Z1018⟩,⟨(R u39 Z1771 39),(R Z5468 u100 100),(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R u113 Z2550 113),Z6573,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z359,Z3712,(R Z7704 u128 128),Z359⟩,⟨(R Z1197 u88 88),Z4986,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u39 Z2037 39),(R Z5907 u88 88),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u120 Z2774 120),Z6726,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z511,Z3885,Z511,Z511⟩,⟨Z1396,(R (R (R Z5193 u15 15) u20 20) u79 79),Z1396,Z1396⟩,⟨Z2239,Z6104,Z2239,Z2239⟩,⟨(R u124 Z3028 124),Z6895,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3339,Z7177,(R u1 Z43 1)⟩,⟨(R u16 Z795 16),(R Z4587 u100 100),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u93 Z1532 93),(R Z5318 u20 20),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2394 45),Z6424,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z256,Z3564,Z7532,Z256⟩,⟨(R u93 Z1070 93),(R Z4849 u100 100),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1836,Z5602,Z1836,Z1836⟩,⟨(R u49 Z2588 49),Z6602,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z380,Z3739,Z7782,Z380⟩,⟨(R u93 Z1292 93),Z5042,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2116 109),Z5994,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2831,Z6759,Z2831,Z2831⟩⟩,⟨⟨(R Z560 u79 79),Z4025,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R (R Z5212 u15 15) u79 79) u100 100),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R Z2268 u60 60),Z6146,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 Z3082 124),Z6966,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3385,Z7267,(R u1 Z99 1)⟩,⟨Z920,Z4740,Z920,Z920⟩,⟨(R u93 Z1590 93),(R (R Z5363 u20 20) u100 100),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2482 u128 128),(R Z6464 u88 88),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z284,Z3593,Z7552,Z284⟩,⟨Z1117,Z4912,Z1117,Z1117⟩,⟨(R Z1947 u34 34),Z5701,(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨(R (R Z2649 u56 56) u60 60),Z6636,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z447 65),Z3800,Z7818,(R u65 Z447 65)⟩,⟨Z1332,(R (R Z5068 u15 15) u79 79),Z1332,Z1332⟩,⟨(R u98 Z2173 98),Z6022,(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨(R u113 Z2928 113),(R Z6822 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z576 16),Z4139,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u124 Z1454 124),(R (R Z5235 u15 15) u79 79),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u45 Z2302 45),Z6202,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7014,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨Z141,Z3469,(R Z7332 u88 88),Z141⟩,⟨Z967,(R (R (R Z4768 u15 15) u20 20) u79 79),Z967,Z967⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5421 u100 100),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2510 113),Z6498,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u39 Z310 39),Z3656,(R Z7635 u88 88),(R u39 Z310 39)⟩,⟨Z1153,(R (R Z4935 u15 15) u79 79),Z1153,Z1153⟩,⟨Z1974,Z5752,Z1974,Z1974⟩,⟨(R u113 Z2719 113),Z6682,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z488,Z3857,Z488,Z488⟩,⟨Z1360,Z5122,Z1360,Z1360⟩,⟨Z2211,Z6066,Z2211,Z2211⟩,⟨(R u124 Z2984 124),Z6863,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z605,(R (R Z4227 u15 15) u79 79),Z605,Z605⟩,⟨(R u93 Z1485 93),(R (R (R Z5258 u15 15) u79 79) u100 100),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2322 109),Z6260,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3207 u128 128),Z7088,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3289 u56 56) u60 60),Z7145,(R u65 Z22 65)⟩,⟨(R Z718 u80 80),Z4451,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1505 29),(R (R Z5296 u15 15) u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2359 109),Z6378,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R Z191 u100 100),Z3533,Z7493,(R Z191 u100 100)⟩,⟨Z1025,Z4800,Z1025,Z1025⟩,⟨(R (R (R Z1812 u97 97) u100 100) u103 103),Z5494,(R (R (R Z1812 u97 97) u100 100) u103 103),(R (R (R Z1812 u97 97) u100 100) u103 103)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z6580,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩⟩,⟨⟨Z363,Z3718,(R Z7717 u128 128),Z363⟩,⟨Z1204,Z4996,Z1204,Z1204⟩,⟨Z2045,Z5958,Z2045,Z2045⟩,⟨Z2778,Z6734,Z2778,Z2778⟩⟩,⟨⟨Z528,Z3979,Z528,Z528⟩,⟨Z1407,(R (R (R Z5197 u15 15) u20 20) u79 79),Z1407,Z1407⟩,⟨Z2243,Z6118,Z2243,Z2243⟩,⟨(R u124 Z3032 124),Z6908,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3355,Z7184,(R u98 (R u65 Z65 65) 98)⟩,⟨(R u16 (R Z802 u15 15) 16),Z4615,(R u16 (R Z802 u15 15) 16),(R u16 (R Z802 u15 15) 16)⟩,⟨(R u93 Z1536 93),(R Z5329 u20 20),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2420 109),Z6432,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z263,Z3570,Z7536,Z263⟩,⟨(R u93 Z1083 93),Z4857,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1840 u34 34),(R Z5612 u100 100),(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u113 Z2602 113),Z6610,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3759,Z7788,(R (R Z400 u80 80) u88 88)⟩,⟨Z1309,Z5050,Z1309,Z1309⟩,⟨Z2136,Z6001,Z2136,Z2136⟩,⟨(R u120 Z2872 120),Z6771,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R Z564 u79 79),Z4051,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1442,(R (R Z5217 u15 15) u79 79),Z1442,Z1442⟩,⟨(R u124 Z2274 124),Z6156,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3092 124),(R Z6975 u88 88),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3413,(R Z7277 u128 128),(R u1 Z103 1)⟩,⟨Z926,Z4749,Z926,Z926⟩,⟨Z1606,(R Z5368 u20 20),Z1606,Z1606⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z6472 u88 88),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z288,Z3601,(R (R Z7577 u88 88) u128 128),Z288⟩,⟨Z1131,Z4920,Z1131,Z1131⟩,⟨(R u98 Z1951 98),Z5718,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6656,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z465,Z3823,Z7825,Z465⟩,⟨Z1344,(R Z5074 u20 20),Z1344,Z1344⟩,⟨Z2178,Z6032,Z2178,Z2178⟩,⟨Z2946,Z6848,Z2946,Z2946⟩⟩,⟨⟨Z580,Z4163,Z580,Z580⟩,⟨(R u124 Z1458 124),(R (R Z5240 u15 15) u79 79),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2308 45),Z6212,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7024,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3475,Z7344,(R Z162 u20 20)⟩,⟨Z971,(R (R Z4772 u15 15) u79 79),Z971,Z971⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5441,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2515 113),Z6508,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z347 u79 79),Z3675,(R Z7657 u88 88),(R Z347 u79 79)⟩,⟨Z1160,(R Z4941 u20 20),Z1160,Z1160⟩,⟨(R u39 Z1987 39),(R Z5777 u100 100),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2754,Z6696,Z2754,Z2754⟩⟩,⟨⟨Z496,Z3873,Z496,Z496⟩,⟨Z1370,Z5143,Z1370,Z1370⟩,⟨Z2220,Z6076,Z2220,Z2220⟩,⟨(R u124 Z2988 124),Z6872,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4245 u15 15) u79 79),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1489 93),(R (R Z5263 u15 15) u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2326 109),Z6270,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3216,Z7093,Z3216,Z3216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3320,Z7153,(R u65 Z28 65)⟩,⟨Z722,Z4519,Z722,Z722⟩,⟨(R u29 Z1509 29),(R (R Z5302 u15 15) u79 79),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2363 109),(R Z6398 u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z218,Z3540,(R Z7504 u88 88),Z218⟩,⟨Z1035,Z4815,Z1035,Z1035⟩,⟨(R (R Z1817 u97 97) u103 103),Z5521,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6588,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩⟩,⟨⟨(R u16 Z367 16),Z3724,Z7770,(R u16 Z367 16)⟩,⟨(R (R Z1226 u20 20) u56 56),Z5006,(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z2071,Z5968,Z2071,Z2071⟩,⟨Z2805,Z6741,Z2805,Z2805⟩⟩,⟨⟨(R Z537 u15 15),Z3994,(R Z537 u15 15),(R Z537 u15 15)⟩,⟨Z1411,(R (R (R Z5202 u15 15) u20 20) u79 79),Z1411,Z1411⟩,⟨Z2249,Z6128,Z2249,Z2249⟩,⟨Z3037,Z6950,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3368,Z7240,(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4667,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1555 29),(R Z5341 u20 20),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u16 Z2451 16),Z6444,(R u16 Z2451 16),(R u16 Z2451 16)⟩⟩,⟨⟨Z269,Z3578,Z7540,Z269⟩,⟨Z1102,(R Z4862 u100 100),Z1102,Z1102⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5646,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u113 Z2612 113),Z6618,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3764,Z7797,(R (R Z404 u80 80) u88 88)⟩,⟨Z1321,(R (R Z5059 u15 15) u79 79),Z1321,Z1321⟩,⟨(R Z2158 u34 34),Z6008,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6777,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z568,Z4075,Z568,Z568⟩,⟨(R u124 Z1446 124),(R (R Z5223 u15 15) u79 79),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2281,Z6178,Z2281,Z2281⟩,⟨(R (R u124 Z3099 124) u128 128),Z6983,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3428,(R Z7292 u128 128),(R u65 Z117 65)⟩,⟨Z933,Z4753,Z933,Z933⟩,⟨Z1621,(R (R Z5376 u20 20) u100 100),Z1621,Z1621⟩,⟨(R u49 Z2493 49),(R Z6480 u88 88),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z293,Z3617,Z7613,Z293⟩,⟨(R Z1142 u88 88),(R (R Z4924 u15 15) u79 79),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1960,Z5724,Z1960,Z1960⟩,⟨(R u124 Z2663 124),Z6666,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z475,Z3843,(R Z7842 u128 128),Z475⟩,⟨Z1350,(R Z5081 u20 20),Z1350,Z1350⟩,⟨Z2185,Z6040,Z2185,Z2185⟩,⟨(R Z2968 u60 60),Z6853,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u16 Z584 16),(R (R Z4195 u15 15) u79 79),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u29 Z1471 29),(R (R Z5246 u15 15) u79 79),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2314 109),Z6224,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3173,Z7037,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3493,Z7365,(R Z166 u20 20)⟩,⟨Z981,(R (R Z4777 u15 15) u79 79),Z981,Z981⟩,⟨(R u98 Z1756 98),(R Z5454 u100 100),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2522,Z6516,Z2522,Z2522⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z3682,(R Z7667 u88 88),(R (R Z351 u79 79) u103 103)⟩,⟨Z1170,(R Z4946 u20 20),Z1170,Z1170⟩,⟨(R u39 Z1999 39),Z5805,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u120 Z2762 120),Z6715,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z502,Z3877,Z502,Z502⟩,⟨Z1381,Z5158,Z1381,Z1381⟩,⟨Z2229,Z6086,Z2229,Z2229⟩,⟨Z2997,Z6876,Z2997,Z2997⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4274 u20 20) u100 100),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1493 93),(R (R (R Z5270 u15 15) u79 79) u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2331 45),Z6277,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3235,(R Z7107 u88 88),Z3235,Z3235⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3261 u128 128),(R (R Z7117 u88 88) u128 128),(R u1 Z5 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4319,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1498 93),(R (R Z5278 u15 15) u79 79),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2336 45),(R Z6354 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z178,Z3503,Z7378,Z178⟩,⟨Z986,(R Z4784 u20 20),Z986,Z986⟩,⟨(R u98 (R Z1763 u97 97) 98),(R Z5464 u100 100),(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u49 Z2529 49),(R Z6530 u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z356,Z3707,(R (R Z7684 u88 88) u128 128),Z356⟩,⟨Z1194,Z4980,Z1194,Z1194⟩,⟨(R u39 Z2032 39),Z5862,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u120 Z2771 120),Z6723,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z508,Z3882,Z508,Z508⟩,⟨Z1392,Z5185,Z1392,Z1392⟩,⟨Z2236,Z6094,Z2236,Z2236⟩,⟨(R Z3021 u60 60),Z6892,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3333,Z7161,(R u1 Z38 1)⟩,⟨(R u16 Z792 16),(R Z4563 u100 100),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u93 Z1529 93),(R Z5314 u20 20),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6416,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨Z244,Z3547,Z7515,Z244⟩,⟨(R Z1041 u88 88),Z4836,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1827,Z5592,Z1827,Z1827⟩,⟨(R u49 Z2579 49),Z6596,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z372,Z3735,Z7776,Z372⟩,⟨(R u93 Z1281 93),(R Z5016 u100 100),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2084 45),(R Z5984 u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2820 120),Z6756,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z548,(R Z4011 u100 100),Z548,Z548⟩,⟨Z1419,(R (R Z5209 u15 15) u79 79),Z1419,Z1419⟩,⟨Z2260,Z6140,Z2260,Z2260⟩,⟨Z3051,Z6962,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3378,Z7260,(R u1 Z90 1)⟩,⟨(R Z905 u20 20),(R (R Z4734 u15 15) u79 79),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1580 93),(R (R Z5353 u20 20) u100 100),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2456,(R Z6458 u88 88),Z2456,Z2456⟩⟩,⟨⟨Z277,Z3586,(R Z7545 u128 128),Z277⟩,⟨Z1111,Z4907,Z1111,Z1111⟩,⟨Z1940,Z5688,Z1940,Z1940⟩,⟨(R u113 Z2617 113),Z6630,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3795,(R Z7807 u128 128),(R u65 Z440 65)⟩,⟨Z1328,(R (R Z5064 u15 15) u79 79),Z1328,Z1328⟩,⟨Z2166,Z6017,Z2166,Z2166⟩,⟨(R u49 Z2895 49),Z6815,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z573,Z4115,Z573,Z573⟩,⟨Z1451,(R (R Z5229 u15 15) u79 79),Z1451,Z1451⟩,⟨(R u45 Z2298 45),Z6192,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R u124 Z3104 124) u128 128),Z7006,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3455,Z7312,(R u65 Z128 65)⟩,⟨(R Z959 u20 20),Z4763,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1628,(R Z5411 u20 20),Z1628,Z1628⟩,⟨(R u113 Z2506 113),(R (R Z6489 u88 88) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z298,Z3649,Z7625,Z298⟩,⟨(R Z1147 u88 88),(R (R Z4930 u15 15) u79 79),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u98 Z1967 98),Z5741,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R u113 Z2708 113),Z6678,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z484,Z3854,Z484,Z484⟩,⟨Z1357,Z5104,Z1357,Z1357⟩,⟨Z2199,(R Z6056 u88 88),Z2199,Z2199⟩,⟨Z2978,Z6858,Z2978,Z2978⟩⟩,⟨⟨Z599,(R (R (R Z4214 u15 15) u79 79) u100 100),Z599,Z599⟩,⟨(R u29 Z1480 29),(R (R Z5252 u15 15) u79 79),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2319 109),(R Z6248 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3202,Z7084,Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3274,Z7139,(R u65 Z19 65)⟩,⟨Z688,Z4385,Z688,Z688⟩,⟨(R u29 Z1502 29),(R (R Z5284 u15 15) u79 79),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2356 109),Z6370,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z188,Z3528,Z7386,Z188⟩,⟨Z1019,(R (R Z4789 u20 20) u100 100),Z1019,Z1019⟩,⟨(R u39 Z1772 39),Z5476,(R u39 Z1772 39),(R u39 Z1772 39)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z6574,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩⟩,⟨⟨Z360,Z3713,Z7710,Z360⟩,⟨(R Z1198 u88 88),Z4989,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u39 Z2039 39),Z5935,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u120 Z2775 120),Z6728,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z512,Z3886,Z512,Z512⟩,⟨Z1402,(R (R (R Z5194 u15 15) u20 20) u79 79),Z1402,Z1402⟩,⟨Z2240,Z6106,Z2240,Z2240⟩,⟨(R u124 Z3029 124),Z6896,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3351,Z7179,(R u65 Z62 65)⟩,⟨(R u16 Z796 16),Z4595,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1533 93),(R Z5321 u20 20),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6426,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨Z257,Z3566,Z7533,Z257⟩,⟨(R u93 Z1076 93),Z4850,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1837,Z5603,Z1837,Z1837⟩,⟨(R u49 Z2589 49),Z6604,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z383,Z3741,Z7785,Z383⟩,⟨(R u93 Z1293 93),Z5045,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2121 109),Z5996,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2839 u103 103),Z6762,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z561 u79 79),Z4031,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R Z5213 u15 15) u79 79),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2269,Z6148,Z2269,Z2269⟩,⟨(R u124 Z3086 124),(R Z6971 u88 88),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3392,Z7270,(R u1 Z100 1)⟩,⟨Z921,Z4744,Z921,Z921⟩,⟨(R u93 Z1592 93),(R Z5364 u20 20),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2483 u80 80),(R Z6466 u88 88),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z285,Z3594,Z7555,Z285⟩,⟨Z1119,Z4915,Z1119,Z1119⟩,⟨Z1948,(R Z5710 u100 100),Z1948,Z1948⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6640,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z455,Z3809,Z7821,Z455⟩,⟨Z1335,(R (R Z5071 u15 15) u79 79),Z1335,Z1335⟩,⟨Z2175,Z6024,Z2175,Z2175⟩,⟨(R u113 Z2933 113),(R Z6823 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u16 Z577 16),Z4147,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u124 Z1455 124),(R (R Z5236 u15 15) u79 79),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2303 45),Z6203,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7016,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨Z150,Z3471,(R Z7334 u88 88),Z150⟩,⟨Z968,(R (R Z4769 u15 15) u79 79),Z968,Z968⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5432,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2511 113),Z6500,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z321 u15 15),Z3671,(R Z7653 u88 88),(R Z321 u15 15)⟩,⟨Z1154,(R (R Z4936 u15 15) u79 79),Z1154,Z1154⟩,⟨(R u39 Z1978 39),(R Z5756 u100 100),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u113 Z2720 113),Z6683,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z489,Z3861,Z489,Z489⟩,⟨Z1362,Z5132,Z1362,Z1362⟩,⟨Z2212,Z6068,Z2212,Z2212⟩,⟨(R u124 Z2985 124),Z6864,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z606,(R (R Z4231 u15 15) u79 79),Z606,Z606⟩,⟨(R u93 Z1486 93),(R (R Z5259 u15 15) u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2323 109),Z6262,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3208 u128 128),Z7089,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3317,Z7146,(R u65 Z24 65)⟩,⟨(R Z719 u80 80),Z4479,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1506 29),(R (R Z5297 u15 15) u79 79),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2360 109),Z6382,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z192 u100 100),Z3534,Z7494,(R Z192 u100 100)⟩,⟨Z1029,(R Z4803 u100 100),Z1029,Z1029⟩,⟨(R (R (R Z1813 u97 97) u100 100) u103 103),Z5502,(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R (R Z1813 u97 97) u100 100) u103 103)⟩,⟨(R u113 Z2555 113),Z6582,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u16 Z364 16),Z3719,Z7721,(R u16 Z364 16)⟩,⟨Z1209,Z4997,Z1209,Z1209⟩,⟨Z2048,Z5960,Z2048,Z2048⟩,⟨Z2780,(R Z6736 u88 88),Z2780,Z2780⟩⟩,⟨⟨(R Z533 u15 15),(R (R Z3983 u15 15) u79 79),(R Z533 u15 15),(R Z533 u15 15)⟩,⟨Z1408,(R (R (R (R Z5198 u15 15) u20 20) u79 79) u100 100),Z1408,Z1408⟩,⟨Z2244,Z6120,Z2244,Z2244⟩,⟨(R u124 Z3033 124),Z6911,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3357,Z7206,(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4619,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1552,(R (R Z5330 u20 20) u100 100),Z1552,Z1552⟩,⟨(R (R Z2433 u79 79) u103 103),Z6434,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩⟩,⟨⟨Z266,Z3572,Z7537,Z266⟩,⟨Z1091,Z4858,Z1091,Z1091⟩,⟨Z1871,Z5618,Z1871,Z1871⟩,⟨(R u113 Z2603 113),Z6614,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3761,Z7789,(R Z401 u80 80)⟩,⟨Z1310,Z5056,Z1310,Z1310⟩,⟨Z2139,Z6002,Z2139,Z2139⟩,⟨(R u120 Z2878 120),Z6772,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z565,(R (R Z4054 u15 15) u79 79),Z565,Z565⟩,⟨(R u124 Z1443 124),(R (R Z5220 u15 15) u79 79),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2275,Z6164,Z2275,Z2275⟩,⟨(R u124 Z3093 124),(R Z6976 u88 88),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3417,Z7278,(R u1 Z104 1)⟩,⟨Z927,Z4750,Z927,Z927⟩,⟨(R u16 Z1612 16),(R Z5371 u20 20),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R (R Z2487 u80 80) u128 128),(R Z6474 u88 88),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨Z289,Z3613,Z7603,Z289⟩,⟨Z1138,(R (R (R Z4921 u15 15) u20 20) u79 79),Z1138,Z1138⟩,⟨Z1954,Z5719,Z1954,Z1954⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6658,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z469,Z3830,Z7834,Z469⟩,⟨Z1347,(R Z5075 u20 20),Z1347,Z1347⟩,⟨(R u98 Z2179 98),Z6034,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z2953,Z6849,Z2953,Z2953⟩⟩,⟨⟨Z581,Z4183,Z581,Z581⟩,⟨(R u124 Z1459 124),(R (R Z5241 u15 15) u79 79),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u45 Z2310 45),Z6214,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3158,(R Z7026 u128 128),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z163,Z3488,Z7362,Z163⟩,⟨Z972,(R (R Z4773 u15 15) u79 79),Z972,Z972⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5442,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2517 113),Z6510,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z3677,(R Z7658 u88 88),(R (R Z348 u79 79) u103 103)⟩,⟨Z1164,(R (R Z4942 u20 20) u100 100),Z1164,Z1164⟩,⟨(R u39 Z1989 39),(R Z5782 u100 100),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R Z2755 u56 56),Z6704,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z497,Z3874,Z497,Z497⟩,⟨Z1374,Z5146,Z1374,Z1374⟩,⟨Z2222,Z6078,Z2222,Z2222⟩,⟨Z2989,(R Z6873 u128 128),Z2989,Z2989⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4247 u15 15) u79 79),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1490 93),(R (R Z5266 u15 15) u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2328 109),Z6272,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3232,(R Z7094 u128 128),Z3232,Z3232⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3321,Z7154,(R (R u65 Z34 65) u97 97)⟩,⟨(R u16 Z788 16),Z4527,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u29 Z1510 29),(R (R Z5305 u15 15) u79 79),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2364 109),(R Z6402 u88 88),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3542,(R Z7505 u88 88),(R u65 Z221 65)⟩,⟨(R Z1036 u88 88),(R Z4816 u100 100),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1823,Z5526,Z1823,Z1823⟩,⟨Z2575,Z6589,Z2575,Z2575⟩⟩,⟨⟨(R u16 Z368 16),Z3725,Z7771,(R u16 Z368 16)⟩,⟨(R (R Z1227 u20 20) u56 56),Z5007,(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨(R u120 Z2072 120),Z5974,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u39 Z2807 39),Z6742,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z541,Z3995,Z541,Z541⟩,⟨Z1412,(R (R (R Z5203 u15 15) u20 20) u79 79),Z1412,Z1412⟩,⟨Z2251,Z6133,Z2251,Z2251⟩,⟨Z3038,Z6951,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3372,Z7241,(R u98 (R u65 Z70 65) 98)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4671,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1557 29),(R (R Z5342 u20 20) u100 100),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2452,(R Z6448 u128 128),Z2452,Z2452⟩⟩,⟨⟨Z270,Z3579,Z7541,Z270⟩,⟨Z1106,(R Z4866 u100 100),Z1106,Z1106⟩,⟨(R u109 Z1905 109),Z5654,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2613 113),Z6620,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3765,Z7798,(R (R Z405 u80 80) u88 88)⟩,⟨Z1322,(R (R Z5060 u15 15) u79 79),Z1322,Z1322⟩,⟨Z2159,Z6010,Z2159,Z2159⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),Z6798,(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨Z569,Z4079,Z569,Z569⟩,⟨Z1447,(R (R Z5224 u15 15) u79 79),Z1447,Z1447⟩,⟨(R u124 Z2284 124),Z6182,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R (R u124 Z3100 124) u128 128),Z6986,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3430,Z7307,(R u65 Z118 65)⟩,⟨Z934,Z4755,Z934,Z934⟩,⟨(R u16 Z1623 16),(R (R Z5377 u20 20) u100 100),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2494 49),(R Z6482 u88 88),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z294,Z3619,Z7614,Z294⟩,⟨(R Z1143 u88 88),(R (R Z4925 u15 15) u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u98 Z1961 98),Z5732,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6668,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z478,Z3847,Z7844,Z478⟩,⟨Z1353,(R Z5087 u20 20),Z1353,Z1353⟩,⟨Z2189,Z6046,Z2189,Z2189⟩,⟨(R Z2970 u60 60),Z6854,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z585,(R (R Z4203 u15 15) u79 79),Z585,Z585⟩,⟨(R u29 Z1473 29),(R (R Z5247 u15 15) u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2315 109),Z6228,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3180,Z7039,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3495,Z7368,(R Z167 u20 20)⟩,⟨Z982,(R (R Z4778 u15 15) u79 79),Z982,Z982⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u100 100),Z5458,(R (R u98 (R Z1759 u97 97) 98) u100 100),(R (R u98 (R Z1759 u97 97) 98) u100 100)⟩,⟨(R u49 Z2523 49),Z6520,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3683,(R Z7669 u88 88),(R (R Z352 u79 79) u103 103)⟩,⟨Z1172,(R Z4947 u20 20),Z1172,Z1172⟩,⟨(R u39 Z2001 39),Z5816,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u120 Z2763 120),Z6717,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z503,Z3878,Z503,Z503⟩,⟨Z1382,Z5163,Z1382,Z1382⟩,⟨Z2230,Z6088,Z2230,Z2230⟩,⟨Z2999,(R Z6877 u128 128),Z2999,Z2999⟩⟩,⟨⟨(R Z617 u80 80),Z4313,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1494 93),(R (R (R Z5271 u15 15) u79 79) u100 100),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2332 45),Z6280,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3237,(R Z7109 u88 88),Z3237,Z3237⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3263,Z7119,(R u1 Z7 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4330 u100 100),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1499 93),(R (R Z5279 u15 15) u79 79),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2337 45),Z6358,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z179,Z3505,Z7381,Z179⟩,⟨Z988,(R Z4785 u20 20),Z988,Z988⟩,⟨Z1765,(R Z5466 u100 100),Z1765,Z1765⟩,⟨(R u49 Z2531 49),Z6570,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z357,Z3708,Z7700,Z357⟩,⟨(R Z1195 u88 88),(R Z4981 u100 100),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u39 Z2034 39),Z5868,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u120 Z2772 120),Z6724,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z509,Z3883,Z509,Z509⟩,⟨Z1394,Z5186,Z1394,Z1394⟩,⟨Z2237,Z6096,Z2237,Z2237⟩,⟨(R Z3023 u60 60),Z6893,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3335,Z7165,(R u1 Z40 1)⟩,⟨(R u16 Z793 16),(R Z4567 u100 100),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1530 93),(R Z5316 u20 20),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2385 45),Z6418,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z247,Z3550,Z7516,Z247⟩,⟨Z1042,Z4837,Z1042,Z1042⟩,⟨Z1828,Z5593,Z1828,Z1828⟩,⟨(R u49 Z2586 49),(R Z6598 u128 128),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u16 Z373 16),Z3737,Z7777,(R u16 Z373 16)⟩,⟨(R u93 Z1286 93),Z5022,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2110 109),Z5986,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2822 120),Z6757,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z554,Z4015,Z554,Z554⟩,⟨Z1425,(R (R Z5210 u15 15) u79 79),Z1425,Z1425⟩,⟨(R Z2266 u60 60),Z6142,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3080 124),Z6964,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3382,Z7263,(R u1 Z91 1)⟩,⟨(R Z906 u20 20),Z4736,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1581 93),(R Z5357 u20 20),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2466,(R Z6460 u88 88),Z2466,Z2466⟩⟩,⟨⟨Z281,Z3589,Z7546,Z281⟩,⟨Z1114,Z4910,Z1114,Z1114⟩,⟨(R Z1945 u34 34),Z5693,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2626,Z6632,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z441 65),Z3797,Z7810,(R u65 Z441 65)⟩,⟨Z1329,(R (R Z5066 u15 15) u79 79),Z1329,Z1329⟩,⟨(R u98 Z2170 98),Z6018,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z2916,(R Z6820 u88 88),Z2916,Z2916⟩⟩,⟨⟨Z574,(R (R Z4123 u15 15) u79 79),Z574,Z574⟩,⟨(R u124 Z1452 124),(R (R Z5230 u15 15) u79 79),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2299 45),Z6198,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7007,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3456,Z7313,(R u65 Z129 65)⟩,⟨(R Z960 u20 20),Z4766,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5418,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2507 113),(R (R Z6490 u88 88) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z299,Z3651,(R Z7629 u128 128),Z299⟩,⟨Z1148,(R (R Z4931 u15 15) u79 79),Z1148,Z1148⟩,⟨(R u98 Z1968 98),Z5742,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u113 Z2713 113),Z6680,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z485,Z3855,Z485,Z485⟩,⟨Z1358,(R Z5117 u100 100),Z1358,Z1358⟩,⟨Z2209,Z6058,Z2209,Z2209⟩,⟨Z2979,Z6861,Z2979,Z2979⟩⟩,⟨⟨Z600,(R (R (R Z4215 u15 15) u79 79) u100 100),Z600,Z600⟩,⟨(R u29 Z1483 29),(R (R Z5253 u15 15) u79 79),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2320 109),Z6252,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3205 u128 128),Z7086,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3280,Z7142,(R u65 Z20 65)⟩,⟨Z696,Z4387,Z696,Z696⟩,⟨(R u29 Z1503 29),(R (R Z5292 u15 15) u79 79),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2357 109),Z6372,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z189 u100 100),Z3530,Z7390,(R Z189 u100 100)⟩,⟨Z1023,(R Z4797 u20 20),Z1023,Z1023⟩,⟨(R u39 Z1783 39),Z5479,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2552 113),Z6576,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u16 Z361 16),Z3715,Z7715,(R u16 Z361 16)⟩,⟨(R Z1199 u88 88),Z4990,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2041,Z5954,Z2041,Z2041⟩,⟨(R u120 Z2776 120),Z6729,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z515,Z3889,Z515,Z515⟩,⟨Z1403,(R (R (R Z5195 u15 15) u20 20) u79 79),Z1403,Z1403⟩,⟨Z2241,Z6108,Z2241,Z2241⟩,⟨(R u124 Z3030 124),Z6897,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3352,Z7181,(R u65 Z63 65)⟩,⟨(R u16 Z797 16),Z4599,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u93 Z1534 93),(R Z5325 u20 20),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2409 109),Z6428,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z261,Z3568,Z7534,Z261⟩,⟨(R u93 Z1077 93),Z4852,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1838,(R Z5608 u100 100),Z1838,Z1838⟩,⟨(R u49 Z2590 49),Z6606,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z386,Z3756,(R Z7786 u128 128),Z386⟩,⟨Z1304,Z5046,Z1304,Z1304⟩,⟨(R u109 Z2122 109),Z5998,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 Z2867 120),Z6768,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z562,Z4043,Z562,Z562⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z5215 u15 15) u79 79),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u124 Z2271 124),Z6150,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z3087 124),(R Z6973 u88 88),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3397,Z7273,(R u1 Z101 1)⟩,⟨Z922,Z4745,Z922,Z922⟩,⟨(R u93 Z1594 93),(R Z5366 u20 20),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2484 u80 80) u128 128),(R Z6468 u88 88),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z286,Z3595,Z7559,Z286⟩,⟨Z1120,Z4916,Z1120,Z1120⟩,⟨(R Z1949 u34 34),(R Z5711 u100 100),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R (R Z2651 u20 20) u56 56),Z6648,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z459,Z3811,Z7823,Z459⟩,⟨Z1341,(R (R Z5072 u15 15) u79 79),Z1341,Z1341⟩,⟨(R u98 Z2176 98),(R Z6026 u128 128),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R u113 Z2934 113),Z6831,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z578 16),(R Z4151 u100 100),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1456,(R (R (R Z5237 u15 15) u79 79) u100 100),Z1456,Z1456⟩,⟨(R u45 Z2305 45),Z6204,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7017,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨Z156,Z3472,(R Z7336 u88 88),Z156⟩,⟨Z969,(R (R Z4770 u15 15) u79 79),Z969,Z969⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5434,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2512 113),Z6502,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z329,Z3672,(R Z7654 u88 88),Z329⟩,⟨Z1155,(R Z4939 u20 20),Z1155,Z1155⟩,⟨(R u39 Z1983 39),(R Z5772 u100 100),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2731,Z6684,Z2731,Z2731⟩⟩,⟨⟨Z491,Z3866,Z491,Z491⟩,⟨Z1368,(R Z5138 u100 100),Z1368,Z1368⟩,⟨Z2217,Z6070,Z2217,Z2217⟩,⟨(R u124 Z2986 124),Z6867,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z607,(R (R Z4234 u15 15) u79 79),Z607,Z607⟩,⟨(R u93 Z1487 93),(R (R Z5261 u15 15) u79 79),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2324 109),Z6264,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3209,Z7091,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3318,Z7150,(R u65 Z25 65)⟩,⟨(R Z720 u80 80),Z4487,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1507 29),(R (R Z5298 u15 15) u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2361 109),Z6386,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R Z193 u100 100),Z3536,Z7495,(R Z193 u100 100)⟩,⟨Z1030,Z4804,Z1030,Z1030⟩,⟨(R (R (R Z1814 u97 97) u100 100) u103 103),Z5510,(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R (R Z1814 u97 97) u100 100) u103 103)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6584,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩⟩,⟨⟨Z365,Z3721,Z7725,Z365⟩,⟨Z1215,(R Z5002 u100 100),Z1215,Z1215⟩,⟨(R Z2056 u56 56),Z5962,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z2785,Z6739,Z2785,Z2785⟩⟩,⟨⟨(R Z534 u15 15),Z3990,(R Z534 u15 15),(R Z534 u15 15)⟩,⟨Z1409,(R (R (R Z5199 u15 15) u20 20) u79 79),Z1409,Z1409⟩,⟨Z2246,(R Z6122 u88 88),Z2246,Z2246⟩,⟨(R u124 Z3034 124),(R Z6920 u88 88),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3359,Z7207,(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4651,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1553,(R Z5334 u20 20),Z1553,Z1553⟩,⟨Z2435,Z6436,Z2435,Z2435⟩⟩,⟨⟨Z267,Z3574,(R Z7538 u128 128),Z267⟩,⟨Z1095,(R Z4859 u100 100),Z1095,Z1095⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5633,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2604 113),Z6616,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z402 u88 88),Z3762,(R Z7790 u128 128),(R Z402 u88 88)⟩,⟨Z1315,(R (R (R Z5057 u15 15) u20 20) u79 79),Z1315,Z1315⟩,⟨Z2152,Z6004,Z2152,Z2152⟩,⟨(R (R u120 Z2887 120) u128 128),Z6773,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z4055 u15 15) u79 79),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1444,(R (R Z5221 u15 15) u79 79),Z1444,Z1444⟩,⟨(R u124 Z2278 124),Z6170,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3094 124),(R Z6977 u88 88),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3422,Z7281,(R u65 Z115 65)⟩,⟨Z930,(R (R Z4751 u15 15) u79 79),Z930,Z930⟩,⟨(R u16 Z1614 16),(R Z5372 u20 20),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u49 Z2490 49),(R Z6476 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z290,Z3614,Z7607,Z290⟩,⟨Z1139,(R (R Z4922 u15 15) u79 79),Z1139,Z1139⟩,⟨(R u98 Z1956 98),Z5720,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6660,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z471,Z3839,Z7835,Z471⟩,⟨Z1348,(R Z5077 u20 20),Z1348,Z1348⟩,⟨(R u98 Z2180 98),Z6036,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z2965,Z6850,Z2965,Z2965⟩⟩,⟨⟨(R u16 Z582 16),(R (R (R Z4190 u15 15) u20 20) u79 79),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1460,(R (R Z5242 u15 15) u79 79),Z1460,Z1460⟩,⟨(R u45 Z2312 45),Z6218,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3169,Z7029,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3489,Z7363,(R Z164 u20 20)⟩,⟨Z979,(R (R (R Z4774 u15 15) u79 79) u100 100),Z979,Z979⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5443,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2519 113),Z6512,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3679,(R (R Z7659 u88 88) u128 128),(R Z349 u103 103)⟩,⟨Z1165,(R Z4943 u20 20),Z1165,Z1165⟩,⟨(R u39 Z1996 39),Z5800,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R Z2757 u56 56),Z6713,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z498,Z3875,Z498,Z498⟩,⟨Z1377,(R Z5151 u100 100),Z1377,Z1377⟩,⟨Z2223,Z6080,Z2223,Z2223⟩,⟨Z2990,Z6874,Z2990,Z2990⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4251 u15 15) u79 79),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1491 93),(R (R Z5267 u15 15) u79 79),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2329,Z6274,Z2329,Z2329⟩,⟨Z3233,Z7100,Z3233,Z3233⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3323,Z7155,Z35⟩,⟨(R u16 Z789 16),Z4531,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1526,(R (R Z5306 u15 15) u79 79),Z1526,Z1526⟩,⟨(R u109 Z2365 109),(R Z6404 u88 88),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3543,(R Z7506 u88 88),(R u65 Z226 65)⟩,⟨(R Z1037 u88 88),Z4820,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1824,Z5527,Z1824,Z1824⟩,⟨(R u49 Z2576 49),Z6590,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z369,Z3729,Z7773,Z369⟩,⟨Z1254,Z5010,Z1254,Z1254⟩,⟨(R u120 Z2076 120),Z5978,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u120 Z2815 120),Z6748,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z542,Z3999,Z542,Z542⟩,⟨Z1413,(R (R (R Z5206 u15 15) u20 20) u79 79),Z1413,Z1413⟩,⟨Z2253,Z6134,Z2253,Z2253⟩,⟨Z3042,Z6952,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3373,Z7242,(R u98 (R u65 Z71 65) 98)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4674,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1564 29),(R Z5345 u20 20),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u16 Z2453 16),(R Z6450 u88 88),(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨Z273,Z3581,Z7542,Z273⟩,⟨Z1107,Z4869,Z1107,Z1107⟩,⟨(R u109 Z1906 109),Z5658,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2614 113),Z6622,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z406,Z3767,Z7801,Z406⟩,⟨Z1323,(R (R Z5061 u15 15) u79 79),Z1323,Z1323⟩,⟨(R Z2160 u34 34),Z6012,(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),Z6801,(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u16 Z570 16),Z4087,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u124 Z1448 124),(R (R (R Z5225 u15 15) u79 79) u100 100),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u124 Z2287 124),Z6184,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R (R u124 Z3101 124) u128 128),Z7002,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3451,(R Z7308 u88 88),(R u65 Z125 65)⟩,⟨Z936,Z4757,Z936,Z936⟩,⟨Z1624,(R Z5385 u20 20),Z1624,Z1624⟩,⟨(R u49 Z2495 49),(R Z6484 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z295,Z3620,Z7616,Z295⟩,⟨(R Z1144 u88 88),(R (R Z4926 u15 15) u79 79),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u98 Z1962 98),Z5733,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u124 (R u120 Z2672 120) 124),(R Z6672 u128 128),(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩⟩,⟨⟨Z481,Z3849,Z7846,Z481⟩,⟨Z1354,Z5089,Z1354,Z1354⟩,⟨Z2191,Z6050,Z2191,Z2191⟩,⟨(R u124 Z2973 124),(R Z6855 u128 128),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z593,(R (R Z4207 u15 15) u79 79),Z593,Z593⟩,⟨(R u29 Z1475 29),(R (R (R Z5248 u15 15) u79 79) u100 100),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2316 109),Z6238,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3181,Z7054,Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z172,Z3498,Z7371,Z172⟩,⟨Z983,(R (R Z4779 u15 15) u79 79),Z983,Z983⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u100 100),Z5459,(R (R u98 (R Z1760 u97 97) 98) u100 100),(R (R u98 (R Z1760 u97 97) 98) u100 100)⟩,⟨(R u49 Z2524 49),Z6524,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z353,Z3684,(R Z7671 u88 88),Z353⟩,⟨Z1187,(R Z4950 u20 20),Z1187,Z1187⟩,⟨(R u39 Z2002 39),Z5841,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u120 Z2764 120),Z6718,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z504,Z3879,Z504,Z504⟩,⟨Z1383,Z5173,Z1383,Z1383⟩,⟨Z2232,Z6089,Z2232,Z2232⟩,⟨Z3015,Z6887,Z3015,Z3015⟩⟩,⟨⟨Z618,Z4314,Z618,Z618⟩,⟨(R u93 Z1495 93),(R (R (R Z5272 u15 15) u79 79) u100 100),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2333 45),Z6284,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3258 u128 128),(R Z7110 u88 88),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3267,Z7137,(R u1 Z8 1)⟩,⟨Z671,Z4351,Z671,Z671⟩,⟨Z1500,(R (R Z5280 u15 15) u79 79),Z1500,Z1500⟩,⟨(R u45 Z2338 45),Z6366,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z181,Z3506,(R Z7382 u128 128),Z181⟩,⟨Z1017,(R Z4786 u20 20),Z1017,Z1017⟩,⟨(R u39 Z1770 39),(R Z5467 u100 100),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2549 113),Z6572,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3710,Z7703,(R u16 Z358 16)⟩,⟨(R Z1196 u88 88),Z4985,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u39 Z2035 39),Z5875,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u120 Z2773 120),Z6725,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z510,Z3884,Z510,Z510⟩,⟨Z1395,Z5192,Z1395,Z1395⟩,⟨Z2238,Z6102,Z2238,Z2238⟩,⟨(R u124 Z3026 124),Z6894,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3337,(R Z7169 u128 128),(R u1 Z41 1)⟩,⟨(R u16 Z794 16),(R Z4583 u100 100),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u93 Z1531 93),(R (R Z5317 u20 20) u100 100),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6420,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z249,Z3563,Z7531,Z249⟩,⟨(R u29 Z1044 29),Z4847,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1835,Z5599,Z1835,Z1835⟩,⟨(R u49 Z2587 49),(R Z6600 u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z376,Z3738,Z7780,Z376⟩,⟨(R u93 Z1287 93),Z5037,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2115 109),Z5988,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2828,Z6758,Z2828,Z2828⟩⟩,⟨⟨(R Z559 u79 79),Z4023,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R (R Z1435 u20 20) u60 60),(R (R Z5211 u15 15) u79 79),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R Z2267 u60 60),Z6144,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3081 124),Z6965,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3384,Z7266,(R u1 Z92 1)⟩,⟨(R Z907 u20 20),Z4738,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1583 93),(R Z5358 u20 20),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2472,(R Z6462 u88 88),Z2472,Z2472⟩⟩,⟨⟨Z282,Z3591,Z7550,Z282⟩,⟨Z1116,(R Z4911 u100 100),Z1116,Z1116⟩,⟨(R Z1946 u34 34),Z5696,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2628,Z6634,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z446 65),Z3799,Z7815,(R u65 Z446 65)⟩,⟨Z1330,(R (R Z5067 u15 15) u79 79),Z1330,Z1330⟩,⟨(R u98 Z2171 98),Z6020,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u113 Z2921 113),(R Z6821 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z575,Z4138,Z575,Z575⟩,⟨Z1453,(R (R Z5233 u15 15) u79 79),Z1453,Z1453⟩,⟨(R u45 Z2301 45),Z6200,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7008 u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3458,Z7314,(R u65 Z130 65)⟩,⟨Z962,Z4767,Z962,Z962⟩,⟨(R (R Z1654 u88 88) u128 128),Z5420,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2508 113),(R (R Z6492 u88 88) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z300,Z3653,(R Z7634 u88 88),Z300⟩,⟨Z1149,(R (R Z4932 u15 15) u79 79),Z1149,Z1149⟩,⟨(R u98 Z1969 98),Z5745,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u113 Z2714 113),Z6681,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z486,Z3856,Z486,Z486⟩,⟨Z1359,Z5118,Z1359,Z1359⟩,⟨Z2210,Z6060,Z2210,Z2210⟩,⟨(R u124 Z2983 124),(R Z6862 u128 128),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z601,(R (R Z4219 u15 15) u79 79),Z601,Z601⟩,⟨(R u93 Z1484 93),(R (R Z5256 u15 15) u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2321 109),Z6258,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3206 u128 128),Z7087,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3286 u56 56) u60 60),Z7143,(R u65 Z21 65)⟩,⟨Z715,Z4435,Z715,Z715⟩,⟨(R u29 Z1504 29),(R (R Z5293 u15 15) u79 79),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2358 109),Z6374,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R Z190 u100 100),Z3531,Z7492,(R Z190 u100 100)⟩,⟨Z1024,Z4799,Z1024,Z1024⟩,⟨Z1789,Z5489,Z1789,Z1789⟩,⟨(R u113 Z2553 113),Z6578,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u16 Z362 16),Z3716,Z7716,(R u16 Z362 16)⟩,⟨Z1203,(R Z4992 u100 100),Z1203,Z1203⟩,⟨Z2043,Z5956,Z2043,Z2043⟩,⟨Z2777,(R Z6730 u128 128),Z2777,Z2777⟩⟩,⟨⟨Z522,Z3892,Z522,Z522⟩,⟨Z1406,(R (R (R Z5196 u15 15) u20 20) u79 79),Z1406,Z1406⟩,⟨Z2242,Z6114,Z2242,Z2242⟩,⟨(R u124 Z3031 124),Z6901,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3353,Z7183,(R u65 Z64 65)⟩,⟨(R u16 (R Z798 u15 15) 16),Z4603,(R u16 (R Z798 u15 15) 16),(R u16 (R Z798 u15 15) 16)⟩,⟨(R u93 Z1535 93),(R Z5328 u20 20),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2411 109),Z6430,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z262,Z3569,Z7535,Z262⟩,⟨(R u93 Z1082 93),Z4854,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1839 u34 34),(R Z5611 u100 100),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u49 Z2591 49),Z6608,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z392,Z3758,Z7787,Z392⟩,⟨Z1307,Z5049,Z1307,Z1307⟩,⟨(R Z2133 u97 97),Z6000,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u120 Z2869 120),Z6770,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z563 u79 79),Z4047,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1440,(R (R Z5216 u15 15) u79 79),Z1440,Z1440⟩,⟨Z2272,Z6154,Z2272,Z2272⟩,⟨(R u124 Z3088 124),(R Z6974 u88 88),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3399,Z7276,(R u1 Z102 1)⟩,⟨Z924,Z4746,Z924,Z924⟩,⟨(R Z1604 u79 79),(R Z5367 u20 20),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z6470 u88 88),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z287,Z3596,(R Z7571 u88 88),Z287⟩,⟨Z1127,Z4919,Z1127,Z1127⟩,⟨(R Z1950 u34 34),(R Z5716 u100 100),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6654,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z460,Z3813,Z7824,Z460⟩,⟨Z1343,(R Z5073 u20 20),Z1343,Z1343⟩,⟨(R u98 Z2177 98),Z6030,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z2942,Z6832,Z2942,Z2942⟩⟩,⟨⟨Z579,Z4155,Z579,Z579⟩,⟨(R u124 Z1457 124),(R (R Z5238 u15 15) u79 79),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 Z2306 45),Z6210,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7022,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨Z159,Z3473,(R Z7341 u88 88),Z159⟩,⟨Z970,(R (R Z4771 u15 15) u79 79),Z970,Z970⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z5438,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2514 113),Z6504,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z332,Z3674,(R Z7655 u88 88),Z332⟩,⟨Z1158,(R Z4940 u20 20),Z1158,Z1158⟩,⟨(R u39 Z1984 39),(R Z5774 u100 100),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2734,Z6692,Z2734,Z2734⟩⟩,⟨⟨Z492,Z3868,Z492,Z492⟩,⟨Z1369,Z5141,Z1369,Z1369⟩,⟨Z2219,Z6074,Z2219,Z2219⟩,⟨(R u124 Z2987 124),Z6869,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z611,(R (R Z4235 u15 15) u79 79),Z611,Z611⟩,⟨(R u93 Z1488 93),(R (R Z5262 u15 15) u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2325 109),Z6268,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3211,Z7092,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3319,Z7152,(R u65 Z26 65)⟩,⟨(R Z721 u80 80),(R Z4515 u100 100),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1508 29),(R (R Z5301 u15 15) u79 79),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2362 109),Z6390,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3538,(R Z7503 u88 88),(R u1 Z195 1)⟩,⟨Z1031,Z4811,Z1031,Z1031⟩,⟨(R (R Z1815 u97 97) u100 100),Z5512,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u113 Z2557 113),Z6586,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z366,Z3722,Z7769,Z366⟩,⟨(R (R Z1224 u20 20) u56 56),Z5003,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u120 Z2070 120),Z5966,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2787,Z6740,Z2787,Z2787⟩⟩,⟨⟨Z536,Z3991,Z536,Z536⟩,⟨Z1410,(R (R (R Z5201 u15 15) u20 20) u79 79),Z1410,Z1410⟩,⟨Z2247,(R Z6124 u88 88),Z2247,Z2247⟩,⟨(R u124 Z3035 124),(R Z6947 u88 88),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3366,Z7209,(R u98 (R u65 Z68 65) 98)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4655,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1554 29),(R Z5335 u20 20),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u16 Z2444 16),Z6440,(R u16 Z2444 16),(R u16 Z2444 16)⟩⟩,⟨⟨Z268,Z3575,Z7539,Z268⟩,⟨Z1096,(R Z4861 u100 100),Z1096,Z1096⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5641,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u113 Z2605 113),Z6617,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z3763,Z7794,(R (R Z403 u80 80) u88 88)⟩,⟨Z1316,(R (R Z5058 u15 15) u79 79),Z1316,Z1316⟩,⟨(R Z2157 u34 34),Z6006,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),Z6774,(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z567,Z4071,Z567,Z567⟩,⟨Z1445,(R (R Z5222 u15 15) u79 79),Z1445,Z1445⟩,⟨(R u124 Z2280 124),Z6172,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u124 Z3098 124),(R (R Z6981 u88 88) u128 128),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3427,Z7285,(R u65 Z116 65)⟩,⟨Z932,(R Z4752 u20 20),Z932,Z932⟩,⟨(R u16 Z1616 16),(R (R Z5373 u20 20) u100 100),(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u49 Z2492 49),(R Z6478 u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z291,Z3615,Z7610,Z291⟩,⟨Z1140,(R (R Z4923 u15 15) u79 79),Z1140,Z1140⟩,⟨(R u98 Z1957 98),Z5723,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u120 Z2661 120),Z6662,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z472,Z3842,Z7840,Z472⟩,⟨Z1349,(R (R Z5078 u20 20) u100 100),Z1349,Z1349⟩,⟨(R u98 Z2182 98),Z6038,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨(R Z2967 u60 60),Z6851,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u16 Z583 16),(R (R Z4194 u15 15) u79 79),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u29 Z1469 29),(R (R Z5245 u15 15) u79 79),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2313 109),Z6220,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3171,(R Z7030 u128 128),Z3171,Z3171⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3491,Z7364,(R Z165 u20 20)⟩,⟨Z980,(R (R Z4775 u15 15) u79 79),Z980,Z980⟩,⟨(R u98 Z1755 98),Z5449,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6514,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z3680,(R Z7665 u88 88),(R (R Z350 u79 79) u103 103)⟩,⟨Z1167,(R Z4945 u20 20),Z1167,Z1167⟩,⟨(R u39 Z1998 39),Z5801,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R Z2760 u56 56),Z6714,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z501,Z3876,Z501,Z501⟩,⟨Z1380,(R Z5152 u100 100),Z1380,Z1380⟩,⟨Z2224,Z6082,Z2224,Z2224⟩,⟨Z2991,Z6875,Z2991,Z2991⟩⟩,⟨⟨Z615,(R Z4258 u20 20),Z615,Z615⟩,⟨(R u93 Z1492 93),(R (R (R Z5268 u15 15) u79 79) u100 100),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2330 45),Z6276,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3234,(R Z7106 u128 128),Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3324,Z7156,(R u1 Z36 1)⟩,⟨(R u16 Z790 16),Z4547,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1527 93),(R (R Z5312 u15 15) u79 79),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2382,Z6408,Z2382,Z2382⟩⟩,⟨⟨(R u65 Z227 65),Z3545,Z7513,(R u65 Z227 65)⟩,⟨(R Z1038 u88 88),(R Z4828 u100 100),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1825,Z5537,Z1825,Z1825⟩,⟨(R u49 Z2577 49),Z6592,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u16 Z370 16),Z3732,Z7774,(R u16 Z370 16)⟩,⟨(R u29 Z1255 29),Z5011,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2078 u100 100) u103 103),Z5980,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u120 Z2817 120),Z6753,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z546,Z4007,Z546,Z546⟩,⟨Z1414,(R (R (R Z5207 u15 15) u20 20) u79 79),Z1414,Z1414⟩,⟨Z2255,Z6136,Z2255,Z2255⟩,⟨Z3043,Z6953,Z3043,Z3043⟩⟩⟩,⟨⟨⟨Z88,Z3375,Z7257,Z88⟩,⟨Z883,Z4703,Z883,Z883⟩,⟨(R u29 Z1566 29),(R Z5347 u20 20),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u16 Z2454 16),(R Z6451 u88 88),(R u16 Z2454 16),(R u16 Z2454 16)⟩⟩,⟨⟨Z275,Z3582,Z7543,Z275⟩,⟨Z1108,Z4903,Z1108,Z1108⟩,⟨(R (R Z1920 u97 97) u103 103),Z5661,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u113 Z2615 113),Z6624,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3793,Z7803,(R u1 Z408 1)⟩,⟨Z1326,(R (R Z5062 u15 15) u79 79),Z1326,Z1326⟩,⟨(R Z2162 u34 34),Z6014,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),Z6804,(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u16 Z571 16),Z4095,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u124 Z1449 124),(R (R Z5226 u15 15) u79 79),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R Z2290 u100 100),(R Z6186 u88 88),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R u124 Z3102 124),Z7003,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3452,Z7309,(R u65 Z126 65)⟩,⟨(R Z957 u20 20),(R Z4758 u100 100),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u16 Z1625 16),(R Z5398 u20 20),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 Z2497 49),(R Z6486 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z296,Z3642,Z7618,Z296⟩,⟨(R Z1145 u88 88),(R (R (R Z4927 u15 15) u79 79) u100 100),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u98 Z1963 98),Z5737,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u49 Z2682 49),Z6674,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z482,Z3850,(R Z7848 u128 128),Z482⟩,⟨Z1355,(R Z5092 u100 100),Z1355,Z1355⟩,⟨Z2197,Z6052,Z2197,Z2197⟩,⟨(R u124 Z2975 124),Z6856,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z594,(R (R Z4210 u15 15) u79 79),Z594,Z594⟩,⟨(R u29 Z1477 29),(R (R Z5249 u15 15) u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2317 109),Z6244,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3182,Z7082,Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z173,Z3500,Z7372,Z173⟩,⟨Z984,(R (R Z4782 u15 15) u79 79),Z984,Z984⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u100 100),Z5462,(R (R u98 (R Z1761 u97 97) 98) u100 100),(R (R u98 (R Z1761 u97 97) 98) u100 100)⟩,⟨(R u49 Z2526 49),Z6528,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z354,Z3688,(R Z7676 u88 88),Z354⟩,⟨Z1192,(R Z4956 u100 100),Z1192,Z1192⟩,⟨Z2030,Z5846,Z2030,Z2030⟩,⟨Z2769,(R Z6719 u88 88),Z2769,Z2769⟩⟩,⟨⟨Z506,Z3880,Z506,Z506⟩,⟨Z1388,Z5181,Z1388,Z1388⟩,⟨Z2233,Z6090,Z2233,Z2233⟩,⟨Z3018,Z6888,Z3018,Z3018⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4315,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1496 93),(R (R (R Z5275 u15 15) u79 79) u100 100),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2334 45),Z6288,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3259 u128 128),(R Z7111 u88 88),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37016 ok37016)
