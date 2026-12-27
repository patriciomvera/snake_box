import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s30355 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375413) (lf 882806686598234160) (lf 57349)) (node (lf 7046897703) (lf 954875276826345539) (lf 7046897703) (lf 7046897703)) (node (lf 57729259986953) (lf 1130493675953225742) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925283) (lf 8707610875103090622472) (lf 1925283) (lf 1925283))) (node (node (lf 9740205138888510980100) (lf 3318163) (lf 7969930297422576746566) (lf 9740205138888510980100)) (node (lf 35737416622125) (lf 98966515908636) (lf 35737416622125) (lf 35737416622125)) (node (lf 8707800064226900869260) (lf 747687708499165220) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726093) (lf 828739301008605196) (lf 15906726093) (lf 15906726093))) (node (node (lf 26939175854093) (lf 878307490117713936) (lf 26939175854093) (lf 26939175854093)) (node (lf 9076653869361651826838) (lf 139651667968076) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510599237781) (lf 1130517868027969592) (lf 121510599237781) (lf 121510599237781)) (node (lf 69826975031351) (lf 81372450783252) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 963870385950048390) (lf 1008913529384468508) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953575599) (lf 698136016694919176) (lf 12953575599) (lf 12953575599)) (node (lf 1826971) (lf 1130534363923857512) (lf 1826971) (lf 1826971)) (node (lf 1148555360443547838) (lf 1107975676205858852) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1597575) (lf 3375425) (lf 108860241657904) (lf 1597575)) (node (lf 11611234443) (lf 1135024762163740739) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035271) (lf 1062934733740933134) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443613413) (lf 828737106817253384) (lf 16443613413) (lf 16443613413))) (node (node (lf 7453250302387237781643) (lf 3244397) (lf 8707836094666878156880) (lf 7453250302387237781643)) (node (lf 8929043885775664726162) (lf 116559775957036) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436448785) (lf 137999849750566) (lf 5436448785) (lf 5436448785)) (node (lf 8523735143) (lf 891789700623810572) (lf 8523735143) (lf 8523735143))) (node (node (lf 44533509398537) (lf 11544059948) (lf 44533509398537) (lf 44533509398537)) (node (lf 417835) (lf 7527082324569524437036) (lf 417835) (lf 417835)) (node (lf 65426915254295) (lf 972885282054144068) (lf 65426915254295) (lf 65426915254295)) (node (lf 140204310192311) (lf 9076536757075279380502) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 157234323701774) (lf 1144021519279570988) (lf 157234323701774) (lf 157234323701774)) (node (lf 12953567420) (lf 1130512367248523272) (lf 12953567420) (lf 12953567420)) (node (lf 8389369885) (lf 630578717843881992) (lf 8389369885) (lf 8389369885)) (node (lf 3318163) (lf 8707755005684329529380) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630814725) (lf 3391821) (lf 7674737348549831868472) (lf 4630814725)) (node (lf 90673421238059478307602444) (lf 98965710602256) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8560226109437932765320) (lf 1130517865612050452) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 6912794663) (lf 9076689871766028861448) (lf 6912794663) (lf 6912794663))) (node (node (lf 95117487743109) (lf 3449251) (lf 95117487743109) (lf 95117487743109)) (node (lf 103916265447573) (lf 105565196386356) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101206673) (lf 1130534359494672422) (lf 15101206673) (lf 15101206673)) (node (lf 130857723298000) (lf 7231862345302922264590) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 14161191059) (lf 13691805772) (lf 14161191059) (lf 14161191059)) (node (lf 2056347) (lf 8265006131814288850990) (lf 2056347) (lf 2056347)) (node (lf 9076798002144061571222) (lf 1130522267014070342) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 135255501242552) (lf 7969876227838769135638) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 1368227) (lf 1008905283517022260) (lf 1368227) (lf 1368227)) (node (lf 97926090784102505085681668) (lf 137997837139976) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1843297) (lf 7969633025762309292040) (lf 1843297) (lf 1843297)) (node (lf 3162391) (lf 8781695104366632828964) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1543626759) (lf 3424599) (lf 891820486949388356) (lf 1543626759)) (node (lf 61026049777679) (lf 7527046280379342618640) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947140) (lf 882790749182656534) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1908965) (lf 1044909888931430408) (lf 1908965) (lf 1908965))) (node (node (lf 3154255887) (lf 3539327) (lf 3154255887) (lf 3154255887)) (node (lf 65424767508503) (lf 112163071557696) (lf 65424767508503) (lf 65424767508503)) (node (lf 46734814781461) (lf 127553751547952) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443662549) (lf 7305739393590442262542) (lf 16443662549) (lf 16443662549))) (node (node (lf 954848892909928580) (lf 17047249022) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16980091061) (lf 8265105220901695832128) (lf 16980091061) (lf 16980091061)) (node (lf 15101272279) (lf 1071971070926241872) (lf 15101272279) (lf 15101272279)) (node (lf 114852565098911132447113276) (lf 7674593222366639472676) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88859811120685952352403462) (lf 1008911880586788928) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127008023044231) (lf 1130517865075179532) (lf 127008023044231) (lf 127008023044231)) (node (lf 876647) (lf 6789140484234552836104) (lf 876647) (lf 876647)) (node (lf 3260711) (lf 7969876236634862157862) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 90119) (lf 3506485) (lf 1098979471933243440) (lf 90119)) (node (lf 7046832165) (lf 1135019264605519939) (lf 7046832165) (lf 7046832165)) (node (lf 57730333745221) (lf 137998239137806) (lf 57730333745221) (lf 57730333745221)) (node (lf 1876069) (lf 882780298319101960) (lf 1876069) (lf 1876069))) (node (node (lf 900799099506311300) (lf 3514795) (lf 9002947965552190685254) (lf 900799099506311300)) (node (lf 4362477613) (lf 112160655638556) (lf 4362477613) (lf 4362477613)) (node (lf 7449747527) (lf 828752501791981604) (lf 7449747527) (lf 7449747527)) (node (lf 16980484325) (lf 972854491231944716) (lf 16980484325) (lf 16980484325))) (node (node (lf 44531361898505) (lf 954842291477438480) (lf 44531361898505) (lf 44531361898505)) (node (lf 3825655861) (lf 139652204838996) (lf 3825655861) (lf 3825655861)) (node (lf 134705007206597) (lf 1062950677531951160) (lf 134705007206597) (lf 134705007206597)) (node (lf 17114783987) (lf 7969876226739257507860) (lf 17114783987) (lf 17114783987))) (node (node (lf 1286173) (lf 878297596391964716) (lf 1286173) (lf 1286173)) (node (lf 17114325167) (lf 698140414741495816) (lf 17114325167) (lf 17114325167)) (node (lf 2056395) (lf 138004279591016) (lf 2056395) (lf 2056395)) (node (lf 70927023841345) (lf 7969822192339821985828) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1335443) (lf 3178821) (lf 1071975465952673840) (lf 1335443)) (node (lf 8633859947400709554314) (lf 1135030259721961539) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595147913) (lf 1130538755930636302) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443547813) (lf 8560172030501967134728) (lf 16443547813) (lf 16443547813))) (node (node (lf 42333143965709) (lf 3482023) (lf 9076861048134287851600) (lf 42333143965709)) (node (lf 64324987412501) (lf 139649520484396) (lf 64324987412501) (lf 64324987412501)) (node (lf 44535388905489) (lf 1130511269750145062) (lf 44535388905489) (lf 44535388905489)) (node (lf 17114718439) (lf 8560262104693537964044) (lf 17114718439) (lf 17114718439))) (node (node (lf 114908697059465) (lf 12080930868) (lf 114908697059465) (lf 114908697059465)) (node (lf 1548459) (lf 7527172396562072010796) (lf 1548459) (lf 1548459)) (node (lf 12617969311018801217558) (lf 1130531062973005892) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 16577896633) (lf 7969741119849947774998) (lf 16577896633) (lf 16577896633))) (node (node (lf 532497) (lf 900827139535339566) (lf 532497) (lf 532497)) (node (lf 581699) (lf 1130522262853320712) (lf 581699) (lf 581699)) (node (lf 15101304989) (lf 7969624018563054534664) (lf 15101304989) (lf 15101304989)) (node (lf 3547567) (lf 8560226089090658467876) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221568645) (lf 3359055) (lf 936849886153408568) (lf 13221568645)) (node (lf 1062952877763674276) (lf 112159850332176) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1663051) (lf 1130531059751780372) (lf 1663051) (lf 1663051)) (node (lf 15638257831) (lf 8707800026287440527368) (lf 15638257831) (lf 15638257831))) (node (node (lf 112711552868493) (lf 3391869) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915996881045) (lf 123157382692916) (lf 103915996881045) (lf 103915996881045)) (node (lf 7718232147) (lf 1130538757541249062) (lf 7718232147) (lf 7718232147)) (node (lf 1990771) (lf 8560027918612425900046) (lf 1990771) (lf 1990771))) (node (node (lf 46731190509587) (lf 14362632278) (lf 46731190509587) (lf 46731190509587)) (node (lf 8389140541) (lf 7527091336166825705524) (lf 8389140541) (lf 8389140541)) (node (lf 1777753) (lf 1130533262130511942) (lf 1777753) (lf 1777753)) (node (lf 2072827) (lf 7969885235038023893014) (lf 2072827) (lf 2072827))) (node (node (lf 3557138469) (lf 1008906383028650038) (lf 3557138469) (lf 3557138469)) (node (lf 112713432342661) (lf 1130484879725854732) (lf 112713432342661) (lf 112713432342661)) (node (lf 8657838161) (lf 6124985639985762959368) (lf 8657838161) (lf 8657838161)) (node (lf 3440925) (lf 1098968477622763556) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9597689991) (lf 3178841) (lf 9002947964452679057476) (lf 9597689991)) (node (lf 91277957943850287122169870) (lf 7822230214356251344912) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912724082885) (lf 936833944711200790) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449976939) (lf 8559928838321111941132) (lf 7449976939) (lf 7449976939))) (node (node (lf 122887) (lf 10939924496) (lf 122887) (lf 122887)) (node (lf 93696104730989123407855654) (lf 138551351017536) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51132995510293) (lf 130852286480432) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980549861) (lf 7969876223440722624526) (lf 16980549861) (lf 16980549861))) (node (node (lf 954862087519248516) (lf 783715955829489692) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1564735) (lf 7896161336625625464904) (lf 1564735) (lf 1564735)) (node (lf 15101272265) (lf 1107999867945271376) (lf 15101272265) (lf 15101272265)) (node (lf 1139548161054572732) (lf 8781397866791225835556) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1035927981531652258) (lf 1135012667535679552) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8486466154191170060422) (lf 1130531059214909452) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 106994141370981130044981282) (lf 7969732104954111623176) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440941) (lf 7969885243834116915238) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1106053) (lf 3277113) (lf 936856480001851440) (lf 1106053)) (node (lf 3825606665) (lf 963886881576763476) (lf 3825606665) (lf 3825606665)) (node (lf 48933703852041) (lf 1130511268139532302) (lf 48933703852041) (lf 48933703852041)) (node (lf 7852630117) (lf 1044909887320358920) (lf 7852630117) (lf 7852630117))) (node (node (lf 109960827576452) (lf 3342691) (lf 8707836089169320017990) (lf 109960827576452)) (node (lf 3691421747) (lf 138548935098396) (lf 3691421747) (lf 3691421747)) (node (lf 1504262754050588742) (lf 972867689868099620) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 16980484269) (lf 828739305840508940) (lf 16980484269) (lf 16980484269))) (node (node (lf 1140957193) (lf 1008885487811190800) (lf 1140957193) (lf 1140957193)) (node (lf 106115288719541) (lf 138553498501216) (lf 106115288719541) (lf 106115288719541)) (node (lf 8117540287063797563540) (lf 1130537659237564472) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17114783959) (lf 9002902902068126203924) (lf 17114783959) (lf 17114783959))) (node (node (lf 103914386137229) (lf 918828887084204067) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362543153) (lf 1130494775062216712) (lf 4362543153) (lf 4362543153)) (node (lf 6510321749) (lf 1130537662727225452) (lf 6510321749) (lf 6510321749)) (node (lf 1729453183732547648) (lf 7305793448880598712356) (lf 1729453183732547648) (lf 1729453183732547648)))) (node (node (node (lf 872488965) (lf 3293509) (lf 1108015258624950320) (lf 872488965)) (node (lf 24741897609229) (lf 1144037463741677664) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107668906181) (lf 85222083657748) (lf 128107668906181) (lf 128107668906181)) (node (lf 7986815079) (lf 9076680864566774104072) (lf 7986815079) (lf 7986815079))) (node (node (lf 81000833945388945089052676) (lf 3309941) (lf 9076870070726705397868) (lf 81000833945388945089052676)) (node (lf 93091568025198314593337380) (lf 109962840309806) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14027432137) (lf 1130517866820010022) (lf 14027432137) (lf 14027432137)) (node (lf 140203773452463) (lf 9076861010750892507148) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 936828446616682632) (lf 12214362166) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1564843) (lf 8265060173910305767468) (lf 1564843) (lf 1564843)) (node (lf 119311441748119) (lf 1130534361507938372) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443580633) (lf 972859988790083606) (lf 16443580633) (lf 16443580633))) (node (node (lf 6509797393) (lf 954870335063883822) (lf 6509797393) (lf 6509797393)) (node (lf 1630403) (lf 1130533257969762312) (lf 1630403) (lf 1630403)) (node (lf 16980353229) (lf 630578723212591112) (lf 16980353229) (lf 16980353229)) (node (lf 3260681) (lf 9076734923155465437220) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11074183301) (lf 3539279) (lf 1071957874974769208) (lf 11074183301)) (node (lf 1433647) (lf 138548129792016) (lf 1433647) (lf 1433647)) (node (lf 1053954476615417994) (lf 1130537656821645332) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16577781959) (lf 8560262102494514708488) (lf 16577781959) (lf 16577781959))) (node (node (lf 112711552966797) (lf 3506557) (lf 112711552966797) (lf 112711552966797)) (node (lf 9002857885867424759956) (lf 109963377180726) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309215443) (lf 107762541953072) (lf 16309215443) (lf 16309215443)) (node (lf 16577880275) (lf 747675606690611214) (lf 16577880275) (lf 16577880275))) (node (node (lf 10182981059645083369476) (lf 15033720928) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8389107757) (lf 9371954894725486215220) (lf 8389107757) (lf 8389107757)) (node (lf 53332287332425) (lf 1130537660177088582) (lf 53332287332425) (lf 53332287332425)) (node (lf 2072701) (lf 8560226081394077073430) (lf 2072701) (lf 2072701))) (node (node (lf 125906229436549) (lf 900825483422752832) (lf 125906229436549) (lf 125906229436549)) (node (lf 7822338331541218279556) (lf 85221546786828) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1013431976714764496) (lf 7674512142180183867400) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3408159) (lf 972868784883105830) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10134610055) (lf 3293529) (lf 8707836088069808390212) (lf 10134610055)) (node (lf 131403384938639) (lf 7527172381168909221904) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886871693) (lf 1044920335768289302) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943787) (lf 738667307924226060) (lf 16040943787) (lf 16040943787))) (node (node (lf 783705509597364358) (lf 878287698908119056) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 101717107859607) (lf 117661166649416) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726248130400632852) (lf 135250333057072) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443547829) (lf 9002686729286012026900) (lf 16443547829) (lf 16443547829))) (node (node (lf 10256777044238822162438) (lf 878307490923020316) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8523358271) (lf 9298113888429124780108) (lf 8523358271) (lf 8523358271)) (node (lf 1827037) (lf 1130531064315183192) (lf 1827037) (lf 1827037)) (node (lf 70927023792239) (lf 882795691481890852) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 3288653861) (lf 918844280247222307) (lf 3288653861) (lf 3288653861)) (node (lf 48933166964805) (lf 1130534357749841932) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876163) (lf 738665114269679624) (lf 1876163) (lf 1876163)) (node (lf 3408175) (lf 8707836071577133973542) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1597573) (lf 3473723) (lf 107760730013744) (lf 1597573)) (node (lf 1400875) (lf 1135023667417153620) (lf 1400875) (lf 1400875)) (node (lf 119310502125765) (lf 1130517865209397262) (lf 119310502125765) (lf 119310502125765)) (node (lf 7852564517) (lf 7305739390291907379208) (lf 7852564517) (lf 7852564517))) (node (node (lf 5033271307) (lf 3260777) (lf 1044943973791891526) (lf 5033271307)) (node (lf 16308936883) (lf 100067101294636) (lf 16308936883) (lf 16308936883)) (node (lf 1504262753647902734) (lf 1071946881670430756) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 139104127393965) (lf 7969885229540465754124) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5435957261) (lf 1144021517400522768) (lf 5435957261) (lf 5435957261)) (node (lf 105565532897460) (lf 7527172387765978988572) (lf 105565532897460) (lf 105565532897460)) (node (lf 9003002018649834291348) (lf 891820488761327684) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577650871) (lf 738672805482364950) (lf 16577650871) (lf 16577650871))) (node (node (lf 990895282651873428) (lf 1008900885470511148) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 96718788228421268288241712) (lf 1130504670667014152) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 8389369941) (lf 5239505895649074839560) (lf 8389369941) (lf 8389369941)) (node (lf 3219847) (lf 9002893903664964468772) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409392645) (lf 3260743) (lf 7305793459875714990136) (lf 1409392645)) (node (lf 59926403915789) (lf 1144052856904466556) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311039013001) (lf 1130511268542185492) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449927751) (lf 8560181037701221892104) (lf 7449927751) (lf 7449927751))) (node (node (lf 95117487743115) (lf 3252619) (lf 95117487743115) (lf 95117487743115)) (node (lf 101716973740197) (lf 123156980039726) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027432081) (lf 1130531060959739942) (lf 14027432081) (lf 14027432081)) (node (lf 16040927441) (lf 7674521152677973508110) (lf 16040927441) (lf 16040927441))) (node (node (lf 1204243) (lf 13423108168) (lf 1204243) (lf 1204243)) (node (lf 1466523) (lf 9298167914032467279916) (lf 1466523) (lf 1466523)) (node (lf 135804116164807) (lf 138001863671876) (lf 135804116164807) (lf 135804116164807)) (node (lf 135256306680024) (lf 7305739397988488773654) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 319523) (lf 1135002774548742190) (lf 319523) (lf 319523)) (node (lf 46734412161093) (lf 1130537656016338952) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321431) (lf 639585917098639368) (lf 15101321431) (lf 15101321431)) (node (lf 3244301) (lf 8781623046772594769956) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1105927) (lf 3424597) (lf 8560181070686570725444) (lf 1105927)) (node (lf 61026184060967) (lf 6641530507245635469328) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535388872717) (lf 85222217875478) (lf 44535388872717) (lf 44535388872717)) (node (lf 1621353597059760200) (lf 9076770936559321677832) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7527046286980976582794) (lf 3408255) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1499191) (lf 123157516910646) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 114359611818032) (lf 1744981) (lf 1744981)) (node (lf 13724936101522781798484) (lf 828740400520232974) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 99516339626117) (lf 16912449603) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953559197) (lf 9371846814931498893376) (lf 12953559197) (lf 12953559197)) (node (lf 1549291054346977352) (lf 1044949473161969744) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 114852675792889672658419804) (lf 9076897045045469675542) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1026919682161262724) (lf 954868679756505152) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1630279) (lf 1130511268005314572) (lf 1630279) (lf 1630279)) (node (lf 123709958062288) (lf 7969669054559328321544) (lf 123709958062288) (lf 123709958062288)) (node (lf 3522847) (lf 91268055433254) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355901063) (lf 3440987) (lf 9003056050843736145988) (lf 13355901063)) (node (lf 1071961176664260750) (lf 9298077826646756917264) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130306960629957) (lf 1130534358420930582) (lf 130306960629957) (lf 130306960629957)) (node (lf 68726792233005) (lf 747674507178983436) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 95667109314694) (lf 783705504496336912) (lf 95667109314694) (lf 95667109314694)) (node (lf 7010591510958326464662) (lf 116561923440716) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311307530437) (lf 1130511270958104632) (lf 119311307530437) (lf 119311307530437)) (node (lf 9298262528114529304756) (lf 7674584206371291693076) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 117657878806662) (lf 918841536836894748) (lf 117657878806662) (lf 117657878806662)) (node (lf 516143) (lf 9372081019704308629600) (lf 516143) (lf 516143)) (node (lf 1810587) (lf 1130538760896692312) (lf 1810587) (lf 1810587)) (node (lf 14093889002893577404478) (lf 1044925280483147812) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 3825606695) (lf 1135017065582231619) (lf 3825606695) (lf 3825606695)) (node (lf 57729796874311) (lf 698139315632504846) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892547) (lf 7305658325498614562824) (lf 1892547) (lf 1892547)) (node (lf 3522863) (lf 1044926381605847078) (lf 3522863) (lf 3522863)))))) (node (node (node (node (node (lf 155653) (lf 3391797) (lf 891813885987192880) (lf 155653)) (node (lf 7046750217) (lf 963882476215304259) (lf 7046750217) (lf 7046750217)) (node (lf 48933703852101) (lf 747682759824424974) (lf 48933703852101) (lf 48933703852101)) (node (lf 1990851) (lf 8781397851398063046664) (lf 1990851) (lf 1990851))) (node (node (lf 110510650499207) (lf 3375457) (lf 8560226107782356140102) (lf 110510650499207)) (node (lf 26941189365777) (lf 100066027552796) (lf 26941189365777) (lf 26941189365777)) (node (lf 8707854109071898132620) (lf 1130494776941264932) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726061) (lf 882782497342357516) (lf 15906726061) (lf 15906726061))) (node (node (lf 44531361898509) (lf 900799095143686160) (lf 44531361898509) (lf 44531361898509)) (node (lf 9076653868811560468630) (lf 117661971955796) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704738771141) (lf 1130522266074546232) (lf 134704738771141) (lf 134704738771141)) (node (lf 13798732086116386390102) (lf 828743703887020052) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1286299) (lf 1134992876326379548) (lf 1286299) (lf 1286299)) (node (lf 17114341567) (lf 1130481580922486792) (lf 17114341567) (lf 17114341567)) (node (lf 1728715) (lf 1099005862830047336) (lf 1728715) (lf 1728715)) (node (lf 1148555359906676926) (lf 90168543805476) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1204363) (lf 3408193) (lf 1044949469739221040) (lf 1204363)) (node (lf 15772000427) (lf 1144031961552699459) (lf 15772000427) (lf 15772000427)) (node (lf 114912455614601) (lf 1130533258372415502) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676933) (lf 7305793433487435923464) (lf 15906676933) (lf 15906676933))) (node (node (lf 1155085) (lf 3309933) (lf 8707908152260916215888) (lf 1155085)) (node (lf 1482805) (lf 117659287601196) (lf 1482805) (lf 1482805)) (node (lf 6510223433) (lf 828753601303609382) (lf 6510223433) (lf 6510223433)) (node (lf 8523735087) (lf 8781587004781436207116) (lf 8523735087) (lf 8523735087))) (node (node (lf 5436219409) (lf 11543273516) (lf 5436219409) (lf 5436219409)) (node (lf 11585104751533025017898) (lf 7822230229749414133804) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 65426781003799) (lf 972885279906660420) (lf 65426781003799) (lf 65426781003799)) (node (lf 9372058511608756486326) (lf 738672810851074070) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 237585) (lf 864786796906020910) (lf 237585) (lf 237585)) (node (lf 12953567416) (lf 936833943771676680) (lf 12953567416) (lf 12953567416)) (node (lf 15101305045) (lf 7231754255613330292744) (lf 15101305045) (lf 15101305045)) (node (lf 3350935) (lf 8781541981979301953572) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9463472261) (lf 3440973) (lf 8560181064089500958776) (lf 9463472261)) (node (lf 103915460010125) (lf 100065222246416) (lf 103915460010125) (lf 103915460010125)) (node (lf 8560262138234951729288) (lf 972862741596012564) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040927463) (lf 891787501600555016) (lf 16040927463) (lf 16040927463))) (node (node (lf 112709673787525) (lf 3187075) (lf 112709673787525) (lf 112709673787525)) (node (lf 101716973625493) (lf 109963242962996) (lf 101716973625493) (lf 101716973625493)) (node (lf 1008921229187940496) (lf 1098969578946330662) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 15973843152) (lf 7305649321597894688782) (lf 15973843152) (lf 15973843152))) (node (node (lf 14161207443) (lf 14228414548) (lf 14161207443) (lf 14161207443)) (node (lf 9224227824150015983770) (lf 7822320302841473335342) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 9076770979996205891734) (lf 1044943975603830854) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056315) (lf 8560172038198548529174) (lf 2056315) (lf 2056315))) (node (node (lf 1400995) (lf 1135006073083625524) (lf 1400995) (lf 1400995)) (node (lf 97926681079912863791333380) (lf 698136016963354636) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 70925010280529) (lf 8559928836122088685576) (lf 70925010280529) (lf 70925010280529)) (node (lf 3277079) (lf 9003056033251550101540) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2617434119) (lf 3473751) (lf 7969930296323065118788) (lf 2617434119)) (node (lf 91276186993368266130636814) (lf 9297933711458680799248) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100344237589254090412032012) (lf 1130511268676403222) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638241481) (lf 9076861008551869251592) (lf 15638241481) (lf 15638241481))) (node (node (lf 139279) (lf 3244417) (lf 139279) (lf 139279)) (node (lf 65424633258007) (lf 116561118134336) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327403610181) (lf 138004279394352) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443662517) (lf 828740405352136718) (lf 16443662517) (lf 16443662517))) (node (node (lf 954862087519248530) (lf 774708756574732316) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12684992669) (lf 7822338331533634011208) (lf 12684992669) (lf 12684992669)) (node (lf 14564384969) (lf 1130534362313244752) (lf 14564384969) (lf 14564384969)) (node (lf 139104664527037) (lf 7969741127546529169444) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 100617059360903) (lf 1008911876090257472) (lf 100617059360903) (lf 100617059360903)) (node (lf 1035945575462789314) (lf 972862741059141644) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 942183) (lf 7231862342004387381256) (lf 942183) (lf 942183)) (node (lf 3326247) (lf 8560172046994641551398) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 155655) (lf 3359031) (lf 1107986671322202160) (lf 155655)) (node (lf 3825508361) (lf 1144026466477916236) (lf 3825508361) (lf 3825508361)) (node (lf 48933166948361) (lf 828747553117241358) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315726437) (lf 891787497708060680) (lf 7315726437) (lf 7315726437))) (node (node (lf 900799099506311300) (lf 3162467) (lf 9076734941847163109446) (lf 900799099506311300)) (node (lf 3288702993) (lf 116558702215196) (lf 3288702993) (lf 3288702993)) (node (lf 5436399631) (lf 882795697320525860) (lf 5436399631) (lf 5436399631)) (node (lf 15906676941) (lf 1044912086343614476) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288473615) (lf 954870333050617872) (lf 3288473615) (lf 3288473615)) (node (lf 4362543159) (lf 123159664394326) (lf 4362543159) (lf 4362543159)) (node (lf 121510330671253) (lf 1130533261190987832) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880279) (lf 8560172037099036901396) (lf 16577880279) (lf 16577880279))) (node (node (lf 1946329101) (lf 810742501865848876) (lf 1946329101) (lf 1946329101)) (node (lf 1144019871287656622) (lf 1130485978969063432) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1663131) (lf 1071986464089030764) (lf 1663131) (lf 1663131)) (node (lf 70927023611969) (lf 8560118002699601379364) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1597587) (lf 3195205) (lf 118755846455344) (lf 1597587)) (node (lf 1417261) (lf 1135030264486920288) (lf 1417261) (lf 1417261)) (node (lf 119311039013061) (lf 698140415546802196) (lf 119311039013061) (lf 119311039013061)) (node (lf 15369543845) (lf 8707745983091911983112) (lf 15369543845) (lf 15369543845))) (node (node (lf 42334217707533) (lf 3178869) (lf 8707908156658962727000) (lf 42334217707533)) (node (lf 64325255864341) (lf 98967723868206) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750363153) (lf 891803996086911014) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040911023) (lf 8707908114877520871436) (lf 16040911023) (lf 16040911023))) (node (node (lf 114908697043081) (lf 12080144436) (lf 114908697043081) (lf 114908697043081)) (node (lf 1548443) (lf 7896107278036934131756) (lf 1548443) (lf 1548443)) (node (lf 12618104419557713788950) (lf 1062957274601717828) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16577798361) (lf 8707610882799672016918) (lf 16577798361) (lf 16577798361))) (node (node (lf 794641) (lf 918829992434565166) (lf 794641) (lf 794641)) (node (lf 614467) (lf 1044920334828765192) (lf 614467) (lf 614467)) (node (lf 14832804045) (lf 8559919828922833928200) (lf 14832804045) (lf 14832804045)) (node (lf 3178761) (lf 8707800041680603316260) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000375941) (lf 3408207) (lf 972878683172438072) (lf 10000375941)) (node (lf 1062944631225090188) (lf 116557896908816) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 630859) (lf 1062934734143586324) (lf 630859) (lf 630859)) (node (lf 16577847527) (lf 9002947931467330224136) (lf 16577847527) (lf 16577847527))) (node (node (lf 95118293049477) (lf 3416479) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702322458773) (lf 138550545711156) (lf 134702322458773) (lf 134702322458773)) (node (lf 5839151123) (lf 91269868027942) (lf 5839151123) (lf 5839151123)) (node (lf 7986913395) (lf 8781388847497343172622) (lf 7986913395) (lf 7986913395))) (node (node (lf 46732801187861) (lf 14362001475) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094074925) (lf 8265006135112823734324) (lf 4094074925) (lf 4094074925)) (node (lf 53332287348821) (lf 1071965573368102982) (lf 53332287348821) (lf 53332287348821)) (node (lf 2089211) (lf 8560181045397803286550) (lf 2089211) (lf 2089211))) (node (node (lf 88255274414894044026257412) (lf 1008913531129298998) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125908377247941) (lf 738675560435449868) (lf 125908377247941) (lf 125908377247941)) (node (lf 12987084341976316444752) (lf 666607514862911496) (lf 12987084341976316444752) (lf 12987084341976316444752)) (node (lf 3490077) (lf 828753594659766310) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10134560903) (lf 3211609) (lf 9076734940747651481668) (lf 10134560903)) (node (lf 91277957943850287122137102) (lf 7379562399781945344016) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912724082829) (lf 1130517865746268182) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040960235) (lf 8781289767206029213708) (lf 16040960235) (lf 16040960235))) (node (node (lf 385039) (lf 9664225296) (lf 385039) (lf 385039)) (node (lf 93696104730989123407855638) (lf 139650862661696) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327135043605) (lf 138004682096688) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549845) (lf 8781623034677966864398) (lf 16980549845) (lf 16980549845))) (node (node (lf 1237015) (lf 810737553593761820) (lf 1237015) (lf 1237015)) (node (lf 4362592311) (lf 9298113886230101524552) (lf 4362592311) (lf 4362592311)) (node (lf 1008925627905638600) (lf 1130538760359821392) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1139548160517701820) (lf 9002758795676143108132) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1035923583015338118) (lf 1135014321366990912) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1035945575395639430) (lf 1062934733606715404) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892581) (lf 8560027915313891016712) (lf 1892581) (lf 1892581)) (node (lf 3457325) (lf 8560181054193896308774) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 972885277557686320) (lf 1138821)) (node (lf 7046897713) (lf 1008922871206674499) (lf 7046897713) (lf 7046897713)) (node (lf 57729796874249) (lf 891797947900542990) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693637) (lf 1098953083654111240) (lf 7315693637) (lf 7315693637))) (node (node (lf 1138699) (lf 3178857) (lf 972886379753832518) (lf 1138699)) (node (lf 92487031301390908245950482) (lf 139648446742556) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1504246260973486094) (lf 1044925283906158628) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 15906480301) (lf 7305793435686459179020) (lf 15906480301) (lf 15906480301))) (node (node (lf 26939175837705) (lf 1134986279256612880) (lf 26939175837705) (lf 26939175837705)) (node (lf 12416639157) (lf 139653010145376) (lf 12416639157) (lf 12416639157)) (node (lf 9003002018649834406036) (lf 1107986673805738040) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114783927) (lf 8560226080294565445652) (lf 17114783927) (lf 17114783927))) (node (node (lf 121506572181645) (lf 918828892922937388) (lf 121506572181645) (lf 121506572181645)) (node (lf 70922862534705) (lf 85221278351368) (lf 70922862534705) (lf 70922862534705)) (node (lf 6510321741) (lf 1108015261108060268) (lf 6510321741) (lf 6510321741)) (node (lf 3162371) (lf 7674728330355460833316) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409359877) (lf 3342661) (lf 130850474541104) (lf 1409359877)) (node (lf 26941055082509) (lf 1144052852273938467) (lf 26941055082509) (lf 26941055082509)) (node (lf 119310502109321) (lf 137998641790996) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047274567) (lf 882780302345797640) (lf 7047274567) (lf 7047274567))) (node (node (lf 81000834017446539126980612) (lf 3162487) (lf 9076897092324469669996) (lf 81000834017446539126980612)) (node (lf 93091568025198314593337364) (lf 112161863598126) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 114912724066449) (lf 972868789379727398) (lf 114912724066449) (lf 114912724066449)) (node (lf 1144045712696983726) (lf 6051198666989325418510) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 114358941237388) (lf 12886237248) (lf 114358941237388) (lf 114358941237388)) (node (lf 1564827) (lf 9298077842039919706156) (lf 1564827) (lf 1564827)) (node (lf 122610110881991) (lf 1098986071620747332) (lf 122610110881991) (lf 122610110881991)) (node (lf 16443580601) (lf 1044917583901753366) (lf 16443580601) (lf 16443580601))) (node (node (lf 6510092305) (lf 963865983540813870) (lf 6510092305) (lf 6510092305)) (node (lf 1663171) (lf 1071941932593037320) (lf 1663171) (lf 1663171)) (node (lf 14832738461) (lf 5534662808028219293704) (lf 14832738461) (lf 14832738461)) (node (lf 3326217) (lf 936838891037130788) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221666949) (lf 3244369) (lf 1098979472739041336) (lf 13221666949)) (node (lf 26941189349415) (lf 139647641436176) (lf 26941189349415) (lf 26941189349415)) (node (lf 1679437) (lf 738675561106538518) (lf 1679437) (lf 1679437)) (node (lf 16577781927) (lf 8707836055084459556872) (lf 16577781927) (lf 16577781927))) (node (node (lf 6346382602072256233604) (lf 3539325) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 9002839869819446395028) (lf 112162400469046) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430134419) (lf 138001863180336) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056519836713138) (lf 7969741115451901263886) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10182981059645553156100) (lf 15033172035) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 8389107741) (lf 9371846809433940754486) (lf 8389107741) (lf 8389107741)) (node (lf 12691792317210438565960) (lf 1130538759688732742) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 70926889558125) (lf 9002947939163911618582) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 810742502000967812) (lf 900827140743299136) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8412634141899923931268) (lf 137998104920076) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1013431976714764496) (lf 7969660047360073564168) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3440927) (lf 1044926379994775590) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208351879) (lf 3342681) (lf 9002983993249698086980) (lf 11208351879)) (node (lf 855780147877691534) (lf 9298059812248247402512) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130306155323589) (lf 1130531059885998102) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224444023324234301610) (lf 7231862344203410636812) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 79174434898054) (lf 774698305241579536) (lf 79174434898054) (lf 79174434898054)) (node (lf 135802102669479) (lf 123158724870216) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974708232082422267924) (lf 138005219033136) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16443416757) (lf 6125057704176870785044) (lf 16443416757) (lf 16443416757))) (node (node (lf 118209782145171) (lf 900805692213452828) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228309039) (lf 9371900864724097204300) (lf 4228309039) (lf 4228309039)) (node (lf 1810643) (lf 1062968269717995608) (lf 1810643) (lf 1810643)) (node (lf 69826975227967) (lf 891802890870849572) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 3825524773) (lf 918844280247222339) (lf 3825524773) (lf 3825524773)) (node (lf 57729259987013) (lf 1098963530625744908) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876131) (lf 747672308155727880) (lf 1876131) (lf 1876131)) (node (lf 3440943) (lf 8781623047872106397734) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1138823) (lf 3506491) (lf 936857579513495600) (lf 1138823)) (node (lf 3154485291) (lf 1144030862041055299) (lf 3154485291) (lf 3154485291)) (node (lf 128106595147973) (lf 972862741193359374) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906709733) (lf 7674674271766769500168) (lf 15906709733) (lf 15906709733))) (node (node (lf 9597722763) (lf 3309929) (lf 9076861042636729712710) (lf 9597722763)) (node (lf 12282388627) (lf 105564659515436) (lf 12282388627) (lf 12282388627)) (node (lf 1712209) (lf 1107975678689460260) (lf 1712209) (lf 1712209)) (node (lf 9298226494919463764140) (lf 8560181039900245147660) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 44533509398541) (lf 10940022812) (lf 44533509398541) (lf 44533509398541)) (node (lf 499755) (lf 7822338307344378200092) (lf 499755) (lf 499755)) (node (lf 1761367) (lf 1130512371275055172) (lf 1761367) (lf 1761367)) (node (lf 140204310421687) (lf 7305649325995941199894) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 990895282651873420) (lf 1008913530458210348) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115624304824) (lf 882790748243132424) (lf 106115624304824) (lf 106115624304824)) (node (lf 6241820701) (lf 5460866824533992112136) (lf 6241820701) (lf 6241820701)) (node (lf 3260675) (lf 7674737337554715590692) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630618117) (lf 3293511) (lf 7674728341350577111096) (lf 4630618117)) (node (lf 90673421238059478307651620) (lf 85771570872336) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128107132035209) (lf 891797948303196180) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449927719) (lf 8707754990291166740488) (lf 7449927719) (lf 7449927719))) (node (node (lf 112709673787531) (lf 3277175) (lf 112709673787531) (lf 112709673787531)) (node (lf 99517816152213) (lf 138550143057966) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101206729) (lf 1062940781927301158) (lf 15101206729) (lf 15101206729)) (node (lf 15906709713) (lf 6125057700878335901710) (lf 15906709713) (lf 15906709713))) (node (node (lf 1543675923) (lf 13422362691) (lf 1543675923) (lf 1543675923)) (node (lf 2056371) (lf 9371954890327439704108) (lf 2056371) (lf 2056371)) (node (lf 135804653068487) (lf 936857584546742342) (lf 135804653068487) (lf 135804653068487)) (node (lf 135256306679992) (lf 828744803398647830) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 352291) (lf 1135002771931029550) (lf 352291) (lf 352291)) (node (lf 55530505183301) (lf 1107970729612066824) (lf 55530505183301) (lf 55530505183301)) (node (lf 17114603743) (lf 7231763262812585050120) (lf 17114603743) (lf 17114603743)) (node (lf 3260685) (lf 9076770951952484466724) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1543577607) (lf 3473749) (lf 8707755023276515573828) (lf 1543577607)) (node (lf 61026184060943) (lf 7084252365015470014480) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928820162573) (lf 137998776008726) (lf 59928820162573) (lf 59928820162573)) (node (lf 1908967) (lf 972852294893371400) (lf 1908967) (lf 1908967))) (node (node (lf 7527046286980775231620) (lf 3441023) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 31339772796967) (lf 138550679928886) (lf 31339772796967) (lf 31339772796967)) (node (lf 48933972369477) (lf 138002668585008) (lf 48933972369477) (lf 48933972369477)) (node (lf 13724936101522781798452) (lf 936826793187737614) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 117108525670533) (lf 16913031292) (lf 117108525670533) (lf 117108525670533)) (node (lf 16980123837) (lf 9298077853035035983936) (lf 16980123837) (lf 16980123837)) (node (lf 1549291054346960968) (lf 1130531063778312272) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 114852675792889672658419772) (lf 747687701318516772) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8412526040113556504708) (lf 963875884313002048) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5839069255) (lf 891797947766325260) (lf 5839069255) (lf 5839069255)) (node (lf 123709823844560) (lf 8707538817509052563464) (lf 123709823844560) (lf 123709823844560)) (node (lf 3326241) (lf 8560118003799113007142) (lf 3326241) (lf 3326241)))) (node (node (node (lf 13356032135) (lf 3473755) (lf 1044942874280263748) (lf 13356032135)) (node (lf 1071961176664227982) (lf 9371864802941729341456) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130305886822541) (lf 1130537656955863062) (lf 130305886822541) (lf 130305886822541)) (node (lf 13429788191944845590572) (lf 7231871351402665394188) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1187857) (lf 810727102260609040) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925158) (lf 117661435084876) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311307530389) (lf 891813891691561016) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023543) (lf 9002749779680795328532) (lf 2023543) (lf 2023543))) (node (node (lf 117659959222418) (lf 954870333855924252) (lf 117659959222418) (lf 117659959222418)) (node (lf 8523341871) (lf 108862054031430) (lf 8523341871) (lf 8523341871)) (node (lf 1827027) (lf 1062977065811017832) (lf 1827027) (lf 1827027)) (node (lf 14093884496544902529086) (lf 1062939679261065252) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3288653833) (lf 1135017070347386952) (lf 3288653833) (lf 3288653833)) (node (lf 44535120453641) (lf 698140415144149006) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892515) (lf 7674593206973476683784) (lf 1892515) (lf 1892515)) (node (lf 3244337) (lf 9076861025044543668262) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 286725) (lf 3424565) (lf 936849882931986480) (lf 286725)) (node (lf 3825606693) (lf 1008918473160097859) (lf 3825606693) (lf 3825606693)) (node (lf 57729796874309) (lf 1130494775464869902) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990819) (lf 9002758780282980319240) (lf 1990819) (lf 1990819))) (node (node (lf 110510650499205) (lf 3408225) (lf 8707800060372300988486) (lf 110510650499205)) (node (lf 4362477615) (lf 105563585773596) (lf 4362477615) (lf 4362477615)) (node (lf 8707854107422429315212) (lf 90170355744804) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127639757) (lf 891789696731316236) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1140973577) (lf 918813493921603600) (lf 1140973577) (lf 1140973577)) (node (lf 1515577) (lf 123159530176596) (lf 1515577) (lf 1515577)) (node (lf 119311307415701) (lf 1044936279022436408) (lf 119311307415701) (lf 119311307415701)) (node (lf 13798732086116386390070) (lf 7305793440084505690132) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1269907) (lf 1135014318951071772) (lf 1269907) (lf 1269907)) (node (lf 12819292335) (lf 698139315229851656) (lf 12819292335) (lf 12819292335)) (node (lf 2056403) (lf 1130537662458789992) (lf 2056403) (lf 2056403)) (node (lf 9408965512754617893054) (lf 7305739405685070168100) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1335435) (lf 3522881) (lf 114357799878704) (lf 1335435)) (node (lf 11745452171) (lf 1144031966183538774) (lf 11745452171) (lf 11745452171)) (node (lf 128107668906183) (lf 1071941932995690510) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906676901) (lf 7674728314962298044424) (lf 15906676901) (lf 15906676901))) (node (node (lf 24740957888523) (lf 3342701) (lf 9003056057440805912656) (lf 24740957888523)) (node (lf 64325255864371) (lf 123156845821996) (lf 64325255864371) (lf 64325255864371)) (node (lf 5436416017) (lf 1130504672680280102) (lf 5436416017) (lf 5436416017)) (node (lf 17114718443) (lf 9076734909961325903884) (lf 17114718443) (lf 17114718443))) (node (node (lf 79724190736521) (lf 13087637548) (lf 79724190736521) (lf 79724190736521)) (node (lf 1564861) (lf 7527136367765052981292) (lf 1564861) (lf 1564861)) (node (lf 65426780905495) (lf 1130522266879852612) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577896681) (lf 747680004737122326) (lf 16577896681) (lf 16577896681))) (node (node (lf 532509) (lf 864786790463569966) (lf 532509) (lf 532509)) (node (lf 12953551032) (lf 1130517864806744072) (lf 12953551032) (lf 12953551032)) (node (lf 15101305037) (lf 7305541231908302716936) (lf 15101305037) (lf 15101305037)) (node (lf 3482023) (lf 9076689887159191650340) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000343173) (lf 3457357) (lf 891813889879621688) (lf 10000343173)) (node (lf 130303739076749) (lf 105562780467216) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560262142083443769480) (lf 1130522263658627092) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577798375) (lf 7969930263337716285448) (lf 16577798375) (lf 16577798375))) (node (node (lf 95118293082253) (lf 3219847) (lf 95118293082253) (lf 95118293082253)) (node (lf 134702591025317) (lf 112162266251316) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728595) (lf 1130537658029604902) (lf 1728595) (lf 1728595)) (node (lf 15973810384) (lf 7674584203072756809742) (lf 15973810384) (lf 15973810384))) (node (node (lf 7748434236364146507923) (lf 14227767363) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548349) (lf 9371846805035894243374) (lf 1548349) (lf 1548349)) (node (lf 9076798002144061472918) (lf 1130531063107223622) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1024123) (lf 882787998927192086) (lf 1024123) (lf 1024123))) (node (node (lf 1466531) (lf 864791194952532022) (lf 1466531) (lf 1466531)) (node (lf 97926681115941660810297348) (lf 1130481581190922252) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6510288977) (lf 9076437670186895654920) (lf 6510288977) (lf 6510288977)) (node (lf 3326231) (lf 1044925282094219300) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4764917767) (lf 3490135) (lf 8560226106682844512324) (lf 4764917767)) (node (lf 91277957943850287122169894) (lf 7379481334988652527632) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827939109294114947084) (lf 891797948437413910) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1908937) (lf 639588116121894924) (lf 1908937) (lf 1908937))) (node (node (lf 3154255887) (lf 3342721) (lf 3154255887) (lf 3154255887)) (node (lf 65424633159703) (lf 117660629778496) (lf 65424633159703) (lf 65424633159703)) (node (lf 48933972254741) (lf 129752774836272) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664576213) (lf 7305793436785970806798) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 954862087049461892) (lf 774704902311346204) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16980091053) (lf 8265060189303468556360) (lf 16980091053) (lf 16980091053)) (node (lf 15101272277) (lf 1098992668690514000) (lf 15101272277) (lf 15101272277)) (node (lf 1139548161054703836) (lf 8560036937906308562980) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 127005875364007) (lf 1008913531800387648) (lf 127005875364007) (lf 127005875364007)) (node (lf 963880284776317062) (lf 1130522263121756172) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 843843) (lf 7305649318299359805448) (lf 843843) (lf 843843)) (node (lf 3375405) (lf 8707745999584586399782) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 548875) (lf 3424567) (lf 101163660148784) (lf 548875)) (node (lf 7046897701) (lf 1144026463994478659) (lf 7046897701) (lf 7046897701)) (node (lf 57729259970569) (lf 1130504671069667342) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852597349) (lf 936823494652854280) (lf 7852597349) (lf 7852597349))) (node (node (lf 109960357789828) (lf 3195235) (lf 936857582734803014) (lf 109960357789828)) (node (lf 11215908654132681342992) (lf 117658213859356) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7449747471) (lf 891802896575283236) (lf 7449747471) (lf 7449747471)) (node (lf 15906676909) (lf 7674674273965792755724) (lf 15906676909) (lf 15906676909))) (node (node (lf 5435957263) (lf 963849490866397200) (lf 5435957263) (lf 5435957263)) (node (lf 4362543157) (lf 138552827412566) (lf 4362543157) (lf 4362543157)) (node (lf 134704470204565) (lf 1071957876786708536) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880247) (lf 7674737328758622568468) (lf 16577880247) (lf 16577880247))) (node (node (lf 33537050976269) (lf 864785697394393132) (lf 33537050976269) (lf 33537050976269)) (node (lf 1581121) (lf 738675560167014408) (lf 1581121) (lf 1581121)) (node (lf 9224371956932425629850) (lf 1130534364192292972) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 70926889394241) (lf 8707691955289546227748) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 7158066364012550996100) (lf 3227973) (lf 1062977062656868400) (lf 7158066364012550996100)) (node (lf 26941055131661) (lf 1144037461594194016) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107132035269) (lf 738675560972320788) (lf 128107132035269) (lf 128107132035269)) (node (lf 1892455) (lf 8781532959386884407304) (lf 1892455) (lf 1892455))) (node (node (lf 42334217805837) (lf 3195253) (lf 9076861052532334362712) (lf 42334217805837)) (node (lf 64324987297813) (lf 100067235512366) (lf 64324987297813) (lf 64324987297813)) (node (lf 12396644407632368042000) (lf 1130512369261789222) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 17114718383) (lf 9003056020057410568204) (lf 17114718383) (lf 17114718383))) (node (node (lf 79724123619464) (lf 13087703092) (lf 79724123619464) (lf 79724123619464)) (node (lf 2056381) (lf 7822338316140471222316) (lf 2056381) (lf 2056381)) (node (lf 12618104419557713690646) (lf 1130533261996294212) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16577798329) (lf 828744798566744086) (lf 16577798329) (lf 16577798329))) (node (node (lf 794689) (lf 918829986596020270) (lf 794689) (lf 794689)) (node (lf 680003) (lf 1130531058946473992) (lf 680003) (lf 680003)) (node (lf 16980353237) (lf 8707493781512778776584) (lf 16980353237) (lf 16980353237)) (node (lf 3211529) (lf 8781587017975575740452) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074117765) (lf 3457359) (lf 9076861034940148318264) (lf 11074117765)) (node (lf 1062952877763674252) (lf 117657408552976) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15772262603) (lf 1071941933398343700) (lf 15772262603) (lf 15772262603)) (node (lf 16040911047) (lf 9076734907762302648328) (lf 16040911047) (lf 16040911047))) (node (node (lf 112710479093893) (lf 3441021) (lf 112710479093893) (lf 112710479093893)) (node (lf 6936804533563976614036) (lf 139650057355316) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430150867) (lf 101165472088112) (lf 14430150867) (lf 14430150867)) (node (lf 16443662547) (lf 9002749776382260445198) (lf 16443662547) (lf 16443662547))) (node (node (lf 10182981046450943836164) (lf 14362894422) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 8389107765) (lf 7527172400960118521908) (lf 8389107765) (lf 8389107765)) (node (lf 48934106603593) (lf 1130534361642156102) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056435) (lf 9002902903167637831702) (lf 2056435) (lf 2056435))) (node (node (lf 99517413499013) (lf 1135007172595253302) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747289221) (lf 747682759690207244) (lf 117111747289221) (lf 117111747289221)) (node (lf 123710025179345) (lf 7231790284410349322248) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522845) (lf 891803990382477350) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208302727) (lf 3227993) (lf 936856483223175236) (lf 11208302727)) (node (lf 131403384971431) (lf 7527136352371890192400) (lf 131403384971431) (lf 131403384971431)) (node (lf 130305886871749) (lf 972862741730230294) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726091) (lf 7231799293808627335180) (lf 15906726091) (lf 15906726091))) (node (node (lf 96216999387275) (lf 13087408144) (lf 96216999387275) (lf 96216999387275)) (node (lf 93696104730988573316399126) (lf 112163608428616) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 102762974726248130400632900) (lf 134150821412912) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16980549813) (lf 9076861011850404134926) (lf 16980549813) (lf 16980549813))) (node (node (lf 3691175943) (lf 864780749122306076) (lf 3691175943) (lf 3691175943)) (node (lf 4362592303) (lf 8265105225299742343240) (lf 4362592303) (lf 4362592303)) (node (lf 761939) (lf 138002668978256) (lf 761939) (lf 761939)) (node (lf 9335178535360133824700) (lf 747687706687225892) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1035927981061849222) (lf 1144019869408149568) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1646665) (lf 1130533258238197772) (lf 1646665) (lf 1646665)) (node (lf 1925349) (lf 8707601867903835865096) (lf 1925349) (lf 1925349)) (node (lf 3506477) (lf 8560226090190170095654) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 1044942872669356080) (lf 1204357)) (node (lf 7046832137) (lf 1008922877850550356) (lf 7046832137) (lf 7046832137)) (node (lf 57730333745161) (lf 1130512367651176462) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315693605) (lf 74775381016584) (lf 7315693605) (lf 7315693605))) (node (node (lf 1006739467) (lf 3211625) (lf 8707908146763358076998) (lf 1006739467)) (node (lf 12282405043) (lf 95669054717996) (lf 12282405043) (lf 12282405043)) (node (lf 1504262754050588686) (lf 1130531060825522212) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 139104127590605) (lf 7969876222341210996748) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 44531361882121) (lf 1135014318145765392) (lf 44531361882121) (lf 44531361882121)) (node (lf 12953526455) (lf 139654889193596) (lf 12953526455) (lf 12953526455)) (node (lf 9002984002601856041108) (lf 101165472677944) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577781975) (lf 9076861015148939018260) (lf 16577781975) (lf 16577781975))) (node (node (lf 846763051944411276) (lf 918841537910636588) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8657575993) (lf 137997836484616) (lf 8657575993) (lf 8657575993)) (node (lf 8389402717) (lf 1130538762238869612) (lf 8389402717) (lf 8389402717)) (node (lf 3187075) (lf 7969876235535350530084) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483101701) (lf 3162439) (lf 134149009473584) (lf 2483101701)) (node (lf 59926672416805) (lf 1144052854756982908) (lf 59926672416805) (lf 59926672416805)) (node (lf 128106595131529) (lf 1130504671472320532) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047274535) (lf 7674737322161552801800) (lf 7047274535) (lf 7047274535))) (node (node (lf 81000834017453136398098436) (lf 3211639) (lf 1099008060041363564) (lf 81000834017453136398098436)) (node (lf 93091568025196665124454420) (lf 116559910174766) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 15101206733) (lf 1130522264866586662) (lf 15101206733) (lf 15101206733)) (node (lf 16040960233) (lf 6051207674188580175886) (lf 16040960233) (lf 16040960233))) (node (node (lf 114358941237384) (lf 12885450816) (lf 114358941237384) (lf 114358941237384)) (node (lf 2056383) (lf 9371864818334892130348) (lf 2056383) (lf 2056383)) (node (lf 135804250415303) (lf 1130537660042870852) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443449529) (lf 1107967979624464406) (lf 16443449529) (lf 16443449529))) (node (node (lf 1297089473536032784) (lf 1008901984982138926) (lf 1297089473536032784) (lf 1297089473536032784)) (node (lf 1728707) (lf 1130534357481406472) (lf 1728707) (lf 1728707)) (node (lf 16980353181) (lf 6051171642093026263048) (lf 16980353181) (lf 16980353181)) (node (lf 3178765) (lf 8560262117887677497380) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221798021) (lf 3375445) (lf 7674737355146901635140) (lf 13221798021)) (node (lf 61026184060971) (lf 6346382602065745772560) (lf 61026184060971) (lf 61026184060971)) (node (lf 59928551710789) (lf 747682760361295894) (lf 59928551710789) (lf 59928551710789)) (node (lf 15503777959) (lf 8781623031379431981064) (lf 15503777959) (lf 15503777959))) (node (node (lf 7526974222789667537028) (lf 3359103) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 9002857884217955877012) (lf 116560447045686) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309182611) (lf 108862053597232) (lf 16309182611) (lf 16309182611)) (node (lf 2007157) (lf 8560036925811680657422) (lf 2007157) (lf 2007157))) (node (node (lf 99516339626131) (lf 15033983072) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953559221) (lf 9371954895824997842998) (lf 12953559221) (lf 12953559221)) (node (lf 1549291054346977364) (lf 138001997889606) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 70926889492541) (lf 936831194455736342) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1026919682631049378) (lf 918839888039215168) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8412670170696942895236) (lf 828747552983023628) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 123709958095064) (lf 7231799291609604079624) (lf 123709958095064) (lf 123709958095064)) (node (lf 3473695) (lf 1098969576328527910) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355835527) (lf 3359067) (lf 972885280242204740) (lf 13355835527)) (node (lf 1071961176664260774) (lf 7822338300747308433424) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 114912724033677) (lf 1062934734277804054) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941613) (lf 7305649320498383061004) (lf 1941613) (lf 1941613))) (node (node (lf 95667176464522) (lf 878296495001272336) (lf 95667176464522) (lf 95667176464522)) (node (lf 135802102669463) (lf 138551887888456) (lf 135802102669463) (lf 135802102669463)) (node (lf 102762974726246480931749908) (lf 10402922544) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139104664461525) (lf 738671705970737172) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 118209782145159) (lf 900827138327379996) (lf 118209782145159) (lf 118209782145159)) (node (lf 516151) (lf 9371954912317672259668) (lf 516151) (lf 516151)) (node (lf 1810635) (lf 1130533263338471512) (lf 1810635) (lf 1810635)) (node (lf 115457138711704186634747966) (lf 936838887815643172) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 2617548809) (lf 918844288233209928) (lf 2617548809) (lf 2617548809)) (node (lf 40136939708425) (lf 1107970729880502284) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925351) (lf 6789149491433807593480) (lf 1925351) (lf 1925351)) (node (lf 3457327) (lf 8707908129171172032550) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204359) (lf 3522875) (lf 972886377069330480) (lf 1204359)) (node (lf 3154468875) (lf 1008923970718318659) (lf 3154468875) (lf 3154468875)) (node (lf 110514274869385) (lf 1044920335231418382) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241477) (lf 7969822176946659196936) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476770955) (lf 3178861) (lf 1098987169320435782) (lf 11476770955)) (node (lf 16308953267) (lf 109962706092076) (lf 16308953267) (lf 16308953267)) (node (lf 5436448841) (lf 90170356400164) (lf 5436448841) (lf 5436448841)) (node (lf 1957999) (lf 8707754992490189996044) (lf 1957999) (lf 1957999))) (node (node (lf 3288473609) (lf 10469531676) (lf 3288473609) (lf 3288473609)) (node (lf 516147) (lf 8265096193911231774748) (lf 516147) (lf 516147)) (node (lf 65426915254343) (lf 936856485035114564) (lf 65426915254343) (lf 65426915254343)) (node (lf 135805995245751) (lf 7674584207470803320854) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 8117414155484147122316) (lf 1135001672419401772) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115624304824) (lf 1130511267736879112) (lf 106115624304824) (lf 106115624304824)) (node (lf 8389369933) (lf 6051162634893771505672) (lf 8389369933) (lf 8389369933)) (node (lf 3285391) (lf 7969885242734605287460) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483200005) (lf 3342663) (lf 8560172056890246201400) (lf 2483200005)) (node (lf 90673421184014633310388236) (lf 94567664025616) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 128107668906121) (lf 1130512368053829652) (lf 128107668906121) (lf 128107668906121)) (node (lf 7986798663) (lf 8781541966586139164680) (lf 7986798663) (lf 7986798663))) (node (node (lf 112710479093899) (lf 3309943) (lf 112710479093899) (lf 112710479093899)) (node (lf 134702322573461) (lf 139649654702126) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709085524113) (lf 1130533259983028262) (lf 123709085524113) (lf 123709085524113)) (node (lf 130857723298000) (lf 738668407435853838) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 10134659219) (lf 13691543628) (lf 10134659219) (lf 10134659219)) (node (lf 1400987) (lf 7896026214343152943150) (lf 1400987) (lf 1400987)) (node (lf 9076798002144061571270) (lf 1130517868967493702) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 135256306548920) (lf 7305793441184017317910) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 417827) (lf 864790095440904244) (lf 417827) (lf 417827)) (node (lf 42336097181701) (lf 1130538755527983112) (lf 42336097181701) (lf 42336097181701)) (node (lf 17114587351) (lf 7305550239107557474312) (lf 17114587351) (lf 17114587351)) (node (lf 3195157) (lf 972867688056160292) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2617319431) (lf 3490133) (lf 9002902928456405270596) (lf 2617319431)) (node (lf 25841409253391) (lf 8264843985735028801552) (lf 25841409253391) (lf 25841409253391)) (node (lf 59929625468997) (lf 828747553654112278) (lf 59929625468997) (lf 59929625468997)) (node (lf 15638257865) (lf 8707908112678497615880) (lf 15638257865) (lf 15638257865))) (node (node (lf 7527046286980976582788) (lf 3473791) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 31339772698647) (lf 139650191573046) (lf 31339772698647) (lf 31339772698647)) (node (lf 48933972369429) (lf 118757658394672) (lf 48933972369429) (lf 48933972369429)) (node (lf 13724904574675183108148) (lf 972855590743572494) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 117110136348821) (lf 17046986878) (lf 117110136348821) (lf 117110136348821)) (node (lf 12685058221) (lf 7896161332227578953792) (lf 12685058221) (lf 12685058221)) (node (lf 123709622509781) (lf 1062963871671484496) (lf 123709622509781) (lf 123709622509781)) (node (lf 114852675792889672658288700) (lf 6789149506826970382372) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1368103) (lf 963875879145463872) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 1130512367516958732) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 942181) (lf 6125057697579801018376) (lf 942181) (lf 942181)) (node (lf 3227941) (lf 828753599491670054) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1122313) (lf 3490139) (lf 9076861041537218084932) (lf 1122313)) (node (lf 8781505959233624260750) (lf 94568469331996) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898132676) (lf 1130538756467507222) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13429720636300764741676) (lf 7305658327697637818380) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 9346855575561) (lf 864780748316999696) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653869361651925142) (lf 123158993305676) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704470319301) (lf 1130512370469748792) (lf 134704470319301) (lf 134704470319301)) (node (lf 69826975260759) (lf 738671711339446292) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 963870385950048390) (lf 963856087936163868) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1040447) (lf 130852286586990) (lf 1040447) (lf 1040447)) (node (lf 1827019) (lf 1130533264412213352) (lf 1827019) (lf 1827019)) (node (lf 1148555360443678942) (lf 1071946878650023972) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 7046832167) (lf 1144024264971190339) (lf 7046832167) (lf 7046832167)) (node (lf 57730333745223) (lf 1130485979371716622) (lf 57730333745223) (lf 57730333745223)) (node (lf 1990891) (lf 7969741112153366380552) (lf 1990891) (lf 1990891)) (node (lf 3326257) (lf 1071947979370119206) (lf 3326257) (lf 3326257)))))) (node (node (node (node (node (lf 548869) (lf 3473717) (lf 1044936275599491120) (lf 548869)) (node (lf 3288637449) (lf 1008918479804039244) (lf 3288637449) (lf 3288637449)) (node (lf 44535120437257) (lf 85221681004558) (lf 44535120437257) (lf 44535120437257)) (node (lf 8929278100447367282850) (lf 828737101985349640) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 79174032212100) (lf 3490145) (lf 8781587036667273412678) (lf 79174032212100)) (node (lf 3288719377) (lf 109961632350236) (lf 3288719377) (lf 3288719377)) (node (lf 8707854109071898083468) (lf 137999715532836) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127639725) (lf 936825693676109836) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 26939175854089) (lf 918841536031588368) (lf 26939175854089) (lf 26939175854089)) (node (lf 35737953558581) (lf 138552693194836) (lf 35737953558581) (lf 35737953558581)) (node (lf 134704738771093) (lf 1130531062167699512) (lf 134704738771093) (lf 134704738771093)) (node (lf 13798700558169410289718) (lf 7674728321559367811092) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1269899) (lf 783720904101576748) (lf 1269899) (lf 1269899)) (node (lf 17114325175) (lf 1130484879457419272) (lf 17114325175) (lf 17114325175)) (node (lf 1728667) (lf 1130538761970434152) (lf 1728667) (lf 1728667)) (node (lf 70927023841377) (lf 7674674287159932289060) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1597579) (lf 3547567) (lf 1044953867785797680) (lf 1597579)) (node (lf 15772016811) (lf 1135030262339436640) (lf 15772016811) (lf 15772016811)) (node (lf 119310502125705) (lf 1130534357884059662) (lf 119310502125705) (lf 119310502125705)) (node (lf 16443547845) (lf 7969876220142187741192) (lf 16443547845) (lf 16443547845))) (node (node (lf 24740957921293) (lf 3285391) (lf 1044949471350030416) (lf 24740957921293)) (node (lf 64324987412517) (lf 138550008840236) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750395977) (lf 882796796832153638) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040943791) (lf 936825696897597452) (lf 16040943791) (lf 16040943791))) (node (node (lf 114908697059469) (lf 11678277678) (lf 114908697059469) (lf 114908697059469)) (node (lf 1548467) (lf 8265006130714777223212) (lf 1548467) (lf 1548467)) (node (lf 12618104419557713788998) (lf 1044942876092203076) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16577896665) (lf 7231871356900223533078) (lf 16577896665) (lf 16577896665))) (node (node (lf 794653) (lf 900815593925050414) (lf 794653) (lf 794653)) (node (lf 565315) (lf 972862740790706184) (lf 565315) (lf 565315)) (node (lf 16980386013) (lf 7674476113383164837896) (lf 16980386013) (lf 16980386013)) (node (lf 3514795) (lf 7969930278730879074340) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074084997) (lf 3490125) (lf 8560226100085774745656) (lf 11074084997)) (node (lf 846771849111306380) (lf 109960827043856) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8560262142083443753096) (lf 1044920335634071572) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638257863) (lf 8560226073697495678984) (lf 15638257863) (lf 15638257863))) (node (node (lf 112710479126669) (lf 3375485) (lf 112710479126669) (lf 112710479126669)) (node (lf 134702591025301) (lf 117659824472116) (lf 134702591025301) (lf 134702591025301)) (node (lf 5839167571) (lf 1107976778201088038) (lf 5839167571) (lf 5839167571)) (node (lf 15839592656) (lf 7969732108252646506510) (lf 15839592656) (lf 15839592656))) (node (node (lf 1220629) (lf 14228676692) (lf 1220629) (lf 1220629)) (node (lf 4362575917) (lf 7822338317239982850094) (lf 4362575917) (lf 4362575917)) (node (lf 9076798001593970114710) (lf 1062958374113345606) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1040507) (lf 7674737329858134196246) (lf 1040507) (lf 1040507))) (node (node (lf 1351717) (lf 900827140072210486) (lf 1351717) (lf 1351717)) (node (lf 117111747322053) (lf 698139315498287116) (lf 117111747322053) (lf 117111747322053)) (node (lf 8657838169) (lf 6051198663690790535176) (lf 8657838169) (lf 8657838169)) (node (lf 3391773) (lf 9076861023945032040484) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4765048839) (lf 3539287) (lf 8707800059272789360708) (lf 4765048839)) (node (lf 91277957880799342247591950) (lf 9371729694952907980816) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 100344827939107644646129676) (lf 1130512368188047382) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1925227) (lf 7674485122781442850828) (lf 1925227) (lf 1925227))) (node (node (lf 122891) (lf 9663963152) (lf 122891) (lf 122891)) (node (lf 93694038668630720082395158) (lf 123158187999296) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327403610133) (lf 138004547862576) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104664576181) (lf 7674728318260832927758) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7822230220957683957892) (lf 878296495806578716) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16980091037) (lf 9371864833728054919240) (lf 16980091037) (lf 16980091037)) (node (lf 14564368585) (lf 1130537660848177232) (lf 14564368585) (lf 14564368585)) (node (lf 1139548161054703804) (lf 8707610890496253411364) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 819750800901554310) (lf 1135012670153392192) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1035937878814244998) (lf 1044920335097200652) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 942187) (lf 7674584199774221926408) (lf 942187) (lf 942187)) (node (lf 3391789) (lf 9002893904764476096550) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522871) (lf 891820483057057840) (lf 77978150488493595035746308)) (node (lf 7046733833) (lf 963886874261880899) (lf 7046733833) (lf 7046733833)) (node (lf 57730333810761) (lf 882790748645785614) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047258181) (lf 972852292208689160) (lf 7047258181) (lf 7047258181))) (node (node (lf 109960827576454) (lf 3309923) (lf 8560262136579375169606) (lf 109960827576454)) (node (lf 1466419) (lf 123155772080156) (lf 1466419) (lf 1466419)) (node (lf 7449665551) (lf 1130512369127571492) (lf 7449665551) (lf 7449665551)) (node (lf 16980484301) (lf 8560117989505461846028) (lf 16980484301) (lf 16980484301))) (node (node (lf 44533509398543) (lf 963877532305375248) (lf 44533509398543) (lf 44533509398543)) (node (lf 1405158271937331252) (lf 139652339056726) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 9003002018649834406084) (lf 1130534360702631992) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114783975) (lf 8560181044298291658772) (lf 17114783975) (lf 17114783975))) (node (node (lf 10478164998020038557708) (lf 900827139401121836) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 8657575999) (lf 747682759421771784) (lf 8657575999) (lf 8657575999)) (node (lf 1810525) (lf 1099008061853302892) (lf 1810525) (lf 1810525)) (node (lf 1729453183866765376) (lf 828752499980042276) (lf 1729453183866765376) (lf 1729453183866765376)))) (node (node (node (lf 1089541) (lf 3260741) (lf 127551939608624) (lf 1089541)) (node (lf 59926672416811) (lf 1144037459110920259) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912455598217) (lf 747682760227078164) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449944167) (lf 9002893888271801679880) (lf 7449944167) (lf 7449944167))) (node (node (lf 80999653353768227677749252) (lf 3277173) (lf 9076861061328427384936) (lf 80999653353768227677749252)) (node (lf 93089501971846011145191444) (lf 105564793733166) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 123709085556937) (lf 936839992360697894) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203773485231) (lf 1044912087954685964) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 936828446616682632) (lf 12215148598) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1564851) (lf 7896125292435443646508) (lf 1564851) (lf 1564851)) (node (lf 119311441748167) (lf 1071964473856475204) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577667257) (lf 891795194289455126) (lf 16577667257) (lf 16577667257))) (node (node (lf 4362313745) (lf 918841538044854318) (lf 4362313745) (lf 4362313745)) (node (lf 1614019) (lf 1062934733338279944) (lf 1614019) (lf 1614019)) (node (lf 14832803997) (lf 9002641686692668473352) (lf 14832803997) (lf 14832803997)) (node (lf 3227913) (lf 9002947946860493013028) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221601413) (lf 3490127) (lf 1062950675720011832) (lf 13221601413)) (node (lf 1062952877763625100) (lf 123154966773776) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 13758980235) (lf 1098963531162615828) (lf 13758980235) (lf 13758980235)) (node (lf 16040911015) (lf 936823497874341896) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552835717) (lf 3473789) (lf 112711552835717) (lf 112711552835717)) (node (lf 9002857885867424759972) (lf 105565330604086) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309199059) (lf 138001057775664) (lf 16309199059) (lf 16309199059)) (node (lf 16443662515) (lf 9076536752677232869390) (lf 16443662515) (lf 16443662515))) (node (node (lf 10182981059645553156114) (lf 15033172003) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 4094009373) (lf 9298167918430513791028) (lf 4094009373) (lf 4094009373)) (node (lf 53332287348809) (lf 1098987171132375110) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056427) (lf 891795198181949462) (lf 2056427) (lf 2056427))) (node (node (lf 125906229502117) (lf 900825489529700416) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172896167502018) (lf 1130494775330652172) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 123709890961617) (lf 7305577260705321746440) (lf 123709890961617) (lf 123709890961617)) (node (lf 3359007) (lf 936839987327270950) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355786375) (lf 3277145) (lf 8560262135479863541828) (lf 13355786375)) (node (lf 131404458746023) (lf 8265006115321614434320) (lf 131404458746023) (lf 131404458746023)) (node (lf 112713566560397) (lf 1130522263792844822) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943819) (lf 6125057699778824273932) (lf 16040943819) (lf 16040943819))) (node (node (lf 96216999387271) (lf 702640711203520528) (lf 96216999387271) (lf 96216999387271)) (node (lf 101717107957927) (lf 116561655005256) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762089264516544363790356) (lf 138005084799024) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443547861) (lf 1071934785230585870) (lf 16443547861) (lf 16443547861))) (node (node (lf 5838921751) (lf 864776894858919964) (lf 5838921751) (lf 5838921751)) (node (lf 532543) (lf 8265096220299510841420) (lf 532543) (lf 532543)) (node (lf 1558312547454173258) (lf 1044953871208480856) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 2089087) (lf 828752495148138532) (lf 2089087) (lf 2089087))) (node (node (lf 8486322024707295297670) (lf 1144021520621748288) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453701) (lf 1071941932861472780) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990885) (lf 9002749773083725561864) (lf 1990885) (lf 1990885)) (node (lf 3359023) (lf 8560262118987189125158) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1335429) (lf 3440955) (lf 1062957271447273520) (lf 1335429)) (node (lf 7046897673) (lf 1135023662652096579) (lf 7046897673) (lf 7046897673)) (node (lf 114912455614661) (lf 936833944174329870) (lf 114912455614661) (lf 114912455614661)) (node (lf 7852564549) (lf 7231952413996934955016) (lf 7852564549) (lf 7852564549))) (node (node (lf 2885787659) (lf 3228009) (lf 9003056051943247773766) (lf 2885787659)) (node (lf 12148170899) (lf 98967589650476) (lf 12148170899) (lf 12148170899)) (node (lf 1504262754050555918) (lf 1062939682415673380) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 139104127590573) (lf 8560172032700990390284) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3288473613) (lf 1143993478645571600) (lf 3288473613) (lf 3288473613)) (node (lf 12953526453) (lf 7527046286976412385308) (lf 12953526453) (lf 12953526453)) (node (lf 9003002017000365523092) (lf 138001058365496) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577781943) (lf 6125057705276382412822) (lf 16577781943) (lf 16577781943))) (node (node (lf 990878240020267148) (lf 963864884029186092) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8657575985) (lf 828747552714588168) (lf 8657575985) (lf 8657575985)) (node (lf 6241820749) (lf 1099009161364930670) (lf 6241820749) (lf 6241820749)) (node (lf 3195139) (lf 8560172045895129923620) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630585349) (lf 3211591) (lf 135248521117744) (lf 4630585349)) (node (lf 59926672416781) (lf 1144052852273938499) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107668971721) (lf 882790749048438804) (lf 128107668971721) (lf 128107668971721)) (node (lf 7986864231) (lf 7969885227341442498568) (lf 7986864231) (lf 7986864231))) (node (node (lf 86321394720907) (lf 3228023) (lf 1108015259296120940) (lf 86321394720907)) (node (lf 93091568025198314593222676) (lf 117659421818926) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 123709085556881) (lf 1044926383417786406) (lf 123709085556881) (lf 123709085556881)) (node (lf 16040960209) (lf 675618012652552206) (lf 16040960209) (lf 16040960209))) (node (node (lf 114358941221000) (lf 13087801408) (lf 114358941221000) (lf 114358941221000)) (node (lf 1466539) (lf 8265096202707324796972) (lf 1466539) (lf 1466539)) (node (lf 119311441649815) (lf 1130538759554515012) (lf 119311441649815) (lf 119311441649815)) (node (lf 15638143161) (lf 82471962411030) (lf 15638143161) (lf 15638143161))) (node (node (lf 303139) (lf 1008901980485607470) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 1098963530357309448) (lf 1613893) (lf 1613893)) (node (lf 9298167940976408625308) (lf 6124958618387998687240) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3195149) (lf 8707836070477622345764) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7231862348606289805445) (lf 3391829) (lf 7969885260326791331908) (lf 7231862348606289805445)) (node (lf 26941189316623) (lf 6420169578360718196752) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928820162629) (lf 1130494776001740822) (lf 59928820162629) (lf 59928820162629)) (node (lf 1908841) (lf 9002983960264349253640) (lf 1908841) (lf 1908841))) (node (node (lf 7527046280383705464964) (lf 3383707) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9002857885867424645268) (lf 117659958689846) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8929188018558074372242) (lf 138001997414448) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727329169461) (lf 747675612059320334) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 117108525670547) (lf 16912769148) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953559213) (lf 7527172407557188288576) (lf 12953559213) (lf 12953559213)) (node (lf 1549287205854937160) (lf 1130522267685158992) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 68727329366077) (lf 9076861016248450646038) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1026915284114751620) (lf 918839882200670272) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412670172895966150788) (lf 882790748511567884) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123709958095056) (lf 7305586267904576503816) (lf 123709958095056) (lf 123709958095056)) (node (lf 3490079) (lf 1107976775717486630) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208417415) (lf 3391835) (lf 8707908145663846449220) (lf 11208417415)) (node (lf 1071952929991475342) (lf 7896125277042280857616) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130306155323533) (lf 1071941933532561430) (lf 130306155323533) (lf 130306155323533)) (node (lf 68726792478797) (lf 8560027917512914272268) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 95667176464518) (lf 783715955024183312) (lf 95667176464518) (lf 95667176464518)) (node (lf 135801968320663) (lf 139651399532616) (lf 135801968320663) (lf 135801968320663)) (node (lf 102762974726248130400518164) (lf 882806692436803640) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104664461493) (lf 7305649324896429572116) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 100065692762246) (lf 918820090991370268) (lf 100065692762246) (lf 100065692762246)) (node (lf 8523341879) (lf 9371954913417183887446) (lf 8523341879) (lf 8523341879)) (node (lf 2056413) (lf 1130537661385048152) (lf 2056413) (lf 2056413)) (node (lf 14093889002893577470014) (lf 972867685371478052) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 7046750245) (lf 963880277192015939) (lf 7046750245) (lf 7046750245)) (node (lf 48933703852103) (lf 85221547442188) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990887) (lf 7231871349203642138632) (lf 1990887) (lf 1990887)) (node (lf 3506479) (lf 9003056034351061729318) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 1044943972181000240) (lf 1335431)) (node (lf 11745468587) (lf 1008923977362178134) (lf 11745468587) (lf 11745468587)) (node (lf 119311039013063) (lf 1130531059349127182) (lf 119311039013063) (lf 119311039013063)) (node (lf 15638241445) (lf 8560117987306438590472) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624254603) (lf 3195245) (lf 8560262142076933308496) (lf 13624254603)) (node (lf 16308920467) (lf 112161729380396) (lf 16308920467) (lf 16308920467)) (node (lf 6510223437) (lf 91269867372582) (lf 6510223437) (lf 6510223437)) (node (lf 8523735147) (lf 9002902897670079692812) (lf 8523735147) (lf 8523735147))) (node (node (lf 5435957257) (lf 13087506460) (lf 5435957257) (lf 5435957257)) (node (lf 516139) (lf 7527055302971760164908) (lf 516139) (lf 516139)) (node (lf 48934106488855) (lf 1130517868833275972) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204310323383) (lf 7969732112650693017622) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 188431) (lf 1135014320024813612) (lf 188431) (lf 188431)) (node (lf 106115624304824) (lf 891797947497889800) (lf 106115624304824) (lf 106115624304824)) (node (lf 6241755165) (lf 6124949611188743929864) (lf 6241755165) (lf 6241755165)) (node (lf 3293443) (lf 8560181053094384680996) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630683653) (lf 3375437) (lf 882806690624864312) (lf 4630683653)) (node (lf 90673421238059478307651596) (lf 95667175669776) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8560262142083443769540) (lf 936833944576983060) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7986798631) (lf 9002902895471056437256) (lf 7986798631) (lf 7986798631))) (node (node (lf 86321394720901) (lf 3342711) (lf 86321394720901) (lf 86321394720901)) (node (lf 103916265447589) (lf 100067638165556) (lf 103916265447589) (lf 103916265447589)) (node (lf 14027399313) (lf 1071947981182058534) (lf 14027399313) (lf 14027399313)) (node (lf 15973843176) (lf 6789140487533087719438) (lf 15973843176) (lf 15973843176))) (node (node (lf 12013707411) (lf 13690830915) (lf 12013707411) (lf 12013707411)) (node (lf 2056363) (lf 9371765740242601426990) (lf 2056363) (lf 2056363)) (node (lf 8191327264458147414166) (lf 972886381565771846) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1108019664322756792) (lf 7674728322658879438870) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 1351843) (lf 900827139937992756) (lf 1351843) (lf 1351843)) (node (lf 97926681115943860034904130) (lf 85221279006728) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 139653010940118) (lf 7674485120582419595272) (lf 139653010940118) (lf 139653010940118)) (node (lf 3277077) (lf 8707908128071660404772) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764803079) (lf 3408215) (lf 9076689904751377694788) (lf 4764803079)) (node (lf 61026049810471) (lf 7379472327789397770256) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928551661581) (lf 1130504671606538262) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257865) (lf 9003056017858387312648) (lf 15638257865) (lf 15638257865))) (node (node (lf 1171471) (lf 3506559) (lf 1171471) (lf 1171471)) (node (lf 65424767508519) (lf 109964048269376) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327135158341) (lf 138003205521456) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980549875) (lf 78073915899918) (lf 16980549875) (lf 16980549875))) (node (node (lf 810733704834072708) (lf 17046683715) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12685058205) (lf 8265096213702441074752) (lf 12685058205) (lf 12685058205)) (node (lf 14564384981) (lf 1130533262801600592) (lf 14564384981) (lf 14564384981)) (node (lf 114852675792889672121417788) (lf 7305658340891777351716) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3691372583) (lf 963877535526600768) (lf 3691372583) (lf 3691372583)) (node (lf 127008023060679) (lf 936833944040112140) (lf 127008023060679) (lf 127008023060679)) (node (lf 827427) (lf 738665108900970504) (lf 827427) (lf 827427)) (node (lf 3326245) (lf 7305793449980110340134) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4899086345) (lf 3539291) (lf 1062957272789778500) (lf 4899086345)) (node (lf 3288719405) (lf 95667980976156) (lf 3288719405) (lf 3288719405)) (node (lf 8117504253868195217548) (lf 82471963025430) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980484331) (lf 8707610877302113878028) (lf 16980484331) (lf 16980484331))) (node (node (lf 1140973581) (lf 864770297789153296) (lf 1140973581) (lf 1140973581)) (node (lf 9076626847213796245654) (lf 138552156323916) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 117112149942421) (lf 936849887965347896) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826975162423) (lf 747678905225494548) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 117659959222406) (lf 1008895937198424092) (lf 117659959222406) (lf 117659959222406)) (node (lf 12953575607) (lf 698134917183275016) (lf 12953575607) (lf 12953575607)) (node (lf 2056415) (lf 1071984265065775208) (lf 2056415) (lf 2056415)) (node (lf 1148555360443678910) (lf 1098968476816900132) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 3825524745) (lf 1144024269602144328) (lf 3825524745) (lf 3825524745)) (node (lf 48933166964745) (lf 738675560569667598) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925315) (lf 8560036922513145774088) (lf 1925315) (lf 1925315)) (node (lf 3162419) (lf 1098969577134391334) (lf 3162419) (lf 3162419)))))))
set_option maxRecDepth 524288 in
private def p30355 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e4a906c82b09ca2314435855aa41719a433e5209827605c28e1c647076210948e152078bf217ec016520588f60f4a29cc5390b1914261d88645084a1422901c11d1ee948062e38558a3ef185c7d751f18e12181a8f7c05f23bd479e7d4920123e23e1c8f38f6103f63dd28f3c7331f5e1cdc7d38fb1038219240f6913905b23c748f78f9b0762479c02d91f6a3df18f48f752018e5a47ca8ffc81f117d2236462888d0bd147f644088bca3f707040f647a18f4220c28fcc8c3116547de01b916123eb45ac04051f39f0e47c61088f74a3df017c1d4851f07ba20d441c88c3114e1eac3e191ee8db722b436d51ef8102000c0b851ed85e607b28f5c3a7006e0f128f0c3af23c147a61138342a3cf3e4c20d83e6a2d745ac41551e5806e45828f0c05323c1478e3249138a3c310c41ea51df875218f428e83dca3bb004401086270a060f528edd1c723b320ec8ead1d50cb1475e2be847c8bfb17f435951d59102226a8e9d15b112545861d3861709c60f122a2c3b1083a45822a1c5430af615128e8c07b221d473e2668540a39b13941e251cb8c4e140c8b140f7875e03da8e4c51f15e1471e31e852507b94716035808c8603194403783e885ff0bfc1978300a38714dc1f451c1802a00440bb51bf802205e21f1c3b107c546f645387c2a37701d41f342d78e221c4c0bd42d385ae0c9c16951b98b4616e42e950f780f643da8dbc53507c546d62f48703111a231445a417f8aee15c41c3878082f705fc00e817aa3671c4c89b51b18c62183436586591126230c4598704a35f06fc02681d2a35b04f40af51ab897646a62b485d8817b008c05e88248fd722a43f551a78c56076a8d2c4ff0b19468e04d80d2a34306a4499519f870a0be28cec13d02f1466e351849523332104465884aa32f06ac55c50c984d21d1c8645195827a05928c7c09b01ad46360ab918c8bb706ac8c745d98bb615c42ec519391c22076191882710390bae17588db91b62036460880ca3230ebc31383d70b5e14340cc518f83462a3a8c6c5af0331462e0d581a915cd066e0c1819aa31306a40d18a84a30f061c0c180d4899f133c3695185906e460e46288aca303026c079422183860884016517f9476069c527517d87020e6a8bdc01f0c0d45e61d4806707b922be45388aea2ef0a541a151758382193c3034531828614c426b51738266023a8b8c64f00da07aa8b7c08d22db023c0348132a2d723143d647fb91721fea8b4c83511861eaa8b3c41307f22e828b2c21f04e521664608858a2c70ebc219916180920f528afc6070e9a1b442c6515d86da0e623adc3490eb50f0e1d383c2a2b7230c41a51598af2162c23f475b8e8a1d6a8abc06b011145560d28a448eb31d143ac5153949a05bc5215151874e183c20283c2a29f062c545514d89ca2c128a5c13d02c10376225859308c5036606c801301b945262d583c708fd1c863a585bd0e421e0237ac66509621b1a372c6f50dca181a8a3c3510cf21d7a8a2c5bb0ed5450e2c885510b951dae3a583830f050e9654781af15cd05a62d8876a82c7058c00a8168874706fc0238629058a0762048c3a5064a0e8a047c0910022023a8a0c06b011d44fe02983d08f33008c00e80f28f2f003c3cc87968cdf19bc228513d8e961c243c0857b0da544ee30e83cea273070417881eca26f0e1c3bf45098a6a0fa227ec4fd0a12163289ac64903d944ce14e8342a26316ac241512f8de61cfa896c3b10842191c1f4512b852a0bea894c05302c91e763ce886f0aad449e09e817c8f0b1d2c3c24811914e20421f2c3b107c944961d781bf00aa00b2891c4cd0b1943ae20d911a8017188c23c83d68003002c00090ea8f7b23143de47a18f4222c2612cc27184a1632890c62b00aa0f4a88fc881106143ae0a890eb0aad0f9629b841f07c94476210911b8c8e44523efc4e515dd1e8e3d187de8143061c0505119914e21ba88bc3b107c944561d883e6a227195413a510f8762443a888c32904f1433624987a50fa92136866884ca21f19541f3510d8ca607b20f7c1c103dd442e09e8176a17716a485d510982b6055c01643eb87620faa883c3b10caa0faa87ac18321e944160e0865503dd440e1ac83a0a20320b43dcc8b90f7143fe1ad83a0a1e7060c879484991ae21223dfc8a70f7d228645c88a0a1fb169423f50eba1d61ef2471c8b911c543ee3a4876aa1f3231441550f78caa07b23d2c7a510991f9e46587e690cb222443250e78306439a87ac5b321e70d640cd50f186ae4362877c55721db20ac875c8c510d542f62d990bca1cf16d4873477f8e961dfa874c18701e5439e1b3819aa1cb201446088cca1c7087c13a50e1814619d486c50df91aa231a86ec3570735436e0e181c50685436610f824c8f8f232c3e3488b91160e62401c8cb1005435e1d983b50b19435614882b28a57131c29550d38762193403c83e6a1a30a54867c21f06ba0d0a445c8c9104520960cd819706be059207bc62707a903d607a801b01ed1ea63d488248ff31ea43fc47958f2a222c2f450c9a1921de2866c8a911b9432e13490c991ba1fd645487f48fdf235c3f750c7827a00b2862c4cd0a25232646588c88f9f235c3e750c391be1f5e44487d691ab235c46a50c1864e0bea85fc355073542f60c180d121770d8c0cd47a78f4e1f2a0ccc183033142e6339833d0b19) (ReplayFast.packedGroup 6 0x3e4c90f8ef9008a021c318860f244a1b6c1d883e7247201b40e08f1d07aa03b401681390cb248bc0b851d5883a44528e6d16121da156a8b8c06f07d522d62b78323116a21f2180c6db06020f9c03783d5243a023477c80491f260e9c307840924050c061d883e70a3614841808fb0a24f00fc8e650d180de3ece32691149f5f188c9024fab870a43423e5c7cb064622d6444881a913701b40e091710c9e09b413791d490770bc40bd47e380da154a3e1c81f0fc51b6e91586da8e0715cc29e46db87ce3d8403683d51f361b6c7d383fd0c6648cc2a98fb10a3a477c41d8881113622f432c83e700da154c7d885dd0e0e0b6438146db8f863e6c1f3912707da0f541f98f93075e141489f91630be6188c90d8f1d1f56472c7d791f70c6648ec7b092371f0e1cbc7d98fb10ea6149417286cb23fa1c1c09c88b52252231415186daa46f0f5489383ed247648da90dc04500d6486c044523b87ce011491a521b827a452c01680c70b66476e2278482a3ab07b41778342a24f0f9c02291db1ec2486c7c391d51e3a01ac09e91c50ac6159c893831302c9476e8fb83e707aa18cc1d4806d2466154c91d8fb123b63c728fbc3e707aa182430791f6a47b062c05847c38f8648e67b0922b9eea07f41ea51fd8d9614943e2c2e50f8947561ea863307521cbc39a8fb11f5e1b2c29291fd238d3eb60248433238920c68ea88308f8748cc77c83d51f3618cc1f3806d0aa63ec49158fa707fa14748ef883b10722204453889b117a1f0c38182d905e2482478e470387ce01b42a98fb103820f540f6864f1f5a3ecc3b886590bba1c0a915c3e700da3e6c1ea923907da0fcc9155239a4663e6c1f3806d0aa63ec41ea8633075248ec78e9239238d48ee1ea863307520bc40bd851b07ba48e641d888111361cd47d791ff8c1a19623e2c1710e0e47fc3e2523784023d8291ac06d011944360e082f7221948ce7c383d504263dd2918c797106d48be3e08892a3db0704179865303d102f62d980bc8aa707042a951b78ca246da42bc8cb10ad47361d3860f2399379e1d48de6a34b01ec883450b8a1646921e2c3a707890f9e1f38f748fc307043f04de78a3e0f721f3c3e71bcd3ea60e082f321ed21862b78861118221e23f0c2f121ed154e32991ec87cf08541eacf750fc23ea41ea86470762154c1f681fb07ce379a29cc53b0a7148b63f185e9103e22428e1c079238513ee27d858c8fc33ea41ea86470762154c1f687e11ec147ce2d585129d8b191c455c3b107cf01bc1f347e180f60f9a1eacfa91f3622ac02c83d51bce01ac03680691e3a3d8476281b90c8247cc7c387370e5a1ccc7d38fb11f5e147c17286cb0e0e22ec45387e103c2095c7ba51f391560f546f3806d24363d821eac8ab002200847cd855307da3ea41ff83f51f4e3e4c39b872b0e62187441a83d51f0e3ec47d78ef905a6157c15581ff158e3d8429280771e39227e462889e91573e6c2a983ed1f5222ac39b8fa707fe0fc49158de691573e6c45585531f4e0fc47c983ed07fe48a46f348ab9f0e3e6c8f98de71eea3ea40fc8f610c923ea43958fb10e623ebc365855307da07040f6921d05b23be415588ab116648ae7c9922980920232459c61709d61b72455cfa90e623ebc2a9872b1f621b2c31e88ab118622cc1ed8706a44f08dc309845f241520d630e8834a433089413951e18b76175a41ac50523c1204e46b88130645154e7d4855300b220d403d807900de01d47b08f1d1bce3b140dc92190e6e1cb43998fa71f623ebc172863f0a421b2c38388bb117e229c40f87e10f621f140f0817100060384040521980de01ec7b08de703fe3e1a41ac55300b23ea47cd9219106a01ac0368f1d1ec2190439b872d0e663e9c7d88faf0a3e477c36591fd85ca47f2900c3830741054609d84e5007e05428fbd1f722c63e4a41acfa90aa648647cd8de70e6e1cb47d38fb31f6247bc28e8835118621a49005219a43201ac78e8069244948667c38de7243201dc0398f1d244b067c762521983fe3d8290bc3a72431479e02280888aa7479c6f38fa90aa644d61d8864708520f9a456c1c121ed20ae38c82fe8aa7479c6f38fa91f36485c39b872d0e663e9c7d98fb11f5e18f428e86cb226a3c748f18f6100ce477c41b883b106a231444088c3105622b445e88690e06489404684351f26185c27186d90f0e154a912c02f009245847c951358c7a0ea403291c71076220445e870705b20b947b081c12269485e33292168a33011404345158a2a15cc28c521989ca00fc2ab886b10e22314440882b117a0f142ee8706a42f3e6c90c8f87244e3e9c9148f61011a011490b8725244a3ec2914cfa71f36070432481ed011a0bdc02480451f623e4c77c851d09ca2bbc57884cd0a2215c429e522787521cac3988fb11f5e1b2c046802f009201147c98ef90c2e0aac27583c50f421b72912c0670a3a477c41a88c310d2488e9008fb2a4430d5c12352198cca486290fc13b09ca05c42ab87c5103e21ca90ec0450119486690c8f611f0e486e0fc8f74a4333c747cd81c10c9207b40468045242e1cc47d392152391485e77c8f871f5e0b4c1558ac2a42b1c642a15213875e0f52908c5af032d483e19b8272a40700fc272813b078a05c441487c191861f028f3d20323cd48161d7804f240947f641d91fd0e0d47de282850723ee)) (q (ReplayFast.packedGroup 6 0x3af417882131d7d3e8e11386069d9747f44538ecb1f6a3ee47b4806d217247bc7d181eca173195c85c51c98ce202741144fb983da3da40368fb9114d3b2e8d391c9246607b445385c5234e3da47cf806d086a3e441f68ecb1f4548ce7b481ed0cae469c03690b91f4647be32791fb05e247227d2cfa51e353ed67da8f9f087a3e727dac42708523ed27dcc4271f71469e7b4806d220d3da64538f691d763af40fe8fc18cca3b227b4d1fd1ed13e863098095007608dc059910107853da60f68fa11ebe01bc7b44fa1914e3f0421491c9114e3f0421481ed1f4601ac4538429086a3e4421e8f9d03da47bc1f68ecb9d96139401f923308ae1ad47d04fc183da469c037848d1f820fac0fe864d1ef948e60fe8fb4a46f13942ab52338ab643b41e0522f89ca0f02915c03f021a025422c923ca453446441c5203a3be147490152258b4e1d92911c60b23b1487e3058658a43720c48904fb9891a0fac3268fb8a4230b1c287520d912a19628b9d20d104d44fe32683eaa277169423e4f69891a0fac3268f689f8312341f5864d1f81229e8b988a6a24300ec89048a7914e471c89d8f85227e3b0c75a921115e214943968ecea27f44fc8fec48b03d946e630b83c4a27f471c89d8f85239144ee8fe8ebb1d9207f475e4ef78cb23b3c449915b10fd3b367bb85211f01229e77b88a703da44ec39b8ef703da229c89d8f85237220d475991cb1d9a3b0c75f82d305560f6c563513ba27e44ec8f1c06f24513bde77b917380da02340219172a3770c941814ef7a3fa229c39b8ef6a24f012430e83d29def3e240f6848b237522e62be85d6914f07b445c88a7224e3b1c7c283f71d8522e645c80492469229e77b81ed238e3e2445391e3091607b47ce91ef0e5a17647d28b0a9def07b47c48ef6a4233afc75e81f91d7548161ac81989f7714947dd4f219e3e14747905203907244642ac51fd9f1207b424591a6a3ef01b404548c191823e2c7ae81fd1edd160e2d585110b0611fa7d2c51f0a423e928a8c853105922e645c806f111e45447ca84051f6947be2e28f9c9f4712342458fa28a1b143407b4f8980de445a7c2c06f111d3bde7c28ef723753e167c283f71f11478e78f83f71e35323e6468c8f0b1947260cf8f1aa38f01ac8e2801502f146ee7af8f8503f23dca8dccec307de3b0285cd0b91f09469e7cf8f5f03fa3dca886d10d1f3e10147c85151881e100c7cb51478c9a0fa289fcec907f23b0a89dcec9080a3b02893cec7081e3b22860d0c10739448622c9150a21b0fe41f78f96a20b188c1e950f78e561cc43698606a1bb3af41098ec8a1733dcc1098f9e9def0fdc7bb81f91ec53b2e8ce8ef691af024456f40b7816e00b2465c5a9032d231624584891d95229e4538f9d07f23ed2461c57b0a2523064608f7903f23d92460c20104263d6a45dc64f03d522e645c8f9d07de3e5245cc40307ee3e42007c7bf001d22a657381a5151d229e20783f71f3d224632a83e8824704340918ebc911f191c1f4488980d24452412c1831049221e1ff91c891031d3c85c43d5875e0f5243fc3a9238d21f63a2914681bb127c06e47618e8a1d820e5c1b703950efe1d383be87830e9c1e041e1837207821eec3a907b91dd63a387748ef71d1c3bd47778e8e1dda3aec7450eb91d7e3a2875e8ef31d1c3bc48278812449a407c827101d1f6641387d88f9b209c3e648199112206242ec889110d213e444885c908f2224427481f9112211a3fec81f0ff91f6e40f87da8f67207c3d9479f91021e7a438c88110e121164548844900b230440248179196205a3cdc8cb0f35210646588409037235c40d480b91ae202a43dc8a71175214e45c88528f6f23143db429391860a4a3c9c8c30f2517a644885e890f3223c2f4456f90fe15ba43bc8790add21d643d856e903721d42b7481990fa15ba40bc8770add0c8e40d8322902b205c19147ff90320c8a3cdc81506450a4e3ff8292801f1e6c00747938f26003a3cfc79f001d42ee0c192109f6319341f14fa78aba46e27cdc3ff23dd3e4e1d891ba9f0f06fc8d344cf8e9a133a298c3b50a6119be1d9866e82d31d240b44f75875e44fa7b0c38121b90f9603c83e480170ebc0054f1d875e44ea77cc183217505160c281448da71d343694229838608a23bec74b0ef91e063a587808f071d2c3c141eb838207aa0f4c1c103d111461d98450832b060c0ca41978306065a0cec1830339076e0df81da83b306fc0ec41d5837e07520ebc1bf03ad079e0e081e687a30ebc1e843d7875e0f5a339c74f0ce51da63a487688ecf1d243b347658e921d921f4c3b107d10a860e282a089af0ed426b41d3837e074a3b6c7490ed90f4e1d783d2879f0ebc1e7489980ee4432437c07723c51c861c387208db701ec88243e7875e44821eac47507a5093e19b833105f507b64378f9b0db60f9c12780671ec20f547ba82131f0e0bc403581c103da193c32b86c490df48ac7b0824f0fc248ca180c60f1062449a127c3012465092e1258329049d0c0644c83e706023e9c91c806d1e3a01944378f9a91330f9c1808fa7247201b436d886f8caa109c88a430187aa3c74180923907ce01b40328f9b0caa1f8c7d885210c6244541f6841d1f26183c32c8899114e21bc91143019e3a0f9c91c87e31f6214840e086db21ee0b64036865503d60f5418083ed083a) (ReplayFast.packedGroup 6 0x14be299852f0b1942c620b83d4a15b187421683d4a137015486e450d80a614321eac04f07a93eee232884510e929de30e8a769eaf05c428d83ea9e2b187c767c2c303b13b0603d90ea9d7f01e488d4b2b8c8e3b023c9c44d0ce5090e14a82fc829b42c401c8e63029a1e4c8578ebf16563ac402682429d7f40c401c8e630422081c8268fc700aa41f439b840b21592cae3c990af005e004401c8e63206207ec108820702263fec8268fc70c9221bc02a805123f63d5c83e8f1505b2016c09d80810f5a1eac87c87c102e2146c75f90a9225a426c28f8b2a9d7f122475f909a9d8310847c94ebfa23a446c854842508b23afc8564b2b8e6e42b253bc41b07a51e4e01c87931cc51ed632a81ea8f270854818414d8072398c0a682439f8e081c818414d8072398c0a68ffb03df07ec818414da16200e47318d951b2640c410a90af21ba01ec039909b091e3bb2030d169010100e601c814d084e426c0308043206210f485781fd1ff601b404381251dda10e4767414d80c2010c0a6406180c242a401c8439011e04a477681ef1f75018624d803900c20124219916e80c340c4758811b03de3d5c83e83a7007611641218a771dda0254030879300de3b1a3c9c1ef1eae3ac4818921d011a3c54023813b1f8e06dc11987930f6a02ca53bc069011a011c9198fc6848700e48188427087a426c85781fd1ff61224245806d21623acc77641ef8486413401c903100d629dc2138439087a426c85490af03fa3fec244848b05e242c40f78eec94ef40c48e28047242e3f1a121d031048607e47fd4243a062090c8f7489b89e2225e42c8876890f18a40ec4243a06236546c98897040a3f1a110c295070a0bf201ccd951b262cac7e38047007201bc89a8ec11ff622b4110865503d63eac0eb86290e7e00e41108ec11ff60c4c45642219d823fec8189135215e00e411084232152107483e806f16563f1c0238a7701f636546c981d304561b047598eed0426413444d8243090e3ac2760d1351d8242ba8e9c5710a8146b62f59114a34f011c046514f86ba436289acecb007142ce034808c912f011c03690dc8f7b187c0eb4039807208865958fc7008e0536046806b00d2469c7ab4039a1362cac7e3804714ee40c46ca8d9307da00e40a690a9025204ac21d8eed1d6242bc04a822103a6123c858821303fa41347fd82bf11350886319907d1d6200ec5958fc7008e29dc07d90ad045608840ec862921664584414882d22b61ee460080af1eae06240c591ad1e290886758907d16563f1c1ae822107460b0c8598f150a2a0654275914e8443474c818414da13600e453b808316563f1c02390311b2a364c24d843f21ba187c7fd81d903ae0d740a681f92099053601c907d14ee2cac7e383a3058642cc78a851509d6122c7768125032a453c7584039885e42a401c923b1dd900e621a90af0c6610bc8548b2b1f8e011c53b862b03ae07641ae83af01060fb407d90ad024a3ac41268221226a04e42e288951126225c3de915b10a630042568f5708a604f41eb8f1509b2062c01c814c965740c490d8b2b086a47f2595ca77248204a4854921b024a071c12590311d6208cc9218b2b247d490e034841d1f66446c3605241a062469c91fd2171ead48ee20e8ec6965705ac856909b0a86147c1fb8b2aa43706dc53b90ad206241f490d8f57041207c410290af1ff64134036923b025204ac21d8eed1d6248743998061012a3c5485982ad001d48ee90d8f5714ee42a40cf8eed024a48ce24d907d038e40c4758824b090208cc22c8a9ea437485c8184a77a43629da917c4e50789486e81892171f8e011c7905217841207c410290af1ff621bc82651fd841242ba8f7c213215d474e109904c94ef3d5c53b91a7833e3bb253bca771d863ac2880c51f07ee0f72761c069230129de8568fbb1dda29dc03480a32062022c024804720fa3f1c12582331d86045c52f4ec3880610241f890a91d8642ba53bcfbb1dda01a48188a77213610a421190af0d8207f47598ffa94ef42b47ab910107da0f64032851f0a8629dc8578633226a474c1ee4a77814610d421d907d2152120422c8a76a26b40c41098209209a3f1c1d191ff2165440608b9030a1bb192430f90b9a3f607ac0ec8fab03ad3f0631581d89f77067c7ab4fb9866209323bad1930ee93ed631581d69ed3300428f879d8f3a20e277bc13b012a00e477b4f2180d6021a77bc3a9246230020a8c04703a5003e01f83a70276003c0a84ecf891642a2765c06f22693b1e245909a9d87447484d4ec183fa40c2243c03b012a11648909101016512062408575090d3afe01f922e9d6b1a4c36041ef84e2193c0f74eb384e222ea280cf210a3e3eea27dc50109f5379e307921a980301946f348a78dbe181a0c8cecb1ed2229c1f681ed234e3b0c7da8eb500ca3b04763851f1d7e1f8c767887f107246f44628c0117fe01b4327889b23f60b649048eb3008a0b040438133032205c409c815e9d7f3b2c4538ebf1d7a084c7e04ec1914e3da476591a71d863ed475a806507da10f42198ec91d8218cc3078fb91d7e1f8c77b4fb99d96229c21e90dc9f6b3b2c8d38ec31ed201b445381ed1f723b1c21e8ec91f6a3b2c0f691a7118a3b0a7dcc8991d9e18f403683ed0a3a3ee47648649086a47ec76082d9242e46747594fb980da23147dac64f23f6))) (q (q (ReplayFast.packedGroup 6 0x206698b8a4724d621f497b8af524de4c3457988cb018e2bb446b8a9d068e2bbc2d4819906be2b0c36b92cb119e211446386790b3a1d140519301103121f60a3931715de49bc523926b261a2bcc98c8819a62e49bc523926b261a2bcc2d48aed0896235c54e924715e2131c26085970b52175c2ec85bb0a922bdc3a388191036234442a84f10daa3d9c57a878910f94c662d484b7018e175c98ac57d26294c5e5238adea62b120c23f805325554c4e2b09282a62316e42b085d2a3df16748f792caa61f15942ec530d835a2b7a97bc5b525ed4c0e1a3828126053efe2da8f6786ce1da26f6cded1f7e080c7b3530b90b213da984c4b909014b262da92c8a60f0e2413dc7110b7a1e0213bc27b066209da982c5931d9e21f2981c21b047d4c06225881b09c2119a97fc4c710354bee35692faa5fb093c13a52fb87121e0a97cc0c721cd4bde1b3819888ef0d9c873847702d14bd607592f38d4609a2978c0c7032d3d663808f58a5df169c87d50cb8d46432c3bd52ed8ca607a2947c35b0b4e4a3c3b452eb86b643ea861c37d0e02430a974c07303cd4b9e10d80eb04d14ae695c88cca5cb0df43bc52e3900a0ac2970c2690ff212523e6c34f24761b5c3e688d325951b460a086d109ad4b7e46d877aa18705bc3bd90c303414b7640987e504754b1618b839e9de30d2c148830903920abc962824095a318940ea4ab18e261e02523c09115620d641aa8ac306b60c545688a8715ea069c0d18af3148e4a0c2b085650e6a05ec5788aef02c605bc36b8ef0a52709fc0ef87ff86ea1ffa558c8d72486499c54e8ab115a20de410d809124020c1418b8af715861d1c1a5829104fe077c3ffc8150ffe20343fa9292a5b71f5c3fb52d983be098a96bc35924cd439687282b0a5ab12d42d291e091bf168c46f50f5818e43d2969c35b25a31a3c0b452cf86b64802966c5ad06b64912965c6790b3a1d82964c36721f54b1e2ce887ca58b20143f452558dae4952961c6ad23654b062258464a57f16a495ec5bb257713042eb52b990b213c28cfc1e3233d4ade34692b58d06181a959c56525054ac625b91fc8ebb0d3436b875c8183131c06052af8a3e124a060c4f110aa112c40d40b9818202e293fc36524fd02e605c802ca55b15f424152ab8c46484a954c3650b4e1da2953d21b08c14a962258460a54716ec2ea5255869a49543ae52a1901a1f4a94fc64f03d13bc60a58ef0a53b1ab41c4827524db01cc13c48d791ae2b7c936926ea52f0d8c94b529b91aa1de2936d26d11ae4a5494b926aa53307d47e952978b5246e294acadf035a2bca949c2e7033e098a948c62503b14a3e1c185bb073e1ca43c0528d86ae4802945c35724850ba646d82e8a5130314873528783be0ba2942c0c503294a0e26085d8a4b3168492c52818896125293dc06901f1235e1ab920115ee0df446b8a47034606ac5438af3217a16a457683a107020dfc071844b09422ac456886a3092a21443ec81a102de491c57848d786ae235c26083a10bb20cc4939927515da0314543859f24f62bd493fc5a724fb1a4487d527b86ae0e841bf8ad10662024493d856515dd49ee1828357062e496456148d786ae2bcc0d38a87018a065446b83a09d9f234442e85ca91af0d5c1c68331049a091c34680511d9e235a93cc2c324ef01440ec5275826604dc1238069234d49ce34980c9049949c607581a0a21701e4885526f8352291a936c35706c649ae54381a515bd49a63ff87f504c9464e3a387010522464a933c37f24cb0c541cf526386b6490a930c65107c5497e07587470d46125442588510f4a205c3ec88dd24bb0684291877aa4b7112c929525985221e9e1a686d702960acc40488050f4e23340c78761014619d412652578d461de2866c16f07b643340d05255a1ca0aca929c779109a1252928c5bb2465493e0ae8198a49b0c5c048524b8dda1da2924c85909d9491e2dc85610ba949163758768a327464c3bd524387020e82920c5a9240948fe380877691bf16e446f523b8696165c056814b031d48ce2b285a30ba9237e2ae85d48ff31fe4428486590ca237a90dc81f11a1485e31481d4a3fb11442c651ef919e211423251b9818a066a882c05322093c260c58f08a17f0dfc18890bea2df01440e95169862a024289cc37d03421ddc0b586fb05f944d630f81d4a25b16a487950ef80f2445a863c4e50ab6446401f882f245d42de272803f21de0f12857c0eb147d42a630f804703ad3e162148f84a13701c4863507d898e22d2338c67106853fee13487f50ffd3ace03a8fb29cc713ac8dc426f8f4a21d20a6c62b08560f5201cc26f029a07bc01c8ffa83df01cc7594039807207bc731504d90262004159503186b20e6a7e3c8130fca08fa299c62b0a6509be818826f1ff600e40fd8e629ddb014478a42a18d9e0a82763c07722713ac60288629059607626cac85f0a4d29ee02783d094f318ac02a83d694db027c33742ef883e4452137c0391cc63bb4818814d0c9e44b485786b9215242dc89a904d1d8e07ac356826f040e3f1a137cd951b26053432791fb05de07ac137826d068642a401c8e631dda40c4083861f21ba426c15f804d20fa12040ea8eb102620d5c1b2845914f629e43c48a6c9d8f01ec763513580720844731512d8072085473146718ce208a2875c13d05860592299c0552425) (ReplayFast.packedGroup 6 0x1b2464c8d7f0ffa3432451c3390b0e2f2c5f38bd50ffb187c324855326891b262bc858b133616042c38881067a0ccc58f8275264a081c10a82112652121413c802f002e0064195824d046e044c36488a30ffa117c99e8b2b1a311ff611b85810b0e29843fe8cf71a321f842a991070e6e15023fec23703062c5c91388a50ffa4cc2451c1831926349c028845f2646311a364c6c91a4e184c913845f07ea2276451911f07851b2631c83a9046e19a43248b2f191233dc30f8613244e117c303889d13221b243ca4b2f8c920ce42c3886f0aa62cbc30f93458c0e4d0e98e86d2965f16041ec85870a8e322c6298c9b08be14945975329802e006419c858700aa324c9a18c88a64b0cf41998b1f04ea15e42c0858b0b0e22044cd801700320ce49949325076e4704104820517562e5c9a1c6490c3a154c30387330da54c969948b7f046e0cac19e824d13360ccc58f8279264a162c0c18579030e12145cd922708be229458b87fd01e64cc612880fb034a0a32994c32b067a09344cd8333163e09e42c585790092011c2429327265204a4996d33d153d4ca60c3833d06662c7c0798278964713ac1568b22a64b162c0c1857917de2ecc11b8049008a12146978c4d08be4c8a8e0d1c100aa01245c651c19736011c6454bf585e2470258fcbf5163e4c945c69335042a07ac3248c92a64b2c7c5fa9335040e08240f5864917554c8602d9208963f2fd458f8bcb041207c45f38bf717992cd60c3932c963f15e42c5899b00921214195833d049a2fd4990932700924c94645845f163e096459a8c80a64b012410481f1153e117c6938bf7194d4c8664c820903e24c82612c0f918492fd64cd832b067a09342c58185030615e40c3912500a212145fa8d2f17de313422f82372647062c58b5321997e35fc5fbc64903d52fd62bc858b030e061489284851336011c195833d049a2fd45bf81fb179a07ac324821517cd2fd60c3823717ea117c58f8b3501f24d0259acb1f0b020ccc0f586530f0a1a8c59a4bf5973607ec65381eb0c92268610a8d26933f14d417e499b86560cf4126899526460cac19e824d030a16041998579030e4cc4994932713264c9413c8275038200b41d79343267a266c5f7932117ce2fdc3c190fb1342267c3b8875317ea1c945f9499b8306259c05488f50982069c4cd5343a64e060c4b383af17d6325c69580a908b223d46ae81292677081c5d75325a64e06140c393252676362c12c8cbb038200b42fc81eaa6774c940c380f9030a061c9a081c1005a0ebc99d5327a6864c9c5f55329a6624c8c195833d049a162c0c283330af2061c24283af005a070413a933f26824c949a1932917d54d0e1198237192d4d069a0825b04ae32fa9a0c58b0b0215e42c38c0304b2309299fc18701f14cc6991832b067a09342c58185066615e40c38ce517a233a4642933f047212141d7802d038209d464f932504c203e4603532386560cf4126858b030a15e40c3932319ca2f449988c85267e120c24283af005a070464f81f70d72338299fcc85047206140c3899308b6117c66c8cd1075e00b40e085f3193e0f4c217933983ea2e4a998c32b067a09344ca5329979a2f0c5e58257046a4c924cac185030e2652991d32306560cf41268185030e4ca411a8237132a2f2a994d32306560cf412693290b1606142bc81872662121499c8993267a4cbc99a899583ae06fc2f8802c932706140c38993132a00b299ed33d08b6115c5eb533d97be117c68e5339867a0614199818704e64c9499d802d2672264a99dc995267303ac607845f17854cc6195833d049a4ca40c28187224a4cc499bd333086a4cd699a81f1040e2e3a99acc8103f62e32999d333041207f46405333992607c465b533186560cf41268187030a0ebc01685f32652162c2bc83d309064cc410481f10d7232da998c183030e06141d7802d12c64494640933121d212dc4ccc1a713314cc60c38185075e00b48928333262e2ffc12b9324a65f04a4874532386560cf41269329030a061c65d9323005a06fc997532386560cf4126932919764c8c997c1f1192d4cb609480f0a653162c0c28579030e070401683af0be212149948beb265a075c64b532d875e34ac119899508b2357410486b91af54ca62bc858b075e12149948235132a4cb4997820917cd4cbe2bc858b075e121411a8995265a2f5c22b86b917bd4cb61d7845f08b63474995c2090d72349a994c5f1075e4ca411b899508be075c645532983ae2f2a990c32b067a09345f5865717a22fbc360932117a207f45e65325830a061c4c4898700594c860c28187038200b41d78bd7264a4c84993c23517954c960e08185030e08545bf8047005a4c8e2f881d6a6430ec45ed83f3091e263c5e1931f897e43a23cec51d0f3a477a98ec2c503a94c6e3559114a6331a0434586069ecf0d9c2da8f6721f61b7c37b5317838607041395301a1ce012c97b526f844a09e2935c3af076611f2578c59325811bde344867f0c0d1b9e37386f70c0d090610d80e504812bbe87385b506ce066402583d723221a243b648638c8e0faa18dc7a510c50906141837b0d464322066c6270a1a484c066819c847b090418d823c95db069c52d4a9da0ca391c1fa9082948f06b44a848d787de101c70c487d8b5e21f240cca47261a2bcc98b926f2566206243ec6eb1ecd)) (q (ReplayFast.packedGroup 6 0x11fc22c83ef13ea25fc66e843d1726045409b890692ff152466c85810af233d42e885c3140d25ae66e83b119aa0ebc66885810af2161c399872d19da143c678853d09c61474508488180121aec4408cdd067a070411c80090c362f442c58581066615e466c896b19a211fc22c86b519d209d43c189ab0d46282a4b5c1bf190a0cac0c18339106a10c461892130a0633b416a82ad031625aa440c54900120cac0c18581066615e435d8cf50ba233642e1897f074206944f04509830a061c903423980121aec11c8cd10a122e4c4408cdd08162f4466c915908b2199466c8cdd0b0215e467a85d10b862d92364c6c919a9220600b801900121aec66c8881084a33544d08643091233a24d0c61b0672161c2448ce90cd643da440c509172608e466880090d7633642038bd108b245642c083330d6a1cac6748cf50f0633c430ac77116cd142600486bb001208e44408cdd087a33440238c85008a0cac19e824717a233648ac84590c2a07242848cd513370fbc40c450986560ccc19c91c30a121cdc62c82fd19e2333416682e11691223e2fa869a91033344023804518620cac19e824717a2060c2bc85870a92139428886bb19b2456422c84030c2a2c6c5b180a7010a29d23fec6bb001108e602a804900a632145c9823918611b2666c848b180d09c62088818847316042c3820b03ea333464f855310de19248fd8cf118b20b6402d873719ba15042909209237a20e47cd8cd50836223a004c33d065609344cd827119ca2f440048cd100aa01246428b930472083c1058ce10e6e333211cc0491726337402a8c85047216042c3820f041607d46708ccd193e154c4378cf10a82220462c400984e22f44672899b06560cf4126858b0af2161c1db861308be12143648239190a0144618800919ba14442728af880130144618804717260edc01781830af2161c4d087fd078620b441987b90f6607543148ced0a2e13ac58d80a700111ff61f6840d07ea1ff467049a1808e2e4c028832b067229842068ce10e6e26841684a6180a230c40238b93005e0f0c41688330f721ecc08880098102002491e49a188161cc466e48a38c524c72364c5790b160edc242827117a23394195833d049a1b223fed11b19a91b2622f8a9e8c2b060c58b8045031630c2138c99b06560cf4126827117d618545d78047264e1b223eec11b08b22982364c0451896060c591461584e20cac19e824d0c2a08546bd4615840e325c30f81fb0422075465d8d090c92116e18991fa84e3266c195833d049a162c2bc86c90ffa268411b88a304e20124022848508b6021430a91c10fba347499e811b14c11f7621d82091a4d185611b845f14c22c84080811b17f24cbc61f445b8af20124022858b090a268411b845b08be2c846218b2d1f6630ea22dc049046e4704995932c84e30cac19e824d13361b243fe89a108b609c422f91c10d722c92138c7fd0d92266c195833d049a26844518b1f1f662e7c5d38237005e061c59691c11736014c5c286150fba1ee45988b8104e203ca598c095020202ca596c58b0af20edc1f8848516512c7e4cd86c90ffa0cac19e824d1342116c2c58579165a0edc22f8485163d2cb68e08b9b085a2c961048baa963f266c36487fd06560cf412689a108b608dc58f8b81020204b45304b1f83062c5c0c380f3097a069c598445b846e0cac19e824d0b1615e42418ba308b6046c58f48a38ffa0cac19e824d13361b244d082370b1615e445183b708be12140c18b1706560ccc0d283a11649228e195833d049a266c36487fd1146268411b818323822e6c0298b85022e062c1388a548c2b185411b81cb040a08241568b9717561ccc5db4271838e04b499f82712669228e4d082370306012402288a3186e2c8e0c58a7c914715e42c58049090a0114023823708be2c8461688a3187e046c5308085165207c41f78c2f1876193c98d81ea9147117c2bc858b090a0cac19c84391f662ca461d83f3188e1cc416a88a29643060c99149a18b1615e45bf8049008e01142429327179608245f389a10d724cf43988bc717ae15e42c38be30a22139459649a1978e2f2c5eb832b0af20ce42c38bf305aa145c59147fd8ffa1b2410a8be70c862f9c195833d049a07ec1038211179a2f2c5ea91fb0c3e0c4c0ea4991a67e09c40fd8bcc8ffb1b244cd832b067a09343fe8b211342264410a8c1d267e09c4599c1fb196d264610a89911a4e0154597c2071925264608983f5132126864d082151a852686089858b0af2193488a83ed082e12144d0931f046e303c22f84bf14c12686089899113412c863fe8b2108b608546ac4b218b1615e42418113046e01f4195833d049a2c7e09b8a608ffb081c3fe48a38af2162c242832b0306161c3b68517163e2c8458b8b33165a1b5c0a58c4e8ffb1ff403e9335046e266c195833d049a162c0c285790b0e061c89280510c3e121410888a3263a145c0fd8ca7185e330c22f84eb16592c7e35c933c914707ec65147fd84221b24321823713360cac19e824d03d6228c35387fc9323117c7d048a386560cf412685810b0e3224437855318a6326c39b8c910a8222062908aa28ffb0064195833900a2187c89a91750ffa1b8c16847fd8672161c2a993428d93266c00b801906560cf4126858b0b020ccc2bc83390b0e220458f8275264a081c10a82111146) (ReplayFast.packedGroup 6 0x29614680a50912122c35a858b067a160419985790b0e061c13a8c24814b061c0c29125006219240f591fb10de094416c86b509c212240528c7716fa025a270c4891a5d0a3602f803103f6328c14687b71662302c0f784891a1905260188239110e0024530802f0132186c115823302921eb43d590f922b6138427486b5030e0614892899500a217742448cfb1a3230ec98e8e631a9d177669780a51a1a398c98e8d9689d3162c2c085790b0e323c644805f266a21bc2a98c5310fe326a270c21104710a4e35a8c98829308e44438a61005e02640a4805f00ba016c6558c6510de06361088cfa829308e4018888716ca0202052cc991a1a3bb462640998b1606140c18579030e2f9c5d58d591a8600c45b283fb0752017c04c818d0466324c0df912508fe11046938b1913e227d4052802d00a2311c0a4828d8f5a02020a4d0f90f2e05241e0418d97ce2eac6ac8d4316ca026402f83fb0062162c0c281830af2061c1038c93037e449423f84411a4e2c6459489f5005a01440e68c47169a052c040916b078102660c2818708b234fc693402f94c208e40c2818716662eac69f823914c2221c5998d5917562d940c38185076229d40e0802d005e19546938407040e324c0288c47013231c40c682d91159063602d813b01021eac3e08f5681331f84668409780b604ec04087ad0f561ebc87c87b70ff60f0c1e080b3016a0a342ee85df09d213840a58099012e06341b7829311692d1e36f86d29667199488d4a7594ea2e3c4438ba316fe2ccc3238009076208e42c5833d030a0ccc2bc8587030e07e499a8b97037e4494776873708fe2e6c5c28511174e11642728bc704ea2ecc12c8b46978f186c19c85870cd6181c399872d0da529d659988870472162c0c285790b0e061c5b281fb04224cd45e68caf19464494776873708fe329c2888c2f19661164272813714e92ede35a8bee969332bc6538c8108b208cc5944b3394c208e45998baa910f08e453087fd17562edc19e8bf30666221c5e3827903f61ed465b4887847216042c3841f03f608445a48cb71a0a19543f08886976f29843fe8bab04722fcc19e81850666061c6a18cc304f22edc69fd125165d2ede6a18bab1a4e0fd45db4cd184223412661ca610ffa2fcc6bf8187091e03e460e4b6788562d9a627c031006e2f5a5fcc207042232225f9c6b700112f565ea83ff07ea34825eacd19081634fa01ac03500622f2a5a4c1fb042232dc2a98d0494c300245ea86b714c208e40c2818717e644945a48b6297e72fcc20684131a392fce5d1840517352f5611c821517aa2d8c11c4bd594c20fb411c833d030a0ccc0c3912516922e6c1f98b9f178e09e40fe87b5171d2f1e19e8333030e03e48898f9296cf140c1e74a61847208545304b658242044c5ef4a6194c208e419e858106662e9c5b28bb316ce0ec45e38bb7083e2e0413c8bbf0f06096c5a28771236e2eea5e3cb6517662e8c2468b81026e43a25b3cb6517662e7c2478b8116ce2ede98f881896cf2e7c5d9848917452d960048b7f16ca2e6c5308ba716ce1adc5d14b678c1e448487c88950cb218b4318863317762e7c29a83ea96cb08e40c2818716c9298611c8185030e29845a48b9b16cb44945b1c20917192d2610a823894c3298411c4b2380be0f72530c21514c12c7e0c2818300a20582530c2130c1e2dfc5cb803b041207f45c68b8f14c2209c8b08b851d622eda530c553177618c4418445b8cd645d211cc23919c2116c6668a610472338422d8ccd164606fc58f4b238472338422d8ccd06560ccc1cd8185030e2c5c0168047163f08346424b17830620f648f81a5126d116e22d823919c2061441e817902ee0bc417a8c9f162e161c2a485810a7a0ec40c28187005a06fc58f483d88b606140c3883d165a0ebc591802d0382327a596c549030a15e42c3818719a22c94618851109ca251c4a1802c964b06140c185790b0e0584908815e964708e46708185030e449458fc1f719092c6e31189a0907b116c11c8ce117a220f464f8b1783ee080c6428047172520f641e8cd50caa15242c085870aa6221e2a083ea9103083c642483d805e31642a48ce1030616042c383d90c660ff428f8c0100ca14fc41b883d21f21ecc4408b93110e2a340408443079202a457d48818092011466888271861116e11c8ce117a2337422d888119aa18cc58b8b930092011c6688c8507e608340fb8a0b199a327c66c87e322422fd4678882918b2456c032852507b92c5e10b84010406333464f855319e2017c017811117ea3164030c06110fd220622d802f19ba08e46708bd1162e22045c94b1788b6337411c8ce1008e109c64281f7221e327a440c185030e083c10b8203190a333464f912511021954668840d05de3364890811523e925fe0e682469103017c02e805b19aa327c3f08c5888b706140c3897f005a17c466e8881047233840048a0719a2061c0c2897f005a0ec466a83f314162e4c2848217041e080c6668c85193e116c0ec497f847225fc6704a61842e2e4a505c4391031281e311842b134311cc1e94881847233840c28187110200b44bfc1bf038225e664281f7193d220666c823919c22f442c581830af20ebc668847f08b225e4890882d10a611642028119034e12b211ccbd10b1606142bc81870472220401683af0762334466a87fd19b2)))) (q (q (q (ReplayFast.packedGroup 6 0x2e5c3ee8bb304ea096439684e08fbb007c0108643178d1ebe0178293170201cc5c78b9303fa2eaa270cb89171e2e7c2c083330672161c5dd83030a8e14941728b3c85df0f9c239824c8527037c5bf8b93012e00bc008833d03060ccc096829300ee2e3c139825714ae4cd40fe81f903162eac5cb8f1517090a4e0cf8b88851b1c4429e4097805e025c5e8811101fe2e4c0348c06812f047408b810b16fe01a45e1402f801200bc03080970473188c024842f1341025e01787af008a011c146809700c208e41048bcb185a0a4c195833d005e011c1238239022e062c40c80850fb90a4e999829304121384204865505de32423eec2390656060c1998a5505120e8452d47af805e021c030802f0f2f12fc04645dd97ae33dc0c582c3186d1386104829307e63232146c02f09c213a414644e1812e08e40df81c126650a3603080090d6e025c017823900120a342ee833d066609e427045dd80c24cbc01744e1812e35fc030802f166a1ed460e848f1a850a366bf8d27067a061419985790b0e061c65b827504b24ccc0fc8625008e0764682802d07460b0c6c18517188e13ac4d840978ffa01860048097051a018435a8d5880c300bc030828d012e193c11c800923f61384312804703b2084c1898cfe89c30a342708238851b1ebc03080970d3a00bc0e084e903ba177468c848b051917760c3818500c207043cb802d0472025c0f785dd0236162c2bc802f09d211fc22c8133120d1e5e3d782390f2e0184017809703de011c1048bff091632323d7c2390f2e0024030802f038213a404b86b503de17740c28187076200b402380450f5e448441687b904122ffc9158c2c8f5f011c1494797801201842c58579005e0704274847f012e1ad40f782390bba0cf40c2832b030e349c22c8797076200b40238045048e324c623823316411e5e60e85df8916350a2eec0970012177435a8be68bbb08e4030809703de2f0c01781c1030a061c2ee8047005a0ec42458bda8bbb08245e544e1841207b204bc0970d890a4e6938209191502960238994812f00bc03081c109d208e419e8333030e19240f591fb04f2029407985df052608ac85480970bba13844cd8bdf046607b2270c4e117ad17760c285810af2061c042843d005a174c14485dc85270cf419980610c9200bc0f5827923f607040c2818701e60a4c042802d0bbe2c5a2eec5dd034e27922efc32b066649922eec183130206b44b84293830e0cf419980610c9207ac13c80f30656060c1d09275153609460d28a7c829327940d38970814b10a4444406184a2018204cc41d1d65025e2c585810af2161c5ed8233191d018604b823900120a4c11c809906660cf413980610656025c123802f030602942fd898712d208cc0568c8d135647548ac40a58472018404b802f09d205241f693330b1616042bc858722360292274c185030e0ebc024802c829308e404c833d00c20cac04b8247005e162c2c085790b0e11fc9998149085202960528caa82934ccc2c585810af2161c88d8b49014b07c46474099812e13a411c406180c2094404c8333067a0944139858b02920cac04b824700c200bc11c80090af217742ef847f014a11643d7879704662ca404287dc8f5f1ebc4c945df86660cf413985dd030a061c024802d0526177a3d7c2330f2f122c5ff45dfa66e269a2eec185030e0fbc0528049005a177435a9341130e08cc46245dd86560ce41f683f907ee4aac6498d6f0a0614141198d83188e0b54156898a89d32f340f88bca82930524128c33d012e002411c8333267e094413a44e18466322a0a4c33d012e00242c58579075e11fc0308239066609cc04c814905274d04128c6b5266505264d78459014b122c607409989162f0a04bc061030e0614892858b0af211fc0df802f008e00b404c82390012025c5eb8bcd07de2064052843d03fa2f9a052c5810af22f8c2e985c512a9025e0c38185037e011c01691250c4a025c6538047030615e42c380a5074634cc0ec82c3186e145c0c5897b03fa139c69387371a4102960fc8cf681330ec45ed8d19012f11644a04061995e2f7c0178239030a060c2bc8587030e07f40f881f91ab207b467f81bf224a011c77683a3005a347461f8d650a2e13ac0c5897a806b0fcc40c402f867a0ccc0c38887005e025c69d84e11ac200d413a80f9091e305a01ac887012e2e8c0178d3b006a08e45b28a610132017c0c28187040e08440f68cff224a21bc2a98d1d18d235a41fa8060812f13a404b823914c2221c017809900120524052845917b60944149414989d208e44438a61005e0264004858b030a16042bc8587030e449435a81490912081c64c429385262f6a01ac185030e00d48928c4e812f025c274c02f173e13842448bb289c308e40048a61110e00bc35a8098812f08e4017858b030a16042bc8587030e025c1fd84071a3244940a4c207191d025e11c888714c200bc04c809702922f6a149c48917dd09462458991178505260048489176d029668c86b509c1025e11c82070472221c530802f013200242c585810af2161c04b8c8f09120a4a04bc1490472221c5b28a61005e02640528187030a449468c8b7b006207ec1088cab19f619240f591fb10de3bb412882d918ca025c61d428d9a5e0a3460740a5910e052411c8b6514c200bc04c800904220292146c1ef194d) (ReplayFast.packedGroup 6 0x13a40e087fc911305ac2c0858700d201b403780970fba1cb42a3819112d207c46578889180525a666c8889180d025e99980968ffb10d499b809792f2338202ec00f0c4a075c122802f00d20ccc19e806d04e6025c4b487fd0fba01749a08083147d1ff64b4802f00d20ccc19e806d04e6025c3fe89a7010642ba4d3d16d005d25a6017806900de1b2202ec33d065649d4047400f8472269c095802f010601b4037805d0c4a0764161800e80bb1aec999881919c2327c4d583f313c9003e4d3812b005e01bc0368083025208e418285790b0e18941d181d90a2e003c39b8819033e25a2007c333067a09cc017805902d6060c2c085870a7e264c0dc800f1886337460d8be304ae062c53f400f854601746098d1918762f6c04a800e80bb017461b85dd87e2206202ec51f030601742ee8a8c934f08e40b585810af2161c047808707da10e421d842300b201a4036853f164a14444c989a70c4a075c1228a471a4e311c6a1805d1add291e0dc863503fa301c5e88cdd19aa3bdc61849a78b0e15e4288858102d614fc4d389ab13ca017464881f71add27966a181f7191926ae64581f71a4d269e62381f71859264e2c385790a2216040b5853f196632ac6538c2f00bb147c2728b02801301746ae89930012325c4d38baf087635ec1048ce4934f00245238c968013269c008804d0011269e4f28eb113260fb44d38d7b00ba357421b8d730842351c21d8baf00be279462589ab1a561394392879d0071279602e8d5d1326269c6bd843b175e10846a389ab1a5610dc6b9861f07da0cac19c8d8f23ca20a48ad8f9b1b2627940ec872d05a127964c9805d1aba10dc4d585870af2143c58f49a79356264c02e8d5d0af2161c4d38baf087227942878b1f00ba35744c989a7175e10e46b989e5135634ac2118d470c66183c0df83ed030a0cac19c8187189600fc917882922b6300463a806b005a17c40ec82d114af0c4c0bb49e5932601746ae89a7175e108c6a384391ae626ac695860f07da0e8c6848eb1189642dc100851d0a3e32ec6c9889918e926ae02e8d5d132610bc5d7842d1af6269e10a8ce49327264c00889a71a5620644f28cbb14ae308403a80691355295e4f28cbb1032269c69589930022067c63a806b00f226ae5d78d4708020ffc6bd8d7323ba26ac41a861d14ad296e39b82d093cb20644d38d2b1326004402e8d5d00f601b46a38baf080235ec856833d0656339412682070f7a325a4d3c81913ca2ebc1fa8d47132600840088a5b134d27964c9806900d630840cf8c749327264c00449958c4e2d9a4c9c9931af601746ae833d030a0cac0c18187132a04ac5d78819081a34ac892804f08ea29d24cac9931af601746ae89e51a5626540218baf13e3103440c4995932635ec4f88d47076206140c38a5b005a265465d49f1932635ec4f8881893cb013c4f249f180ba357420083f3175e34ac02189e588ea461a4c9c00900ba35744c98baf223a42b469589a11a8d26ae0fa8c9693430fd440c49938012162e0958043011501764f88c211356162c02e8beb009e264c20e806f1341264e4f8899300ba2fac24d833d0656092409a89e494b706140c381c100f600b22c5c9f1184226ac4c9849b0af2162c23e89f100ba2fac52d8135067a0cac0c18187008629d612480da94b7126c2bc858b08fa264c64b805d17d6461c0218baf03ea083c1058cbb1af626bc68449f199ca264c64b805d17d6126c19e832b04922794092933a93cb162c0c18579030e0364069804f08f9264e02e8beb0936162c0c28579030e01344c98cbb13ca449423e918719ca27c409281fb175d27c602e8beb030e01340c289e5037e00b41d889f093cb296c6a389e519ca01a45d7899303f632ea52dc06f175e264c4d34a5786560ce439b82d103b1264e4c9807300f627c64d58c20932701745f5804d037e06140c3802d0762351c4c989e5891630824c9c05d17d6061c0268185037e00b41d88d4703de12246c5405d81462794610899300ba296a4c9ca5713e22ebc24d858b0af2028c24183ed080e0f9c695405d93e22ebc02e81dd006204544f28c2103fe264c6848a7500ea01c46a38c7501021eac8ad887f0e5a364a53aca571dda312c30f89f1175e00c408a8185030e44946958459031602043d690f90f6e398c05a8d8f04564c72530c5670889295e4f28c210146295c52dccbb00e600ba52bcc9713e207d45d74a47840e33924f8c9e51842028c034800893cb06140c389e5175e27c465d848d0916362c6a383b10c9a01bc88a84291af6291c0168995837e2652523c047132927c64f28baf014601b400449e58146269c017807b135526be43786490b02161c03d8553222a0fac21285409357122c6a349a7997607ec67249a18a1244524cac1f7192d264e65d82031af5264600880f8931745441e149878b420d4c3af497b99ea07ec665497199d207ec65f4969805e301c60e8969042a0a4a4b4c23900de303c1f98c12918b06140c38819010a00b445aca4712651ed603d87b4911312342458d4a910f154c2a047fd983a07f460145df983a177c6ac47fb8ff6327c10a8cb68ff707ec1018ce08f5f2d145ac8285193e077c5a944e18422328a149c02f00222e4c1498b8100e61ebc195833d09c209343de933489c31ebc0178293170201d40398071171e2e4c19e833303f2)) (q (ReplayFast.packedGroup 6 0x1d345d9426384c60c841734bbb86162b625dbc6ed1f7d2ece14a8fab070a1d3c59046818d021e4a5d7c0fd1c412eae34887fa82a71a4c125414f82a6000c0a74ba3843e0e24356878516b2194c8714b9f861627225cdc5712559073e1ae81cf0de20b3a5cbc06901152e4e25283db09250a5e0c28297219d2e3e131832105d92e36963921b16512e2676c92e91f952e162588eb496ff1b2c0524b7d80ee07aa2dbc5b70b1905560aa815900592c6e1c382950cca2d9c8d9871316361c8435286a905f60bf419c9175005605e2594c59d0cf22ca25bdc33706520cf45b14b7782de2c2a14cc2990da5029605289aa96db0b3c168805103ad2d9e14c86e322792c9614b802c96371bc439d46638cc61b1a38fc28304360d442ce867901562c6c3f6881f16491c6e38f871a96cb2ccc008804907d611125acc27516b209e25b1d0db1f460d0a5acc07323f52d4e33286be969b19943624b49839e092a5a2c04f07ad2cd60ef8fd89667111c8b8843e965f01b40f342b985720d0a596c6b10c0d1c6e38d8606965302ac592c4a125812c6e33c8b1a90ff0d7c43f40d186ba0574068819c9643181c58f81e505f52c7e38687170c0d2c6e055823e96330d7c0cc4b178d4e1aac3034af186ea4332364c4150d911f7e20587de94eb10248b940bd802602f2066c6270199291e317921e944b127c578406580ca440201fc03f245d27961bb923e8ff70d843fd466780de199a3aec5990eb926be20591e4935700fc73149a786a24b2a4c9c363237121fe2d7924e857b019443f413f857a04fa4c0c0551f6925ee1ad92ee92f310d4893489180f622424b8c0551f0d25ae1f38faf048d25a60cd930101ad23161be877691671c3438b9318911316ec1c387809103169425a85d0819b0f3c2d980cc8ffb1c4c17e452b8a9614aa3fdc6ed0ecd1f7619883250d2609323d7c0530a164aaa3d0c5b303351a6634c81688f0b0e24356877e88f31c3c8f8446d88da11e42c6445b8c42116a09fc13f05411b26307883123c9199e211858a8c3710d476245df897247da2e9cdb703e236d22e1cebd1da207d46dc45878ac61d022c0c011222913861fc8818867300848bd4293834e2a12122c417163506de23983e6831b0024007c18d001e1fec0db8149005e01ec0c6800f036e052401787fb00e6091410a8c1d1a86123c2458d7f0d6e3562122c18d001e1fec0db8149005e01cc66a8c07091e122c67486b719b106de0db888119c106de10a8b2e801f0634007829317262eac0a48b62831b1ad40db8149001e0a4c122818d19d20844686418d801e06dc0a48293048a00bc270807b031a01cc2478338831b063466a43399816084460342458e5a0ce40db8149005e004430d81d9001e0a4c1228cf1042207ec6898cc70fba192418985d28673003c0db8149052600bc03b807900e213843ee89710672123c66a81fb19550ce660381fb18050cce189817a848b091419c83330c920c0c2c086430f0a06dc30d8149005e00440ec800f0526192427082c51dda190c4b8833d066609d432385790b0e1cdc32f83170a264aac4bd8bd50ee21eba122c1b7029200bc00887bd0c36076401081bf0672161c2e182c50489174e19e833300e609e40f445c38c3606dc0a4802f00220764010800f052606fc19e83330672161c17e84e100e607a413c866b0c0e1b8c36944e18b86138464f45c383f607fc66642458da64ad20a4c04d029106de0078245036e2e4c5c68205172e21bc0078205172e2efc5c48581066615e42c387370e5a15045d38bbb0f02148435d86b5174617445d985c30ee22dda0dbc00f048a16042c381b7190a2fe44378c530e6e1cb42a08c91193614846488c9d0b0215e435d866503da174420885c316d906de1058207199a177c0db833d066647b49368552836f0ccc2c085df0f0633d4674886f18b206dc32481c10c360ce42c38cf1135e1ccc31b877119aa151c67686d30752149436586190ba5177e32481c1178e1cdc4b545d3a36a28943338606848b4cd464f9339190903fe07f8b7e825f03e409741878e6a1da2052c7a11165025e08281111785003e0078097014a01a40c38c5d033e302a0c3c0a5012e01b403485d3033e300c0fc8c068293189412281d6814b0ccc007832b073616042bc802f0086023404383ed0256177c0c188c5029206940d68980812f0ccc007832b073606140c3806b005e010c05286c9012e070458b802c8d9301ac0178043030a05e40bb808d0e321b222e9cc5503f23162284c3fd1031003e007850900d201b4037806b18aa31645fd8c6503fa1ff2284c00f030a00bc021808d010e142409580a5111210d421e8b250ba605e40bb82f50d91174e2c385790a2216042e98c6918c231b461585c52299222604b8ec718a631641048c70814b091405247fd98e21f742478c768d9316042c38429087a14f2274d18909d1177e2b485d2801f003c0088043005d13a68aa8a3a80c3060c02ec5db22fd003e02e800f09d20184034806d00de025c2ef873702d616042c3853f164a264c0f881908bbf1f74037806912d10186274805d001e05ac2c08587011a021c03081250bbe025c214843d0a7e2c944c9819103e22cb466e45df8a1205ac19e81850b020ccc2c381870382154c0f5802d04f20ec42a381910d92082435a85de89d301740078889011a) (ReplayFast.packedGroup 6 0x1c644564fd389c647327e3d07320ea1d4c8384fc19ca6396c3a98e569f6b168c287857b0ba93eae2d1855d21893e8e1c4877e9f4307240f64f8b8c8e0f8a342c6850f253e1e3ae86d725712fde0398bf69bfb0df40d04cfb9bfa1034200900e97b70c4c5ed4b1b86262c6a05ec18301791bbe1b28cfa89ab0dd4377433d86f6495a14fc29f09a90cae19e818d0cea0cac12647a78b321e9a7b2c37723253d5e1be925e9e2b01c48ce4eeb841207c47f6491f834e247a769c7190a79350e71384051ca134fe69f8ed31dd6096476e4d3f9a8634fc7e84ef78036004406d4a118a9e15445084edb9c1a07d47e74ed9a02238341fa901a9b4f189c1eb410f8a060b42080c0fd020e04040878da69da3048408d8d989d8b01e41f44e658caa181a5a2c47b1689398e10781f51fd937f680a83f5203d37767138ddd1ca1360e6c18e5103fa37f2708ce111c120fcc70540d78046005406b4e1583e2081c6fd4deb837e37aa3b6c5b50ed937ce5e582b919c62e545efc20319412ebe5ef8bae9ae717046b94d4b881a418a5efcbdf042208546834bf997f2352a6dccdb920de0fd48474deb838609226eec3f31c6d36e6200840d20ad365e2ca85911431364e312869a9b1f14cc2404d8b87ce0f3c7ba862705a5360e0fd82151fdd35be6b783d09aff18749094d7b95c6152c5724d738bb6069c51d4d6f86be0564027819497f32fe46b781fd042637d26b7cbf91bfe07e470f4d698b6211f26b2cd651bfa07c46f44d65840e07ec7b14d6187a6005c30340c3818600b26aec5f30c021a6a447c5eb111d3566840909f08023912149c1ad0525353e31183ce968b188c5a24c0f80de0afe023808a85730afc15c420b841635646a781f7041e303a6acc20b042e08046074d4f9bc2080c7ae420b9a9e35640f9820b181d35667ed81f51c3d353e7c58f6503fe37aa6a5cd4b1f963f4c10b8df29a97352c70882011c0d352e10181ff200d2bb60d581ad15d92d6e2ca859316b52c9686d8b250685351e03781349a87096c12b8ff29a7f098481447a1818e1e8269dc5c1231606b45224d338cf20d448f74d2f8b5e264a377c16f03411b8637086ee991716b46454d2784fe349a695c24d00a24a42693c21b04c934864c08ad1235e1202372c5ad0dca1da268ed0df0ebd34668d7916f0329344e1ac92009a1b2ddc56c4cab8b5e066a078ccab01e2181a338c07102f10a6e011829b0ce11dd63ba8ee29a13004c00880f2979b31945e64d05808e021a078c339004e03c267fc1c50052007c0bc830299f71a5c64dc6e90ecd310e0728c9a91b70ddc3808c4311b64a1a67bc34b1f8d33d62d6850e99e3131c40b4ced8c421be2175c16f05d533a6148830906f61c040b7928725420682672c1f71c8d33861bb8c4299bb485c568876699b3028c8734cd5803a0592668c35b24cd33361308fd899970d243af4cc78df61ce2661c70b0e2a4ada129c25305cd32fe328915e945b17ac5164c2b84360a0c6154cbb84360d2c3cd4c9b8d46326a65bc34d0ec117f62fb85fc996716fc2c64cafa5ee4c040b242a78fce1e6c153823a8d330d9434c4c4b804a007c6254cab804a007c0784c998e223262653c69118c21d9a651c29d05f5327e14882b089ab13543694c9d86ee4b7c17642b58daa0ad2516c5ed0d65289e5168a2698ef16b4922432186420a3c63b4c9b8896128424a4c998abe473a64bc3570741324e3478764902b4b8c40a46958b621a52648c21903ba09ca34ac695114f1ba43b241698b6205a43b486850d2a229a647c6470c0d323619382fc99171bac3b24c8986fe1c4c8604c8183ba037c1394c7785f6077413242eb86ee1c0417589e484d718941354c7584920134638c61f03b131b614e831f8dc2133a135c04703b1099e135831f04cd31a602a8fc08f931f2440282ae98cb005400e80868ddf1bbc3034c61849a0924243c04d090d2cb6012801701a91abe3578b2c847f0d1c11f4c5d84f209d4039918098b3006c00880d6988f311c02382cc97772eec5734c5597721d4c5d84c5389163b8a59dc789167507460ac81d105a5313e3c48b8c945b27843c48a2c989b078c8cf807104ed312e0799316988f0b3461681d698871c043bd4c3f852a1bc43718b20986f1d3c8f44c3184f209cc617c64f23f5300e1b0924a97d716ac891410398063efa07ec10317d603f40848e8689a7134c2c6415d8de616bc0ae4ab1870e2ac2616c2cd0c520b42615c37b01ca1a8c250844b25c105760ae8c1a984b1f5c1914c21859e18945b64c1d808a058260dc55f2189305e1bd80e525e5304e1068fd2981f37d46ee820d1bfd302e354877e8d031a943404c078b0a15dc2884c03858e4bda5e5cbcb1ef24a647084bcb9796080c1078f5a97ff38547ec81f51f052f2e6ef81f71be507361ae81cd17952fee34886be97f3084410a81fb1fb50a66268870b0dc60a625f9c3f31c69032e1ae8159019606525f7c043010d2fae6dc8e65022a3b6a5efcbaf1732084c5d64baf972a333c10b8ce2820736e46d081031c190b6e035817684bb0b6c12e40d18b5e03423bacbaf1d210aee15d834284bb0dcc16f825d0ee92f6e14a871305f52f36035817c9797010c1234bc7a53e4bb43bf4bc380da47ea5dfc4e3207d1b6e3518bbe83cf4bb436d81e700ee150a5dfc0e504d52ece14a81cf1f56))) (q (q (ReplayFast.packedGroup 6 0x267e456899f11211dd66c28d291b0e3124365877498a71d3c3a683b11cc919de33b80051119043e2998505021d03062cb80c080a301448754c1b87e626aa5f3c60f081a47aa503c055067e0cb45034bc98e9e0cfc19a874b0c9a3acc13986b2940f0534503824c80671d3c3a683b1191d00c6018803317912f96087853297c7117c1e145358a6a1c8a5ecc401081a346a5ebcd7108022ea252ec2e50a4a29725e8cd3907ea2f025dfcbbd1aa60fd469b4b9f972232b41fa8ca894df29bc5d48d4107ea3492537ca6f173a0ffc68d4a6f87e2102c5d04a5d84b22cf21d2caed074a29bc0d28a5c91530a4c4544ac38a6e43ba53bca7707f2101468d4a779a7a0fcc68f4a7387aa0932538c427103129ae65880671a79298e211881894bf1d3c3a681bf075e18ac30349e18c6618d465649959a8a34a41fa8bac9317183c3068d348a5f115c309898b0959041e1ad8768811712ec25a84c10d720364083808b011e36aa045c107098212d406c86b70976022c4f0852f132a36647598da507e6368c1f382091b3926566d68db114be36941f983fd1b4636a41f385cf132a36746d78765046a042c5314a5fa3a207f46cf49e193c212ec26084b501b2041c045852f21a2297c1f3820903fa39ba52fca5f07e607f473d4a5f83fa39f24f0c4bb21a2130425a80d9020e022c40c8a5f07e6278252fc2bf041239d215fc06d057d27868fb804700920824739408b898212d425d808b1b4114be25d88188117022c40c44f9a3b23002045d0d11d0a2f445e983f307fa3a0c74480490b9a173c04583d1003613e4337858c820f130425a80d90d72041c2978e8b040639e2297c4bb096a130435b86b901b214bc40c840113c114be26084b501b21ae435b84bb14be29ac3268fb307c6006c00885b90cde29cc5f48be70a5e3aa42058a711d2d14be2e7852e94e7103420a8a730b9e15741e88bd917ae14ba539c5b91d2a2f945f18a7187a20f4c28586278c4e3eaa535ce9b14ee105474c4a5f820e130425a80d90d721adc25d811d14be29c4561867914e625ec1448a6a95873aac0fe8e7e820f130425a80d90d721adc25d91d1020d29de74e8ea1098212d425d85cf023a20642068e9307ce265473a8e9f0eca08d4531c75314c527867558eaf07ea0ffc74b8ea9132a0f9c2e78ead1cee1d943a98235023a298a083c1ef13c23abc7558e691d163a6c0838207042239dc74783e711463a5c75683f50ea6489453949e1842a3a1444ec40110311ec618b917c8f5b0d640ca47ab8a3a18f438347758556029233ec4b90d261b0a2f3c3610b4e492a2abc3830f01121e16284868a773da428f85e30aae1b748c1886a88df01ac90e4245848a11bc72144ff8a764982237d0610816424a122c2451cb60fd483a424587e20ffc7194237818e1202059cb9f13c102560f98fd880831984396872b2096010404a83ed01660f4c11b8e210c3641141fb90490d7212e48288b97218108de1ff90451d8240340fd8fdc8167412c00880491c4210441ff9049223a411204ac72d00820254710861b208a10d44bc8049011a01a4771808f0972122c82440958e5a179c79d805b01663a4401880950102044c80640958e561cb482585e71e760254822851f00821c9482986610f561ec48ad91190bc230042ab8fdd0c7219f4828842d209207bc62940b38e5a02548228041215a4124629872d008242b4824872b2096179c79d8095208a147c39290530cc2199433e866710d2456c2f080651fba18e40f79050812b1cb402086450836025405990ad209204247c98ee2816701f47488775022a2cac82440958e5a010439285e71e76106c44e8a7708a6016c330846f209242c41228b2b1d22413c7718031012a02043d687b7016608dc806446f8c8a1c9439686610082106c44e8a7709362b0c9098d151a2e13fc2378c1b0a1513fe020866108361c94396889d2426191453b8ac309fe16ac68a8d17177e11b460dc53b07c52efe33086450906498488d844d0e160ce2561c89d242616ac60d83e2913b414c029805505a63c0c7c782ad158519f626c84e72426014c78145e78e5a22647ee872d03f64032020c72d00823884806811d0bcd199e28f85568bcf1cb4806903f0e56412c3929053008238844d788330f6600dc81481fb1fba020402d88991e750106396900d0e5a1cac82586672092171402045e18c8245e2020c7250e5a1cac8258bbf20a640fc30b90290cce41240208e9108b20efc4168853023612b2020c72d0cce41248148725207e1cac82580430bc2413c82981491f1e01042e28fd28bc31cb4333904920521c94829903f0c2e1cac8258bbf08ae0efc416882f114222bc44e867d0bce1b7415185e118e23e3a2f0c7250e5a1cac8258bbf20a640fc30b90290cce412422b83bf105a228444e867d0bc220a48ad864503e23f7444c8bc31e761c640328f84913b08ac11a90a91f1d199e814872d0e4a414c81f861708761aec35c904f20a22274748812b0ccd227622f803b113a489a333c0430cce2e5c82290c1891e3b8a814c72d207e1cac825864507da40a2839c3db1c6d072e02081ca9f0b3e148224bbf977e414a814c3f10816388445590449c33168c2874df99c2e0fc470c4df79bf20fc46fb4de39bc60fc46f24f9587ea3e52655c35919553fce2d5850e83d701b40f54fed9122) (ReplayFast.packedGroup 6 0x14611c8051077e053c6c38475177a08546794503835629421dfc72f04710bbe21c8145011d08e60a783d91ae218cc6b8823905de1eec5d442ef9a4a00c42bb8585008e0e8c2878d7705de311490e82c319a90bbe3078676847334946b8860f006215dc2c284bf08860e8c2878d7702fa19dc622417d808e0b0c632816480a3053c1ec8503029a01446b882ef088501460a685030c7a053c1d480310e6a10e45cc817d175a2ee43078659112a224c87c915b18360af45c38b8b24f2014426c83be82fb140c0a68b99097612fc31e814f006205f493c86090472282c44a889321f2456c8f582bd09b2014410a8c5a84730b0c8b787350c7a1bec1ec80310afe0cd42c28d850d9628e42a38c73057a149441c887b0e0e325c69d8b7682fb140c0a68b990e6a18f40a78031173e361462486170d9626ac2758829105e456c45782bd164631cc28d80a50db2362415187531afa189411c81d91972005400882f102f92e7e39a863d0c1e282c44a90f9006208545cf89ab19dd2e7e10a8c329733053c694843914b72e7410a8cd29473159c0284a0b806219624f5cbb9170e19de41889aa877f00c42f586251d8e0efc5dc820319890efe30786cb0cb2225487c918317ce0f141df86d90cee2ec23dfd1d905791eee10a8cde8a07053c2818d710b13340c1098cde8a07053c23ecbaf08eb00c450543e199f2084c66942ef808e3494307863d006215dc2c283a30a1e35dc32c8895112643e48ad8c1b057a31148758c6e8473338c018882922b60af40fd8c73175a011c21c91c4829f19940a6c0311031051619f832d07c102d632f8606806308e41f680b507ce053c018814d0cb605120a6c14d07f60fd468f414d974a0fbc5ce414584720fb405a83e7029e051453780310c3e2f4439b8731037e1d343a78607065a0cd43a486bb073a05345ca8b9918aa0e4c4f5414f84720fb405a83e7028a00c430f8a6f0e562efc3a7874d0e921d2c0df8ba11a36101c69e86b91a9a35543b8814f0c92181c39886bb147235443a98d48829f08e41f680b507ce05145d08b9f03f6335a05ac031029e297c322864918d20fb42998239028a15fc19a833b0b0a02d4776883505f614f41778475177a0ffc6bc447588ea2ea45cc8b910a3a0b7c56b447587fe340c0ff8cb485df2e8465681ff19f9053e06884b501a212e419a832d074231c20a6c3f519a6084467c40d18b1215dc23f814908f902d61968577067616143798a5b0a2500c60688239028a0fb44ca8bad1a8a260463483e70a660ffc1fd822b0546114c26c8bd71ab605342828be9189200c4088818b016a053c3df87ba81a3051411c8bd913020fb41f38c690a6603446338475036e0bbc2818ba107fa15945d445038e92100420a8d4917ba350428185051aa230f46aa818b0ea62a425eccbd917420fcc5ce42ef85de31c465f8335192d32fe177805d05de31c419683350aee066468c82c3073531c669d8a77a316293a177c1450472319c1f6833f065a29dc537898107ce03241774c67a2ce2e942008d3c94ef051411c916714ee10041f98b9d14ba2e9253bc1450472459c5d08d3d081a297468d43e18256093211ccc7100d2051411c80210e9e1d340df8cbf14ee0f8469e8c151a8a187c633860687c331c40a28239197e29dc010874f0e9a06fc1f0861f0cb6181a65fc3ed13020f9c63ccc79011d319e3218c6698f30cfc196927298cf12346a642738912309a11ccc7100d201ac036814507da0cfc196808f0256319c13983f3167a260411c824c967b32a40fe8cd294bb281c4c04273828a31c4034806d00d60fb4047812b18ce0cd419f827300421d3c3a6832d0afe16140df8a5d18e6316c854861f049a181c11c86450c86318c2a383f1167a1cdc6374a5d98ce1d3c3a681bf14ba32e4602861f0c0e190c2478cc094bb319c19a833f04e61d3c3a6857f067616140df819f183e302430f86070c8a190c1818547185229746134c67982a067c6334b3d866a0cec1818b3d18f2123c5fe4b3d967a30140fc8c0c967b32fc6528cc919821494170825b167932fe24781f91a1d31c602383ed01192cfe67e821319ad0f8669483ef1ab505161f6814518e20f8237ec33f065a074c0ec862504990f96607899f067e0cb4694898124e60f9a0a2c145133e0f9469485e9933e06fc3158c53191d0f960a283ed042a080c1f291d119510f960df862b18a632821f0c1bf028a2e7431582f998a62e444cf85e9175905161d8874f067e16243a683410afe0cd42bb874b067606fc1d383e50c1e103417c8c53197e181c316864d028a016403c807500de0f845c5830304fa2e0c5c88bbd176a0b9413081b9167a2cfc0f0869f0dfa48b20a2c3e5081a06fc17c8c5307da10140a28bc9972217a60fe8b94828b06fc1d88c53067e162419d8585008e303c0eb91c5243a051401680b9014204a429accdb03fa32c217cc3e5081210341f686290c4a17ac30783a7066a0cec7c991ad00b201e403d806f17162e445d48bb117722e0c31a8bc9176a19a413085e9177a1cbc17c85348bd306e436582e50bd21f0c0f043e5933e0f945d683ed18e301bc8d3499f837e187c01943e58816101c1f68d5b1ae2267c1f28c71115a323e65c81fb19c531c6397833506764744181499f87da0f9468383350676267c0ff8cb88a6b1d343a586510a69)) (q (ReplayFast.packedGroup 6 0x32c41008d00809b000469e899f1ab60344018832d067606fc0268be100e6357c0288d670c523ac4451921718a6311c658820317490146028823880e71d3c3a48d9280a3347c307845f061e43e444a8073014a1cbc02840a58daa347c2bb87490b0a355c28784e316e101ce3a98d6c80a335ac3188658809b000469e899f1ab6347c018804d235e075c15186291ace0144161803f188101460008d3d133e08e46ad403f8c1e26ac05290f90bc64832000c03f07c202d40008d5b00a2359c0908072847334041098cda824300c40a4862519b6085410981fd174a340465880470fc649e437e8d6b08863102039c03f00021b0405a803f07c200046ad860f0c6600c466d8215042607f45d28d0119621f8c3278d6b1d8e1efc635405199b608541098ba507463402000c0b507c200fc018861f00a23ac462080010e62301a028c03f016a00c430f81210d6a358c2478c190e9e1d340df80510c9201cc8fd8607003207641898d6d19b60cb419a823880a302d401f8d6702421ad46b18cdb07c200c419f83350aee1614658827504b207e46808eed1882145c2758b4313620142090c03f0d8602d401f8d5f0c3e00c43a7833f0e9a0cb419a81bf0c86181c00c87bd19b609346b68121047334041ce83930cca274a090c0b507c200fc2bb87490b0a3bb42438c410a2e359c2758753143102d61f0803f01a200c43a7874d037e048405a861f0c860ce430380190f7a1ad419f832d049a08e422b847c8473339c11c81ef197a07ec5d8811b824a2fba05ac3e10236115c22c80b51afa05245f440b582420f8408d84590a7e17840a480b48bc304841f0811b08b2178208dc1210236185c0a48be9091614fc5e246178236048430b8ce317d2122c60f81ef197207ec23a8bac8c2f048408d85e18a7e122c3198031184613e4604864f042a084c5c18c0d0fc63b1c6148bfd24460af229fc1ef077e14fc650821508ea2e4229fc20303fa11d45ca43bf97a607f45e7411b823600fc363411b87c2122c01d81210062189429d8ce31b12046c1df8c1f03de32e21dfc3e1007e034401885770e921d2c2c281fb03f22eb468383a324f20efc6c2851718920f0c275882d16e62dc44298787095913e660f8c0903fa3012090c3e1007e0344018874f0e9206fc24481211b1a0524312869b17e2116427c8d810a7718cc6f344f98e9a11f432d92b688fb19944fa412189120f84018861308ae11f45da805f006e0f0c41987b319d60484040447d8cea122401f86c1067e0cb4854848b184e093423ac06908f9110e1518b7e87c300fc68f84751a52110c69686b507c1110e01f8d1f07c2110c33a84751a52187c3a7833f0e9a0cb40df86430c0e00640eb824d08ea34a430f874d0e9e190c0f78ca90672334c0fd8b9d08fb04946824443807e110c68f4475807e347c244848b1a6230440f78b3c8887122c60843e1891234c2000c74d0e921be439887250546355c6b584e5000101463a7874d037e01421dfc60f0c2e36121cdc665087d0c3e01d8be28473122c61140b589162f12028c61f016900fe0288549029e0f6401f8443047234a45d6830f1d62301c3ef8c48861f053c11c8d29007e2eb402880311b0a138c4d78829105e456c88c8f9b0cce361c6398899191d08e601f8a5b029e01442a4803f0e9a1d245d782390c523ac4180c2c5180e1be211cc14f00a200fc3198baf0c1e00c411c862524f227ac10a86c919dd08e602885490b0a15dc287814f007e0f642218633006208e45dc821519dd08e60d9874909c62dac3a986c9178106ce5d8821519cd00fe028814f007e3ac41d181b3060208e461a821318650c060a78051007e3ac41d183e1036508e6018814f00a200fc75883a3036618cc18041b38a92301c6948c4909ca06ca000c51d00021e720d9cd070a920cb42bf83350aee36241cf85d50b8e0e545af403f808e01442a4814f00621d3419685770e960cec2c2850f047234a46c2861709c60efc683839b18e611d41688c490eea07640e9803f216e0aac2f58625105e431c28d8723028a204416c8a6903660c3a23ac06b008e0cb42bb8d05229604ac0cd439b9a0e138c30b854907b20cb42bf83350b0a05ac28f853f0a760c341cd8b5c877f185c018817d189200fc414882f22b644641df8c730a3e48da1dfc04700620cfc19683350aee01ac23e8f211972023409585e1097a066c37e851b02f60c44454423980a215242c285770a1e011c018833f066a18cc4c583bf1a6a11d46008c7b047211f466281fd19dd08e61df823888eb00c441b90f9007e314411c817da4f20b0c0be8625028a45ba1dfc98b0c66014401884f9077e11d2304c609194a084c6504609840207f4667447588ea315c0fe8c5a88eb011c03587971e410efe028898b0c6615242c285770a1e00c403683bf08ea300441c887b0c12138c2738d3718721b2c3d582d905c22f0c67c85eb24f1182628f857f07b215242c2853d008e00c430444758afe0f6402885490b0a15dc287898b077e14f4036804700620cfc19a847508fa31f4631851d09c618265b48589897e021a23ec06d1e420bc40948c31165d11d6028854913160efc0a7873e877f18cc02880310fc622641df8c0118be084c62d43bf8c6600c48ec405180a20efc2c4814d087201440a78bae877f01440a7847d1ae108e6688821319dd) (q (ReplayFast.packedGroup 6 0xfc002843307ce02340478069019204ca002c04d0002297c05280050ca61822002c0a5000a013432b807d00010296002803f000218ac2bb858507460512002c04d0cae00044c0862b075e1d3c3a6853314f200148ba8b84800b000453c8533009a195c4c08b85000229e4315803f22c600144c080a50d2635d2052c0010c5600fc2a28a5f0c9629e402680050c5a260401880a507461822052c0a50d263642052c60d0cb21a4c4498d49197a00e48ad806723bd01ce03380518d96477c8c286dc809b00fc00280010c5626042bb858500e610d42198d7d009a0e8c93c85130d2629e2026c03f000201cc21a8ce300a2351431583af0e9e1d3468381f9197245d4026407380020f9c01f8c791301014600083b7083a0f9201fc001007e01cc02885e90002297c6a2864919ae07ec656405180e600fc09081bf000218ac629865700a201ce000803f0c5606fc17c8ba0807f126c3a78001075e1d34315803f22ea297c32486c4807f000452f803f07b2001424d8981014a190c6be869300e60f9a052c005000226042448d8d1b02199434983e680a30344634403f8cae000463480d11791001624d800114be19d401f814d00a200145d0803f029a01445d68b95014a00fc02880010c560ebc3a7874d22ea02d2028c14d0002260433a833f065a093452f81b902fa193c0d98d4500a2335a0d9c17d0002260433a833f065a093408d8a5f0c9e053424584f882fb00044c08675067e0cb412681b3023605f20d9c001130219d419f832d049a06e40d98d4c837300044c0841d181e03241f341b38cea00044c0833f065a093400081b3083a123460a811b80d2046a0d9c00113020f9c0648c0f0379053600089810cea0cfc196824d007e297c4cf8643029a10d44bc80c9011d05f62458272829b2e8405ac489176901f68978c68807f19d405a849b0002297c01f800114be196c03e849b0062111440c4145a4f2144a068c07d067e0d0419a8baf042a37ca05ac001029a19d42b386f514f101ce5308a78809b12246c0403f933e001632686c08003001424d803f00fa00044cf804d0caa01ec8e883eb0ac6111a026c03f0002267c11c8c8e80030004026803f0002346c01b80050936034401881bf0c3e01cc6a4861308ae0f0c41688a1016a08ac90581451a9902d60008d1b000a01cc6a48457007e00dc0188613078620a430f83a70e9e1d340df91350f7a00643038649036632b46a881ff058a33f201fc005093603440008031067e0cb40df803f0c3e267c68d8ba1215201cc6a4824d08ae05146a68475016905163a7874d0c8611f430340738002267c68d861f000a126c06880310e9e1d343a581bf02921ad45ee8d4d08b2355423e86070c8a197430a8d52807f00fc03940b5891a3052039c001009b00146a2804d0002346c307800509360344018814900e62f7466b822b00761164890882d21f21ee444a8b31182a01440f78d4d0c5e1962028c1fd195900fe0df8051016a00fc5d8862518a62f22052c1fd172100fe002849b00de00fc0a2817d1b1a193467381fd197a084c68580a51666451a0bec3b10e9e1d340df862518a6181c3268ceb03fa330201fc1bf007e34b43128c53167900fe018862f000a183c32c889521f244840378047037e00fc0a4862518a60efa01fcbed007e12346114145806229c205ac0510762001424d80d10e9e0cfc3a68335037e35f469481490c4a2fa4629860719c6116465c864d1b0209d412c8ab2814b15fc2c287e1110d01460028675009b126c363403f824a021a002c001000a00fc33a804d00a2029405a8d44814b267c5d0843b21521ae40a281bd1a9901460268005007e0004018874f0e9a15dc3a48585037e014468d8d45074e184c30f817d1dda029461e85171aa226ac27588290366181c50c87531aa906ce31686430c8a19246a68d53195a19a436581b90f2905f60008cfd0002084466b4051800a01344cf8ce300fa2ebc0fd81b319710136002817d0cae00040268b3f03762eba026c05103762e540d9804c80a300fc305800100622e8402890f9112a196431889e10fc6354a0bec001024200140be81b3047308545ef417d80fa05f2052c74d0e9218a475880a4837b011c34e8031067e0cd415f8b97195a305413e826101c629920ddc03114c506ce2bf85850caa22b403d87e105e644541f5841f0a8105f632b8bae80a3000468d803f0cea00c42bb8585074635444d58c3d02fa0b0c28782ef22dd00fe000803100a2346c6a4862519ae1aec6a281b31742011c0ec82a3042633f41d182c31aa200fc61e41b38d763514090c21519ad01460df899f00a235f43128c5319c632e40fd80b5975a011c0378423011901460df805118a618948e8842303650146018804d1942080c5318b94809b00c40fe821514c62e42002c001037e34f44cf8d5b000a357c3128c530a6900160008d3d133e356c11c80011a7a267c6ad80511ace01341158d1f0c1e00c43a180b5196222b403d87e105b20bcc6358d6b0d9618c40028d6319b6196444991f90e0e146c29091471aae109c10a8ba4800b18c4365860f074e19a452391b1112a224c3b9889f21f222348fc920b0cf606ec00281bd0e0e115422e875720fa0f1205ac0011a7a267c6ad81fd19b501460008d3d133e356c3a68749037e18a47588c5300a2029639a830080a3) (ReplayFast.packedGroup 6 0x1004712447587620ebc82a81b9210511761ed908c809b06b4026445789be206a13cc38904f1013649b83832206247a01fc04d007d115614582871311110e7e4903503e23ffa216c387062a1c4c646926687e30d541c192c482fb3efc36a92c90d224b4c2da8367004e4bdc03e8969028e43fc048920106d20dfc18281030e6a03cc0be898f135227fc4e389bf0696086c3a3829120990f96062813287c3031486c43c58d224b221dfc68f25910ed622583b90b2e0e8e44b84ee867316d41b392c925a20ce21cdc3650d221d9a1c9c36524f90cee0e482891edd0ce63488968861f031c23f43018cea121217cc69125d50bbe332808c84f31ab413c42cb8e621cd470f419d86ce0672139c35504e50b162d992f0857f0a541c387fc851b3dfc7b581fb1bdd09f61a6888b0eb909ce14a831105a108e624f9304842b1994363421392ea27d4056898e841b0e1c5ed41cb835224da017c0210032461c01741bd889612847ab40ff8e5a1e0204bd0e9012e03fc5c041bb830616a4095414f8bb212ec0a74167841207c47f7414f81e620620a2c38122c904862d485d4823b247c4aa40f381e60fb4087c02100320232079c0f3021e04741038120823b0ebc1d880f30be217e4087811d17aa29bc0108019217205141fa81fb1fd105161d781fb1fc1048608e80f307620ebc7ca8f9c821f047407983b1075e043c809411d81e6102c1ff83af076204145ea8a6f0042006480781fb040e3f7c86e8f90820b36e41ff841508164162079c1050ea204842f8802b00320ebc0a280f31c4e053c35d86b925921fec7298e0f1caa07640b386130cd237a46e982350cf622943d181cb040a0ab470e87331cad03ce08283b1075e04842f88019023a1aec07987fb03b21ccc6f18df903760fc41028e0883770814705411d87620ebc08e811787e20ff471440f381e604140a28117024217e42f883b1004200641d783b50d761fec3b281d90ae2378c29e81bb0e5a47ec6fc81f31bed05163758144820b048407983b1037a08345188105143e41cc50f83b1075e084c35c83db0239084e50f83b1005600841d791b3139606040b78dd707e23752106c0f3037a28ac1d883af048a0484109820d07e20ff471486bb0d7238ac71687530ee238bc3928e30842703cc0de8a2b07620ebc1228121029e1aec35c8fc11caa1c943b88e58841b0ec41d78e23081238e435d86b91c7638f43a987711c7e1c9472041bd92b606f41d883af048a07e63c38960837b06f41c1810503f2153c4a641f98242053c35d86b91f821c943bf41bd87620ebc12287870f1a27bc08289df0a9e41ca090c12103f1053e1d883af1bb905161d783b519e9045e5088a1f0a9a2852082c5bd029d03ce1d780f3020a0ffc1f883b1024209141fe8e29076a13047048397022e240404883db121e16e4396853c822f13041d780210216045c6dd91811b45047671184091c7104160798121020a13041d883af0816403c08e88ec820b0ec407981210982382c47683b10982008408581171b7a46046d240f3875e0ec453781bd03f2091410684c107620ebc07990571b7212d480e811d072e241c48083b90122242c399814481e70ebc1d88db90056006401383f501e6168c2d285a70b52130406a8e950222245447889071e1202b40b388f50d763f1c165824a81e70ecc1da858d0b7213041fa8021075e009c0798ee9020a084a106c3b11c6e0ebc7138a6f037a085410680211c1e015408b91811b51085626081f8841b0834109c3db121d083646f85b91216435c1dc85a5120d07e61d883af03f2389c71b83ef1c8907e61d883af03f20fec203905683f30ec41d7906307ea42020dec3b1075e2f545d341bb87620ed476941b78b4a49aa090c12107620ebc0db41b9881a2fca0dbc1b71c460fdc71241b788060fc471a4121881604820d9c3550f6105f61d883af097e0e6a0a7c3b1076a0a320a6c355074105161d783b51c3104ae3a585bb21ad04861d883af08220ffc82a410f87ea4072068d121080a20c205ac12b17dd02960ca88a880fb0d64921405580aa04740858dc080ab3b740828e0e80a333ec708404d841200fc1069004807f411c1029022806303ac4da40058b4e041a000c005009a00046808cdb029e084c6ad4001807e00140268d57000231a41518a5f0c56260401885770b0a0b1493c8d670a26310453c84e700aa356c3068eb50c9a193c3258d3d14d601446b54055807e000463482c50c5649e42bb85850a2614cc32f8a5e809b01340008c6900aa1bcc03e4055800200fc02a862b24f215dc2c285130a6601f62588a7880ab0004026842d085e2eba026c001065a18ac4c0833f036e29ca01fc00118d20cb419d803f009a10ac087404d80aa00140268d5a80ab00fc0008c69065a0cec218883517c901360028055009a359a02ac03f000a340400091cb042e2e92026c03f000a34040008a5f18d22604196833b0daa0b44282853314f201346b1864f040232c2026c6570d3a2e1201fc0050002297c3168c6900620b1402680551ace183432c8055000a000463482c51ace013452f803f0ca635ac30686cb0c560a8c44a91830dba13648b18ba5042a336a02aca5d000101360008a5f007e19240028981140e356a01fc00500022604503803f0e6e356a01fc005000226045038534800b00044c080550936)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19fc08987830ae215f487d83290ce5044e192833121f615d433941018c5244da07ec0fd02023b446df81131ccd1e5e2a286d90c8610fa342c7450b32205a24bc4a507b6125a113c2270d091e5638786b11f451dd6140915c8ee70e7c3ae4759854e32da2abc5bb0aad00ae01588208eaf16f43be47438cea4baa39fc5a9248d1c8e1ed8f488e3716a495146fd897a176216ec2e105ba3f5a16fcf3505be3c9237bc7690ae215e43c090db08f11b9e04d804b003118262fa8313052a17dc2f586088dcb1c4c44446e180ea445a36cc66b0c9a1512364c48112e207b2357c5a5096e175a33dd2330aca230a33bc127231d19b6336809f08a1006600c909a8ccf00646b0465f80322c9232ac0190dc9055600c81548ca70064370464b8032330a0b4c01902d1191600c8c3e8c7b0064357463180322d8a316c01916f518ae00c8bb28c53006438d4479803211e230ac0191165116e00c845a8c27006495b460980322c82303c019162d180e00c8b1e8bff00647b345f980321bda2f8c0192631178600c86e68aff006488440b9803202e22bbc01922e9151600c8606805b006401644aba22a17d4228448f8b7a1c443be448782522e5a242c313225511d627c928288ab131c1dac5991f0d0ec63d088a8875f01241e8439f8056231a188c05f07fe480a187c0211549090e0008c86847b103c40c41f9841207e2109c1fd0002082464141f983e232e20e5c405103106ee266855d0a1d05f619b83290599030e0e4823c817f006405d80c2816f006405f80b6829f35ec57340f3802a46fa010c1a714f9006600c88ed0042072a015c8d50679006600c89550042121a00cc021126e053c0798565004217fc2f8802b003220f42d49297104a031c0be869b12b606ec1d78941128e24941dc867920fd06ee0a780f30aca008441e817d12b606ec3c4896083b716ec3be40d18c1e03420bec02b0b09053e010814f090e25520a7c14f0ad22062013c37f004d047676f8ccd2065025e1c090e2804300841ab809712aa17c400c809107420c5c19881d9023a1214087c0c5048d013625f8b4c805f1e1c9634021812e2554010891e804f0c44121402182fa025c4aa804d03f2025c4aa80211b2e009c24d8213005e234442e81db097e15fa017c027005e17fc2f8869b073e12fc35f8091061e043a1cfc5ff0be21a6c04b8027005e2d4c26140218b5e17fc10985f1259a1a6c0c1862921ae025c4aa804d06b200bc1d8802b0042499c04886bf02ee1cb42df87370a850c3e39b80f2842743d40edc097090a25520ebc8c103ae081410481f11fb5075e30481f3182504ae1c1877e821f263c4fa92c713f5009e0ed8027012e2554969804d03f200bc3618819012e25542518675021e20640798549012e255401392d303ae1654767812a83af069c4c2412b8ebe261c1a88966821f206404b8955009a009c96985b306b20c3c095810f03ae24643c38914821f008408741d7812e255425580f307620ebc23a87371db245f422a412b804e206418783590b66025c4aa80210332479c25183b1075e1512013c09712aa076c2bb802f0d86025c4aa81db025617fc2f8869b02fa009c30a80f2804f006401380db009a00bc2f889ff04263a1c7518ea70ee23a943968e8d03ae08140f641db8cca04ae01786c4821f479c0cc4097812e053c2e783b481ab0fe42098e22812f053c0ed85cd098204ac0138019096a035425d8021021e123c4ba88f1073e025c86b41db805e076c0a7448f834623b21cfc3b1075e0cd4196848f0e6e0e7a283c735000904ae0c1812b21ae053c2e683b5805e076e30a86c4836f07b470a8eda82570d6419a83a0805f17fc2fc85e112aa00bc0dd85070bc2255401785a903b6175c0db85e112aa00bc2d4818303b6435c25d812b13a506de0db85e112aa00bc0dd869d12c21e2497288d911920ed40e588ec876b06dc01785e112aa130494b830f124a4b1c4a041db8bc2255401785a9029e159430185691032076c58c81470b9a06dc3a28549128e072c26388ed076a0c3c4a046038bc225542dc894c83b717844aa81b7005e06ec3a885f10c061be41d88961126e251c496878907b61b5c84e41b7805e17844aa814f005615942c2895a825717844aa83b1004200641d786b909820224247402f907a00bc2f08955096a06dc34980190be20ebc2d285f90bfe19d40c6812b0d66490c1aa81db01221ad40a783b1004215a418a808d23f6206423a910d0c2e0142017c83d0c2617844aa814f0982173c2e6802f21ae18a619a861f865a0e82309c83d0bfe17e4309928b251a1aca30bc20703e208246ff46138c2620f42ff85f10d3617844aa814f0d8e185639b80908c2720f42ff85f906b6490c90086b28c173d747b781fb1bc118267e581f7200d14ee1f7853a8bd317a41ca8391204917a682483972009178e07c81348bc3121c02685ff0bf21acc03e891e8b0b2edc657457f8b9620642a480f28aef127c25189f48a8b41b484683f51c9d14fe811901107e6406a29ad2430d65145e7c185139f8a07f47b6450780fa1aca0fcc1f912b5141671985051c850ece68e92e4861f0ecc1d7830e8a0b0fcc73044f99f7e141c97b44dfa0da42341f990a6891f2f644ca448d91921d62187c5b3061d121e0d68936890b06ac47643e186c60f8223ac3b1075e11d454e83f308fb) (ReplayFast.packedGroup 6 0xb541af87b09163005c00f808c8dbb26f44e1878d1381139e0e08017003e06fc7808f830a2e02545ff803d0e661cb439b8443206e40ac15684e70c321b2c36e88b1223e02341f6843522c24062487c37b219123de07180eb11ed242e35986c4905f0e1c41749078b4e4aea480c1c3037e488410948fd85ba1cdc2ec48f59bda23d47fa81f51cb923d610781f71c0123c60e482b681670c2c059878d139923b61af87a091d303ac4d1482f8e421c4c41748d1931a25b405689d4918716e42b0888090230c2c49742dd85ba289a3d5c7ab014d182e25a85d685bb0b744f6878713cd12f60e081bf0c16204425e48c1a53e4bb43be48b38d8a19ac363450d8836143215ec13b24620af2375c3ed0c661962337c049086648d22d6c6b7007115be386829d05f9133e2d686eb19161a2433f87690e720c9c32d84cf0a8911ae2ce844b0add027e04f846b0cdd22be25a85d88edb0d9c3b648a582760b840b848a3830a02e419548a18f161e1c574489f849622366348480807f00fc0f6466d8d5246ca11bc4b9046d19161898644822f0ffc08b41b9880a06e20ddc5a303750afe18982be8c5b0cc4316447188e219b2190c42321a10a9e1a582a684bb098412e431d863a0c82444c373171d0a6e0c2829a8c8b0e1432246db86f61b6a315c3130c55221e1bd90ca90f721fc6b742b980020ae242ec315191118b619f862c90730a743694833870609ea417c1c119fd1ee6417892110660d5c1b187b8906720cc0e181bf048e20e4062883da34223a241cc7b91067490c49347cb86ca1f2a0a9c0c902a520be417892090630e7c665482f905e20c4142828711f920c641781c3037e043c3dc482f837e0d5c6f586930be6070400b801f0122145c35d86650e6e023440c83d31aca06dc20884031c6516262c48eef04ae3ff2416c1c3038a1d2c1c1834290530d5c18b87aa821f0d8c08742eb85220baa28bc1c10a2e20747ec81f7205d20760f882091ff120460e081bf0c1607c41038df48f971a446f546f98382070c37c400f8702003a3cec1c1037e39c473c81f31d01135e26b91fc8eef1adc13b47438bce029a37cc3890f39199e0e281bf06ba0b3230fc5b9003e00a40bb85410a8615cc16542df8c0217ec2f986050b4606ec16f84bb0ccd15e62dd92fa87ab16c464942df8b7215742e842dd8f1a1e2c51a419d8b6a0672109d24d042508d611a82dd05be3cb216ec2e505ba3f2a11ad00b05ba3cd204ac1c1037e3e0c04a900c8427084c11a42598d4603ac8614255839209fc7c142358052029c4ab8951259a069c2c2891a8427084c1c1895d042608d41c08926846b0f543c3859504260dfc1b4801f005215e43bb92e5125205dc497834d03820a4411a8fd905ca3cda11ac745038206fc12c82551eda20744698921046a1d7a2c4c69d023a096c12c8ed68af324a43a2821306fe24bc46c821306d20a4465d892087ab029c4a8428d8f9648ea109c61f051907e60e081bf03f2338c64381f7194107e60e081bf042607e464a428d83860714146835b068615e43a1818c851b0a341ea86750fc61b1c00b801f0b120232221c1c1037e110a1eac28d074202441ac835507aa029c0e081bf01a61ccc39a8bcb0c2e360c4a885c70a2d0f561ea86f90ea6255a37cc1c1037e24a45ff82ad10210f5600b8029014e057c1ea86f8902337c40fd8f6c87ab07040df83d50ea6270c0e48ef51de607ec6e343d59dfa08d4780428d831a0f5486d40d3851a034c7ea81f51c250f561aa80a706b20f523fec1c91df51f8e00b801f05dd1be64cc89628d3348e47b14517838206fc28b451183fe3d6a25ece0703ea3f2a007c1c3038a0d5c6f5800f06850fce05383d592a2069c48d40d3840e07c470240a7814e034c1ea83f3235617cc00b92130052059430286f9038206fc4948957128624e436b84bd127a0ee47178fe703ea3e6225ec9390bf6007c2d284b5240a44543fe814b12350fce00b801f011a0fa404343d5a35600a4919857b0aca17642d186010bf617cc00b860507aa057c28884b50ccd0f5606985650bb217cc89683d51f6a237c2fd92b3002e007c044881907d60244399810500a237740e081bf0c2e378a1f4c4bd2351034e8d088e91266029c4ab87b1252e034c2dd895d0f124acc4908957125217cc00b80290c0a1be40b28943058a1b5c49e8d5d0cf242d2069c5a9248e060c00b80290c0a48cc2ea85d702ca135c069832d033100ae015915c859717442fd801f09764452053c5fb0be6005c00f80290c0a1a642b285610ad2135c90983e90fc6029c40c89491252005c01481650b4e1d24657891b02960f6c61d8f0501a60ee42eb893d0afa1a3c6b440d38c0200942e692b0814f1a642b489390d3200a42b28caf01a615a400b801f01121f8c2fd856107d217cc9098165038206fc49488e9123601fc0a58dcf1b9a371c6e48d9b07e607cc05382cb25511ff63fe88111e1a101c782481187ea0fec78347fd9b9e37341f78dd08fc71a642b289428d331a6443e8029195d1a6648d9283034623a2069c017004a034c34c8b2c8fbf0f6c40c45018a023e947ce47bf8b2e06f23dec44b1f751eee2de8c988f7324cc3d8c1a512351eae00b8029038a06fc16782cd0de60582257c4af0bb11e8e0e081c50e320bea3cec6ad04e91e0e1c08c4a814f246c05389208227)) (q (ReplayFast.packedGroup 6 0x1d1c1f941218ac20482226c5b90c15110e2268024881b0e9c1d5859d254e4b1a090c5b9024210340d1891c881b16e4206844308f24a0c2ec890511de245c946876b11e602b40454479819a11e2221c0cd088611e694188fe88871d1c2dc840d088646ac1d383ad07520eac94189051206127427b8913058e21d442588450922118423186a30cea19e405188f921e223ca221c58f0ba910362dc888087e70eb41d483f2876b1b7c05340cd88f2103406683ad031224fc16292f90f42051c4ac835f12564a0c2a48565128a0ed43c4844289e716a426091ab018e0b1498a86ae81ef013c07b44cf87c6445c2f5801107a510061e981ba819b100427980cd08021c6a25ec3e324c2133a066c56d0a2e0334260887d0979145e2a2856d0936130428b859d0e8e0eb41d483ab102e212c47580e3092515b620085d88a8b10042ec84c10352245a28bc4c10352244a27bc5a70ba903364af80cd09ee100494181a9121113de20084f725061d1c1d583ad0b2e206c41f85a9080246ac1d385d9248e126c23084630cea028c9648ef90a2e14d62a688188a2f28844868c4f132d13de20084f3a50612f60d481a511dd03364a2895f0e8e10041d383ad0756165c066881b107e215427792830bb2126c23181a9031623ba066c4010b52165c4af8747074e0eb41d580cd1036215446384ef028e06a49418b19122623ec3c4875c819b46ac1d383ad07560d9c7df86d5019a13b46918896880310044af84bd0819139e1638d94899f1aa40ed44bda57e11e60d488ea8887257c95f891c880315942a48945080210360d2891c8803165c3a383ad0756225c2d48597074e0eb427684ef0daa051c7df819906c61d1c1d683ab1036256449188c70f124b1a06bd0e701ae16121f9c2c710be14a2199c9d70b3a0b1a177c3a7000a1b54166814724824b4c4bb42dfa49221da16ec35522ed0b36279856d09ed059e0b3869885970b2c83d83f521310b2e206840120c10b1e1d583ad102d0b0633284b1088d0ab634990f084af0c5c9668162846b08940504213852249520fcc8711179003e00784ce83e7003c45141c5801e1b9a080c00f0201070e00786d88383003c3cb41bf801e182205bc00f016d02fe00780be8033003c00c4033801e00ca0c0c00f0ca90556007815482ef003c3294169801e192a0b0c00f02d1051600786448277003c31e40f1801e18aa069c00f0c5102e60078478816b003c30a40b3801e184a053c00f0c0d025e0078602812b003c2ff4073801e17e2020c00f0be100c600785e0805b003c2bf4029801e02e2012c00f0a89007e007802c802f112c5c9400f801e1f2c10987431169003e018821306ae37ac33a818d105a18042fd8017003e003c043808d0a6a0132007c0310c0217ec2f98605001e00943c180f0804b00c410981c3037e043c41483f2801f003c018821306ae499c10981bf038200940a283571bd600a412b89268053007c01481770382010430b82070d6a380c12d8926808307040df819f1e2d00962e981fb040e3aea007c03104260d5c6f58675031a20b448086010bf6070400f81bf004a2f2c0fc80b5001e242a012c03104260d5c6f586010bf617cc0e08605037e1ad404b87e3004a03c447b85c2804b00c40e087e304260d5c6f586b5012e1aec00f80250bc500c6499803105120e5c3dc403180e6010406981c1003e06fc04a882f0e22029c0188bcb243a158c18c82c70e71029e388882f0ac2187a04ac0d30382007c0df80951796145c90e91ab05b90256039804101a6070400b801f005206fc399872d0e6e199490e8bff05ba029c2dc888106260b7c0bb81610a8616a41654073808207040df809503ae02cc16e8665116212f403987a3064a1cfc3d540b3905e07040df81d7002e007c3328073011a12f2039c811126501064a488b5014e034c039831300820ccc05987b10b520b0430085f3038606fc41e87a1021e1a6c95e84c111fa1b1a059c5fb003e0fac0e081bf138a05bc78c8f251e5e07dc0e286651e6500c606981c1003e06fc0128665243a2ffc16e86f901f2170c01880b30f1a23a2059c0eb137101ce2fd801f07d607040df809503ae01cc09d818105ba20bc33280b30389060633288b103021be40e289570f1225720e2c9cf07b6276a0c0c1c1003e06fc01280f90b8623dc2608134827712f40e081bf0fc6075a039c1c1037e3dcc7e681f32005010616382a3060a070400f81bf1f063f6428b8bff0082110c30c8737243a10d4214903720560fb480c902109c601ca069c4e701a604ec16e882f003e00a40bb413b81a6007c01480a714ae029c06981c1003e00a40e281bf03ae0b341698667064a0d7c398872505f61ec409d88810b72060209dc017004a036c468879c81a722d40e081bf01a62f2c09d8017003e021c37e808c8277005c00f808d0ad222d2069c4e7038206fc06987370e621cac16982ff046a029c4e289151399034e0e08017003e06fc0698ef51dfe07d41778dca81a7139c0df80d31e320ab409d82d58e663dfa09dc13b0e5a06fc0e08f5b00c63b347c0863f0d961f12156c1bf1ede24641698f7f05561b72069c4e701a624640df82d305aa0ab436ec0a70db924660e0872505fe08d449749158f1a272216ac1c11faa07cc80440d3838206fc3f182d50e66034a16ac6d5055a07140df89331252) (ReplayFast.packedGroup 6 0x1c2c012400d8d4a044a003c027123a06ac0038959001a02bc475874725f20c6c1d1893e801b02bc003826f04e6003450d85510a9627f451182c707be0252006c26f000e02bc13982c7001a123c3268094801b06b4090800c858f4b241d383a921ce2d142e3906084e728dc50b854b07e6116a057c2df000f09bc00380ae8243257c4a288330a96252a057c5c702420d641d383a90b8a257c419894b24ce153c40c893102f605bc7a28f4f082e3d5204cc04f232100364ee854b13b1001e3c38273127e0b1c00389230cf21032003c26f058e09cc49f81ab11d616543a283a7001a001c1d685e507520eac11583631a5e03140ca8945028e154449d82ef107e2154231846109ea02bc33a87b7112a12fc33291ff026604dc36090650132420a177c3ad0756206a163c2c704e706ac47590f5024109be48e826f004e0bbc13981ab11d509ce1398333124611e61b19284866709cc162893f0f0e08e2139c121028e16543a383ad075643d440d8273118e24fc01789451a5e248a177c26f004e247419989590e8e4bdc0a382ef259a25121d1d0e701460e9c1d683ab259219d41d1433392b209bc013891d126a0efc3c583a707560b1c49f85930b9622144208478858f127c49f4027804e254a139c3ad0756166444b83a7075a1664277426f923a09cc013833312be0b1c22d826f143a20cc4f1426f84de344c4ee426f8b2a1d141d683a9075616f441992fb091e269434e80eb04de126222dca21106627a2163c2c707e7009c0d68a28858f009c3a281a9035a2874488845b07e616f401383a907564bec24789b70d3a03ac163884b0931116e13d83250f410cce19992c908b61a3c506445b8666116c1df8a0288b70d9c63b8fbf259216d422d92d115dd11e666c846288b71b7c31083a70752123c0e1845b0d6a415c7ef9059030e080481c433388a6009c1d383ad07564b2443e8fbf012a19d419986d508f213b442d884508c2127c50e8477145d11e65078a1b08ef1aa424743f3804e16542ce8a048747206c41f84668667009c18d8a130b2e281218dc5910b262802177c3a7075a0eac2c883a284e7009c4a9891d04e616442ca894505bf21f44ac4273875a0ea41d582730df6149c42f82df06ce0ea41d682730df6149c42f8857074e3efc36a84ed18ee251216fc9590e8a205a139c27312b20b7c177895e85bf1d1c1b383a7075a0eac7df8c770daa0b7c4a242ef804e254c177838302410bbe964867506ce16d40138953074e0ea41d5877f0d3a0bbc248884b035621040cd88eb08c2031c49f42ef804e254c24f83f284e709cc4988745075a0ea4177816f0a510bbe1d683ab10c109ce013895325ae04860d68934819b00b485d4027819a0484013831b04e6288c4be84770aae0e0c23c4273804e257c199827305de033223cc72f20610cce18d8027066646ac2a484770a9a27f438d897288ef0c6c013812114461c6c4be431b8a2e009c18d895f0666166c066928f0aae1bec273874512b10c6e19991ab0a690bbe8a2831b0aad009e8d5881905de15fc3a383330b36151442a8189074e0eb42a6847909ce13bc0b5816f0df6009a177c91d019a11dc2d29205028e0bbc2bf833323560e9c1d6854510aa14d4277447785de15fc1398333235611dc2b685d313e625dc2a685a90b1d174e1778273019a0e9c1d58545107e118423186750cf2028c896896506ae3ee464b456d819a0e9c1d58a09130644b405184630a8a20fa23bc57f066646ac29a80cd000a1b5419983a7075a15b427642ef8afe11dc19985990b2e03341d483ab0ba625dc504807d05de26b442a80eb0d46212424c45d3819a0ccc2cc827307564b4c4c190bd21ea01f44ce891313760df407182830d46170e10d92e088ef0ccc2cc8597235615242a685d913f225cc23b89f28aff1d1c0668333024215fc4be83590b86165c2cc8a0325a228822e1c121019a16a49028147225a028c1398333074e0eb41d5887710ea216442284ef08c615244578a028aff1d1c13980cd066604841d483ab0b360b1c42584930922037c34e86a313660e04888924284e70ccc13985990b36165c06691ab0afe260c4fc8a09225a031c25289128aff03341ad82730666165c1f9d2d1127d09ce24d8121235609cc4fb857f07e627f22bfc121235609cc4fb849b0bb21524066928f0aae15fc4fc4273893609cc8f0895f09360fcc28b458f819a0ccc1d383ad0b1d0fce2ec854907e5163e902814709de15b62a2885487e71d1c066856d09ce0fcc1bf831524ce1bec0b58c8c8adb1d1c2738701126109ce24d85d90a9209cc2b64027819a0ccc48e89310296009c495456d8b4a169c24d85d90a9203342b6849d141a28242ab857f8e8a1bec273456d8242127450142738b52247419983ad074e0eac3a3887710b213b436a84ef028e03340a5851709ce1c04495827312610336066893486371a7437d831a8a8b0eb41d5874710350cce199894524a2257a18dc3ad07520eac248831b0a4d139e1d683a909cd13de2e685a9240a44b40c1874b228a027c27d433389ee03342a289d912de033443e89e9024227742b291ab13a21d1c1d5928311fe17640718b93096a0ccc42545458a8a4c3c4a245458936145c27b91ab07561514071881915e2247496b89308a8b130447545178242252a27bc9450aca068c94188ea88f3))) (q (q (ReplayFast.packedGroup 6 0xe845558aad06620d3414882f9152a346433c92c703923e0c46388cf102621141168a24823b069c53f41178b82140c08b859b01ae017208bc16b0a060d6c933924d0382045c04882570b6a4b2498090e70a86182c0c386b70cee171c0f3811c84af43fc1b4809106b633742e08257061e164413f821b0e8e0ccc2e382a90cab069c54042a9869607247bb8ef50e6a1d9c7bf867505524b72305c091022e0d6c93385b525924c048738543030e1adc33b81e71a7d06c630587870361140e32a85030ca61e1c199467b835628f2333c21b04fe1d1433c83730ccd19560b58091062a0c14926865522060cc41b482f90cf61a1c5548b1515ba2b3410d827f0e8a0d440ef82910ffd1a1e3a38787154e2b6c565821b04fe077c148834b0ffd19ee1998aa9162a2b74566821b0e8a19e41a8827f0ccf0a440e492dc8cab164432a87870cbb069c5484655866616420d8ca930362294a329c1ab14a5182e54881b114a117864228a248b23069c5494573a2060cc492682f88a874934966835b0b6a0254294809126024bdc32d8715003a061c8ca86c51f66150a29ec60b0d8d0be61ac80c5021e34ac3d64215985629f20e0c5630381045e1ad839b0d222eac10a859107361b7c17c85710ae61bbc5d5835b073a329c08b8735044614f42f0864d0049192625f86488c971a7402646498cca0854305c88f0c1519163468b488c27193c5be45f986b61bb43fd8bab029a0c5c1978c208bc30be45fd85730ae2184c2f8458595ee0ee4584430b8cba1b120e0d2cd0cca12fc10a804d0d1217f40e081c30bf20f5a0e6c0e30399045e1b28116804f0c2c013446b8e8a11aa164c49f25010aee16482ba825717d409542dd86fe0b72195c3650bc106fe1c281be848f3d8410f838106560d5c123425d8e8e09720e0c66b0381151e2d1867a8a5321f42c2416b835a05aa266c49f09462d5a0b5c34f02d5118e9638a9a80630d840188768869f127c570400f8abe003c6454215897e08520b5c1ad02d506161a3877482d7061469d8b5b155e2ba40b58aeb114218f20b5c0eb06f216f4388874515c2112c247869d0d521a9494084cd109621445718841102e1f6426281a102d615042a3856315be3ecc75983b900de118c051812c830b061414990e701464b2433a8ae1155e2bac512844b01d6466a146c34f05220a320c2c7490b7a123c14985b521ce4bdc9808a6d030a14a231ecae1155e18ae1998aea82b30d7c0ac81948c530a643788024833b010c0ce41cd81d6299a0bec047008a05f40e6461f8abe499c0f342b9857207b2124c3e712d609222c4c1e9253e192435f411d8b12047215cceeb1f9e07dc81142478572091a30cc57123ad145e268871d1071059e0b38f771fa207dc81341178e16145a082c1051b82045c6de461798ea093230acfd9205e07dc7c145178e2a1ca428b87668c273afc29e45958b2a164c57f460b8d8a22cc3594609957a1e1c55d460795ee1e1c57a46058ae617c4885853c8c070934312824688c3078c0ba882a836f023c0db40dd8896164c06e90e108c118068728cb68bff10542048e248bf711dc0068024899b05dc26645f9809211122f9c6c50d86196c05944cd8abe1c4439c86650abe13342de87110f7617963ab90d30a79134e2af87150bc9033e067889e830b061426945f18ae6474a282c44f00590aee00082ba88fb2a740dc847d20a90b2e16585048bcb13340bb80af07963fca0cec0450339178e26886d282cb004c0b2819c8bc31a4486c459b8b8201742cd928b1a75174e25391428b3734ec2cd831b251a06ac2ddca530f0e29422cdc1ab147e42f40d58d3b251a2924529833386f203ac1994591866231822c7c4f70b6a154496982f901ad163635586c48aff11c465940d381a61e122b6c01d00220592095c0b90d5204aa2a8ca4d03522b92089c6ad02264bec2b887850e1e1c2429a8073114d151637780b88a6b02e47d140d790fa035a294c367176e31dc0b245278626088228bc6970d0e0092276c4b517350f261dc846287570eac27640578792015a27bc4f71619082e047820a89ef29340d483a2857b1d348994007800e0af2276c00710f10eae003879e8753001c8da43a387462b94526807d07550e8e57283a9149a2adc1d183ab83462a321d1c74506b244b492083a30146051c1bc80e1161e1a8c1d58afb217a2a8c1a8821b0506221c7fd8c170fee1f5c9338dfd05c62b5a1d5c6a301c20de42ce8c4307561284225871f109621443d28aa3100621043ec88dd092211946fe877b249a2b5c3aa875305c2435456344e78d8a196c5ac449186ae499a22dc5990dae32da206c1b306ae1a4c10f82ad18ea1b1a1f9c43f07bf194459943ad94f63dd446542c1878e159c16043ab9886213419e43a9961606ac52643a78d261bd2129c2531d6d0e8e920912d0b52060c3a585bb228a155c8f0871b013e13dc368858c86d70ee498543338d46127c92d431b8b6a0be2177c1030121098e38781da84a71f443e9879b101a094a013c80b0fde0dac14281df04c5001e00381a7004d0b7e39d866110720092163c1770e761984636802484e71c4c558857b04e605fc8d986a90d4a01cc453802484e70a745a3426f8e92300c3fd83610dda15cc2b886890cfe1bdc05c832f0da61df43548072824302e43c0400f801e1a2433f80af8e2a) (ReplayFast.packedGroup 6 0x2e2418c86450586092c087868306620482013cad915723b7c9748b3480172a940558b1115ce2bf41b7811d0f120e5c589818500164c1c3568785161634340bd804d252a49841ed8f2e80172bf40558b11154a2b9c1b7811d072e1e24589818515b20e5445483490e8a2ae410d81df0ffe0a3c1488ac900161a7494f81170fee03ac3eb84d503422c2c17187111fad002e43f8b0506be2ae41b7818515b2077c10d86790692123c686817b004e1f9446393030476269c05181c70daa05640cd82cf0ae21df4460872f1e563ca400584e31e4d009e0758026830b19e43a2818525861c843f88ab90206232410d8ac9054e269a08ecae7154a0a240558b1115fa2a9433c859d15ce0d243af88d30f520dbc454839903262c4c1d9869d023a2b64183804d15924a5443d887f05fa406208ec11d15cd064e0558b1115fa2a9433c859d15ce0d243af88d30f520dbc1cc88c70fde2eec0c2d2c323662ae434e92e6824f15d40c9815501da08d208ec2890cf216741a4875f118e235446286fb07661a7446987a906de060c1cc8305024e2ae41c2830d15920d7c14a811d044230dc626919d028a0b42093c6790b3a20c2055c0ab14ee4a2445440ab95ce02ac1cb8395154a22a487392f725923efc05181470cea2edc5648127100e1fac061412795921b54552834711e102ae05580d7074902ae0c288a906ce439c98092f7176e3efc04a887d2322196c355856d009a1b1494a858b024e02ac165418595ce2a941a38ab906da086c140827315b20614589833d0d462374470890f0fea1ea4132825d22b906165738281043609bc5648307030a208c3f3823e84e72a94140821b04e62c4c0f3c6a303cd08fe45492c921ce19d4051823e869f03ac92942fd87722c1217dc6a30522236a163caad0e022ada15fca5118562aea15ec6610d1a1b1a15dc7d908d50ad624e901083b7076c1f142b19a9e3c7436342af88ea3efc483928325ee2a8436a85b90a92051c2cb844b1546131c44d40b7816e066a14dc4c125063efc04a87310b19098e3548262852f16a492391ab15ca2b7c225849d1ead09e6832909f0816391a12bd1151f26351a0edc6e1015505965428ae302962b02055c64d23a209da054c165015602a453e4165947602b451e40d38e22076a018d2c90d120f142da800d06ce060c3a583870062034c0b241018cc20092018c00d006217ac354810083a3131c0e884f0841b46cc1068613057d060643f881910f615ac1dc8f4082cb0404354829b030201cc15e91c902ca08a2118c1770ace1ce2081c295070e1c4c8d98b1b06261e1435286a9058e15ac08141d18bc2216a0e0c675196d034e00680d30d1243ea0dfc00d07260e6c2b886ef0a8a1b7c3be86a9004905ae35691b31745041e96485b5020e1884095809482d3217438991b3085a193c3c28b7c80531d2c1c48297043e0d7413c929d01da07cc014897f0cbd05762bd86d282071d0417e82fb0cb62df2007c00f020606b4570411d8e320e140c1835f062606fc14a82990a4e118461b802502e6051461681d1003e0b3c11282ba8207040c007807d023900be34e86a70ef605dc663400f8206003c69d807d1ae5003e0d381ad0b26040c01785c7260e0574931829325ee439c7df92c9012a003c0a380a30daa19d43558ae3144a0134421836b2619057606e807d11422baa06ec5910f0e2a42017c103260e040c01792630526439c0519263035a025400792c90d562b8c33a804d144a4c3442088850ba500be06e81ad020605a41498aeb15362ba41be802f118e2354972869d069e00bc4678845119a201446383510cf21d1c2c9930502d62b3c22592a51036136c571815d15820a4440985490b26112c51292a51036028c11883b709b6131457185af2176143c0a382b482d7164c2258a25254a206c05184db15c642ec0ad8257038105a606e8103034e164c2e083810366440c9218091150216441878a91068a0c1418a8747005e19e411c844b093e072454188c7119a233c2a4881b0522201442282af05624a940a384dd0daa0edc28a8a8a81bb040c06e816b24c60a4a06ec1ad0b26040c945829315d62ba407880c506c60f8469789930e8e065433a8ae30ae20d3c0b486050a92172c44280dd09190e7e2688b4686570e148bb430b897e1aac18540dd910a210444185930896115c06e42f9893e3e82154c3670b6a0254355865b03ca09dc3628127033503c60c18363043e0314078810f0c0649dc0ca425782ae08b607680ef003d07061c2827724de078c016416b818a0caa06dc133026a010c06d410382d620cc081411d834e2a2208bc3730239040e08b81c102062aca0e0c1171601040e08b81030356292208ec1df1a4d040e08b816b034e2a2408185c70f0e2bfc0e0860a820705ac08b81a715120dec3a3811d25122a7c10d810283cf03ac4874103a5122a7c97b81470b6a0d6487f80910ed20dfc18281030daa2b4c56282910696413208ec11715fe05ac0d38a8906b21d1c08e8a9f04360d44926926701222b14569830505224a4a08ecd2f15f20e7c3ae924d1589045e0b5811703ce04749648fbf06364bdc87386750daa051c0518a95220602441bf830502062ab4555834b05220acc2f0880683cf045c0f3859b1576182451f8b8d1529079e08b816b023a0d6455d8609157a1d141be924d24ce)) (q (ReplayFast.packedGroup 6 0x2c3c58a8acd161205bc24e86d71ea5035e0488507250503062d385d681572c3455d825915b502765518a8d16061f345634017898e1ef2005c007001600bc055809d15d62b842a880c124fe2ba42ce8747148a13a477c837d23562b7c254844b037a038c5788aaf002e2b3c10f884b10a21e941c28c5d102e1f6446e869d24b903062a88ae1153603045748a4523562b7c25483db08962ca407191990925030606b84e8813b0274055c73f09d102762bc8aaf148a039457084a1089615448d586e515be2bc4567402f800e4c4c005800715ca2b840178a850b3e13048d592830aca2b7c57183b9013a2bac158844b07b612747ab905503b62aba04ecae115ca4a0c2b28ae323562b7c1dc84c104c61b94567817b02de0ac412b83db1e7900be260802f0b524c42017d2bf15d62b840178ae90b3a130457291ab25060a5c56f8565155e0f6c24e8ae3075a0562017d2bf15d61d1c483847525064bdc7df85b915c615240a386d501822b92005c007013a002c0d48a48801713a408b85a9248e15448d58819093a112c005859d01561594951803d0f12039c1b180e91eae00ba074c21f03b60924047824481cf1e241a481a90b3a1d1422583db093a239c51e8679258e0ecc46388cf0d421a7c424881b108a124c26484cb254a03a407383bb077a0eaa055c59d0e8a112c8d5881907b616a492380ab075a0ee408e803d0f12418497f9117107e007400880270146209208ec5a9248e46ac2bc86e5097a00bc07a817b1e7a3b940729152822f49fc06b40c38152022a055c1a914950276003809d2566069454492bf16024a5c54f85a9098246ac941856110320eb457d83db01560e543c48aff05360d9c29481871566008c00e80eb01f2445c77040ab95f60f6c0618ab303b64234810906107221014822873721310276003809d252e13048d592830aca0ac440c80ab0772045c1cb82b4822f4a5c9418565015646ac40c83b909820472055c1a51515027600384c123564a0c40c85610aca045c128849d013a02b409080ab03b60ac42f4873709be0e5c29f412186e212742258281027d02768d58819093a112c94185610af21b94055809d034a03ac5788a8c822f4a0c2b285612356206426092bf075a04841c78397072a045c3a3878908961274096813f024e2c345838abb07b605661dc81db20a9049e2d4856509820a6c1b38127156904fe35180eb0b8504b61578aa6824f0ee40c3903a822f2064587858507b6127482a90ef0dc2045a090d2bf250615942b091ab09820484093849d20da0ee455a8b0303b61172093c37108961274351834e8243161408ec49d20d9045e79f819f1dcd030e10d828103cd02b60d28a928157069453f409d834a2a0a030c30d159900f60d48a52805f06a451f40278b2e112c24e83c880172ba40d48a50800f002c57e8007149e01741ac8027162200bc552928d162612449458ad915720a1c0ef8c430ff21b6a017d2430e3e2ae2013c00b000e01741ac8061149e2bf43a492630636439c97b8ab906723efc55280a306f2086c04e8283004e04fc1a1838318562c4a013d2c90cea0c6c552874906b20dfc01882dd06862c4c564828f0e8e33da003c00b15fa253c013802f06ae4a34589837d092215cc9268c972516024456c8a8f15920cbc1988ab9060a0d4c14881df0f4e2c1405580ad1616157c351800705d21dea003c59d0e8a1bec18f80c30e721b5463081c101d61a8c225829106fa231c46687cf1092204c4028dfd092a126410e8c9f056605b424e803d000d030e32d80b30c2d02b61488ce904b6236a055c49115b22ae40ef837d06ae112c35180eb04ce1fcc3fb87f5101a211c1738495093223745828ab903be33843bd8b0b0dfe157c30f8fd107ee3da2017cafd0b3a1d440058aa50cf20d44926809115920c1418a8ad906ea030c13f8ab9070201f49218a8f064e0ca422580ad0f9a2c140658b13021e1aac3538177005e23643e38841031e119c2328147015500be35386ab02ee1a74670877b16161bec2af85e3005e1984053410f96b2223c32d86be81971ab43c2870f16b1030e14881c906a219e42ce874525ba086c55c807d151e112c05687cd1de2030c58281470fd21fb4402881f193e119c23286d501570edc24e85150ace2bca013c00b16220d6c87f8331004e1a441cd87fb18c1009e0058b11259e2c4c3a390ff06fe2b641b49263157203ec1c68afd154a086c01392cd249a1e445828ac911ca0a343ed81b4804f2a949318ab906b649345648cdd04a9002e53b800b15fa02ac588859d15ce22a41b180c51a5e264c0ca8b05028e009c1cb839101962b641098ac9050a2ae486c812701de0f94096806d0eed032e5738027001622a407882851571009e00588a915ce0dbc062836301562c441a48afd0b3a009c86c80f102d619d458987890ebe2eec445402795ce0dbc0558b1106922ae40138b130f12032c5dd839910421a8c94d40cb804e2c4c57380ab16221e2455c8afd0b3a002c454836f0692032c182830d159203141b187450c8a1a8c1d987790cea236446e824d0fea086419882230f36025c18e40cb81562c4457e859d001622a4573836f1a5e2c140628349073209f44118ac911920c4c065864519963a041eb845f2001009e55c800b11522b9c4c98571018a0d8c0ca8ab115b203ac013839503be) (ReplayFast.packedGroup 6 0x144a12ec29506560004167425b91422bac3c68b1484af207430a4253878e12cc21f425187f6423a125c73105a5084e03680868303084c0e0924d0b8234ec14981bd10fe092c0d68ae115c62ba4263818111422bac0818acf02de0aec0b541819a7617040de81ad15c218ac149887f035a2b8c28d85c1029e34ec0de8ae1020605ec567816f030212fc24f8f5484972edc149424995b61e1c56e424581c642ba11fc73b0e7a19942b5423b834e2a3211acb0d0f0e2c3a109d24d0425089e36186c50443196c0204213842608760d68ae48427084c0074215843609fc96c42138b8206f469d409b8136007a0eac2990e2211dc24786a50c5200943308738839b1acc32186c6838f04cc93d8136838723b469d41c1955649340d68aae82071c8408141bd91da22a20dac3db210105460eb815117f106a65668787159506862588662833703243498d8f02a5064e02191a2831f1c044f288650a55061e3868c6c830b12e40648693111a054a0b6c4b9018e04ca08bc041022d05ae1bc927082c318b413a415f86b234620acc4b91a4104fe1be87450ef20ecc46c822f0f3504ee0ea8a2d15a244d435f412f83da2b44364412d84063aea093c34d0e8a23243ac412188920edc1804117890244c41e58442820b04146f78fc304063daa06cc0e901b1043e19391ba82172cec59c4105820a07dc1078e04820b3fdc0fa8e5e81d303a42ff827881d3100c20784111c51039e7238d5907fa38d206ccd431c89030e02983d28183394c85582031fe102fe5b28da68173004c008812e815f004c4c840ab810a020c00f40a98022057a003c34b0436001a04ec30d067500362d8868f0eca1b7c96883250d2a003405c8c0b004902667ec92ed206d00be01792d30009022e5a28130805f00bc45440738cfe1a2403980af073d00be1df802e80ab02fc02a408186f64bd202ac48109060f34227801e80a30fb4040402787121a540138161064e014409d82270049014636f913c804f17d43588534802f483c181400ba476052c3e440078d463d92002c0070016027400280171492068c39f8a88802f0014013805101ae005c02a85610bb202641c092432516024419480a9062a022a04cc00511be009c07391ab10320ee400b805101ae03d409380e306ae325c1988249011e01fc6dd4055a4c649fc0934017804e014406b800511be039c2dc8a3b00aa03a48d58819002e4a2c0d98a3d0f9a290200bc49d1476237c8b48017148602a41ab8c9701224934198813e80ab498c93f897b018203d48578a3f01b202a435b86a31cd501464198004804f1cfc0024017949642bc51f844b2336009a002c00515f629240d181171511001600b838d00a20e8c055800506ae325c945809106620dfc07a80e302f646ac2b288190492023c7da807f00aa36cc39485211b8900160558005002e168c04c80d700a21d4405481270702490c04883290aca0c542ec808b8116043a055c005002e168c04c80d7071a01441d180ab192e4a2c1bf8a3f04b2290a055c0170b46112c002809901ae0e3402883a30b3a03640548a3d0cf246ac2b29233103215ec24e83db1a663d5c36a8a3f0a8e143c0ed91051d3902668a2928d01864782028c005002e4b34074400580fa0d642c7812d000a0484071859d2356499c40c84a9089606f45788aac800b04b403e800524fe325c1bf80aa800b0564096807d225a005c62c8005057e2a9a002c359225a25ec00284f9020a02642ec810b09761aec2c58819222e01420acc07d002e29448578104825b005c03e80f510fe163c68981cd157a294c5668379020a2c543a2871f069a2aa464b809106fe0c140bd8add02de0a4412984d4820b01f407a8359225a49fc4bd800509f2316404c85d909761aec2c58819222e041200bc017149204b40d18a88825b005c57d811780fa0d646898ab3160209649338ad2802f005c08b838d0746039c263812d02b20d5c64b928b066203d48d588190492023c1dc807f1b76042c70441598b3a1d1405481a3094229f433c87bc825b005c08b80e7147646ac40c83b9025a0d5c64b8491012249341988a43027f0c1492c8a40825b28ec06c80a9147a1f345208355062e362c933817b22a639b208bc38d07461674896924100fa0d640518147022e04848d58819025a06f455a412d898e15341dc84ef10b621140134121947e09649338a42822f344c03e81cd157a2c24529844b0e3e131c3428aa90fa2325c26a837f15b9005e08b812101d2498c93f897b015219d40738127149a165c3a38017093612748d48818824f068c10a8a7e824303a494780d6822f01f42c78121022e294458387bf1575048668981171629005e00b8a4a823b05bc54140e994a2068c54840e79496068c54540d794a6068c549409d800e4c4c005800701ae4a0c0488735000a0c543978565249a0fa440c817b013a2bec57f8af9158a2b4c36b816f1eb10276260928301221cdc36286c70e6a001418a872f0aca49343b78305013a0d5c64b929725160af419880ab0bfa070c0738a8d16062b5c92c8ac681cf1674225849d07b63d5c163908a813b1304362869d0ede14f41c0807d2486027419480df02663bdc618409d81ce430c04e8b0c81cf2b6c54c8ad5157e1f3454140d78016001c04892830982035c1f4924d0aca1cd439783151032155c0bd8add1602)))) (q (q (q (ReplayFast.packedGroup 6 0x1cc4198007022502f636b82b71012201442788cd059a116c1db8675046d01ce2e088a900e602f400783bf04b5002e0e4800a817b01cc003822480e7001c05e8073043902f62e080bd001e03e613d8325076102f6003827280e711dc13d832f064a0aec0398c9b0bf502561a6827f0392086c3a2837305220c2496e87531029015e1ab84b924e6032434987dd04462e6c363839d01fe0732003c09504de025402b80bd19a2001c93181bf034e2a4c541825914fd001e04a80bd24c6015c04a80bd19a24b3c0d38a9315062a0453f800714f9002e1488309001503765548787154d032e02080ca817b025402b81a7017900b654a802d1551032e36186c70d4a040205ec5c901ba024418a8383240204ac9468327068a0ca40658bc7017a12e40ac868105721984399913d004902f65448a9115022a0c53e866714fd0256149805780ae4b242da87490306146c2e080951a260bbc8799205259a027e65781410afd02560d68057077e4bdc0a390e701464b2433a8fbf0daa146c2e08ae10b2621f4571814f03a1015e04a805721ea096a02bc057012a096c2b98649012a096c1ac9267049205bc28d817b0ae6015c0c0815f22060cd404881830b82181c2a780bd0ad61cdc2d78cab033214f42df84fb08e2027c35f40bd9e623c7c0f882071e522cbc6ec4095812a015c08b815b0972031c05e8133032a03e20adc6650972031c16083c70ace4524129806f0a0a160a08bc0950972031c0ad87a1064e0c9419481570d0205dc89e811682b7146c2e0856b1a26025402b818109721e8416283250ada055c1f581b52619055e3878c0a812b06b468982b500ae2abc5748ae10e8a025433280eb0896055c56791b30e2619b434e86a5059208c44258cf115c5055e07584d50faa1e9432582c8812b344c5748057155e0ad46898ae115be129c3a2851b01d6112c1ed8af109262b3c425885123662ac4389866d102e1f642b883e302d6264c2918a9b211619e42d64057835a02543c286fb0d5a01f428d82272586013416b81db099a2b8402b8acf15be055c225816f0a9e0f6c578852d1e92037c433872f0e4e09dc43f880f1e723d340ee8ac1054a0bb20abc51b0b8215ac0a78acf15be05bc3914095835a01f412d836700fa146c2e08c77055202540a7817b159e0c2c0b781db0ad61c8c56f4021a5f200a2006c029001a008487a826f0ca904c60648246823b060432a4021805217040de81ad158100360068091062a0a8c0148159030a43d428d802102f6072479181a7023900b617d8a98801b00a40ab800d05260b140a38131051e063c162815b018e12e409b8195005a113c133808c82af00a414987a1065a0b140a392f90972146c2e08131051e063c0ab8195818e12e40b68069026d063e0d68ae282af16cc0638183005a055c227805508fe099c2df87ae826306b45744099835a2a6a014c099006200a400781139a2608ea04cc099034e00c40898029001e4b0c9468d1302f6047416e82cf097e3d5204cc1a70062044c014928d1a26008453f82dd059e12fc13f9024806300a40078031047615cc03e924d02be2a8c55b8255158d00c60d38029012249341828315026215cc0af807d00622b340e08abf152e077c380809880630c14018413195262a041758a82822700a493192cf0302044c0e08ac506662b32089c02924c64b3c0078113156e0afc1998b0e822700a4048830521fe0dfc198926303024b3c1ad82b319ba00c601882eb155a095454c4031957a09545544029835a2b8416385c11152063c01886ad02262ba40148a9b052e0134986402982262ba40148195158100c60d682c715c217044548181155e2b041748a9b00622ba409888c70f9e212424f80eb089608e4957816a806306b4557818f0b8222a4163818115820ba454d821b06960de4570800f21ce0d9c2da8031014643ec0bd8acf0cea05bc1488a2518fe207c19142e9878a0654574418f85d206b4570859315d60b1c2e088a905fa2ba40c780bb15362b041a582970cf24c341d984bf0cca1a743608ad105f1063e16380f11a5e063a17ec1ad058e17044548367055231dc0c7cacf031e2b8a174c1ad0c79065606283631a5e06545718147051d0b760078a89151a29f45488297150d0b3e24f8a88839b12e434981cd0cf90b2e349815302b203248a741b58a9e06d2163c00f15c901562d5805485870e1497e42bf801e2bea081c6e5020508561b98214833712e40cd41a18d160682074c54901d105660c2815885771c2c1cf42b58b2a0012095c5eb02550606151818085670d9465342b18356069c52a42af8356069c52c409984fe026214dc34b03920a6a153c8ad17950a6e1848c9e83cf09fc0f342978a9e08e2113c4b90d5a1e143848226836b128c0da412f839204ba147c54b08a90a3622885b68387128c40c40bb817606b4137828d038621fc54d8ae115d2003c6bd8238851b0a4c137c35505460c5c8be8180817709bc0d685f9051a070c43f8aeb001e2b8c05d8ae5031e2b3a146c5f90525063e0b7818e84fb1ab43614273961a1e345724225961e1e2c572413188c62b82076c62d0f2502ee376876d06c20a5418982cf0c4a0c4c14a86ed06c22db202bc36f06ea2b3a00fc0a1015612cc09880ef00ae007a050c22501da113c05d80a084cf12cc8a442658f3219c212bc61504ae) (ReplayFast.packedGroup 6 0x31c52982a305b216a4923858f02f605bc03e84b501c603d475c42a3800a42f489680c70b52344c03e844d096a09142c792d715ba2a645568a4304361a8c14180810fee46a442382a1892e206214dc13501d1005600a801d011907de0fb881881330264223881884df001c137400180020f9c299846917d50a5e311916285270b941719268846737941198da483ef07dc46b8e1707f640e20fac1f502b5039e22280e684e7077490940cd88820332137cbb700b9098e25a930e83ab15840ea42358e2217942a042298ac215420cec6930439052e1f185f70bea445c00d801d09ad036e9698004815f02bc3478004815f4b2413980af0d7e196c33085a7244a43ec36f873106520094339857d0ba902be3a880af035d035608e814f0296063a05fc0bf166502be14985d9015e1ad43989224815f02bc1ea8004819b035440c40af852603342b486df0dd23ec439a872704de159493f85e70e9222cc36380250aee19d434787631a9e098c0c6881901aa023c11a82ff015e023400d801d04520a841a18091071502be009819d015e036a11ac0f304690a4e3a881af051f12d40024279a5924894139c00700b909be37483b484cf0f4c31383d081cf039c40c407790de0bc403b8c2f0d8906a61f681a884bf3dec3a98f7e848f0d241a88106835f091c0858005035e0efc08e41af800a4b4c0d7815a848f042c11dc00701d108e65b380ca80530a4440a829b043200a440040e781ce08ec11c82471c6d0576048838107420c9c26092830e5e1cdc39a86c50d8e1aac00286af02ba010212dc0bd0c61074e0e991af008e04da129c5e3053e05e200bc385002d094622c912122a206a20ddc4010376014c7d542498e0617520fbd03b20820fd470d40d98e8e1d1406c40a18142041a0fac30d029d03362dc8561019904b60968dc31daa07d4764412d825a36dc0fb8db4825b083c096420384063fac0fa8f9e8407083c1018f5e848f08ec1fc8e50848307b47318ce51bf508ee0738239081e0fdc71c42398826104412840e781ce356420a83ff210508de2138f88846b2b0c8e280d483732ba456086d715c502e62b2856922c602e490940d5846a11f40dc80d4846b11f411a840707de38e211ace2907f64162112c575117105560aa8478843b12d436342078362048412081b483cf42f402e41df81d606c20eec61d0c461b1a0e8c0c90d264c220e6c4350092484a0e0c407038100be3ab83e2800f001c0174005800e00120e1c00706210706003852e837f001c68641bd800e29d20dac007154906c60038ab8835b001c2aa41ab800e15620d4c0070959069e003878e8333001c2ad4197800e2d520cac00716dd063e0038b048307001c5af4181800e2dd20afc00716c1056e0038ae6829f001c5644141800e2d2a098c007169d04be0038b508257001c5854127800e2b62090c007162504760038a8e8217001c5884107800e2c9a07fc007166d03e60038b1c81d3001c52740dd800e2d0206cc00716f101ae03c806b088103362d385d0817b1d343a780248177077c0b78f24805305bc3e7880b005101d603a913e8143001c085409981b203a404c8279080e41ba04cc4131a9500c60038b2703922d2a014c4d519020b9a010c34d0e8a0a4461284d4801b0384006400f8b321b5c42b81270d0a048427a400d86f20d343a2816f05221c0426a90c30fa21f543e9879b0fea203412f88888017086c4434007835a069c005800f004235cc0068655000e00a409880ba801b0a8c0038d730052008400684b90226056411d8a7d039207b42e284a31f7a158c40c4021830229fc08e8d73000e00a40c28a7d02b20952007c2930017003c03e8d3b000e00a416281470f420d141928327217a003c05088ed018e002c0108ac1013212e40ca816d019a037c571875d0dae231c46687cf11aa201409781c90536171405e8acf060a44e2007c0210062037400790bd0cf603fc06e80f90436001c0f3400f81ba0d64007818103562902007c0f9001e1d4427b81ab000e499c521830905d500c60c08ac1000e34ec0148aaf0062041c571815b0385041e00580070ee60082018cd3b000e00a40c084b9000e34ec01490bd018e04bc54d400b80162baa010c1ab00421974010800b000e041c96980311475041e14980218042041c06e8a50820f2ba4010c021020d045e02080250cc21b02089c0c9055903e6329800b835a045c00381130052002c2e080f8822f044c003800b001a2b92089c00b1a750086003802081ff06ac51f40dd800e43d4014400b9a2620cc0038d73001a08ea003c0dd001617e4003400b84de03fc00581a881ff001c07f807d0301001e0d5800b000e290207fc00b000e0fc4157400b8356002c00380ff020f041c19c40ff81fe001c2dd400b800e2bb400581170546001c08982b0801706ac1a5812b022e001c5248a3b19a24b34521800b149504ae08b92d3000e2bb208bc0ff000e06c2089cc9706620aca083c0230a510406035817881ff037400380ff020e35ca07fc0dd251a001c0d580ff06b201f49338a4314a228f404a8a3e81ff001c6b940dd800e34ea04fc16f159d01ce8d7916f032d001e0398007001e4b4c25c80ff0b9249340c2815903da06a40e480dc800f03fc039800702024b342fc87490b8208ec0c192c90b6a439c04f92f6820303fc003823481ff)) (q (ReplayFast.packedGroup 6 0x6602c81ed00de046400c91a901d1006602f8f7700de3dc401d805903da116403a8ef50232028c030813300d23dcc21f82cf00323c640948064803301bc167804500b207b422c803b00c204f400c822d01262fdc7ad8067056e20dc87c87b7057e02c426c8189183901a602c806f1ee207b408c842904a23de2030c05903da01bc02f8f770a36064403081251ce201a47b8803b08b201d477a8f151e32147c7b98429234a3de47ad863501a101d6272819921da0afa034c0590a36064403081251ce201bc02f8f77083a3dcc28f8f191e2a3bd40c58005058a073408e406180b2146c0c8806900c20124043406180b206f47b781c51e3201dc7ad851b032201840f08f730c7601d47be41e180b207b40378f7103c239c40308f73085203447bc4061837a01847b741e180b2146c7618190838b01bc02f8f770a3e3dcc214841d1d9a016428d83de837b016428d819103da01bc02f8f7703c23dcc214841d00ea3de47b88f7d037a18bc0688ef51ce2071478c83f31d990786182805f1eee147c78c806f0a3a3e0444c866503ad016602c806f0966001202cc05f1eee01bc21d8f7900b23dbc2178f7104023d6c0de8ef5008a084a02cc06f097e01bc2118f7300c2016421d8f79085e3dc430786ea80b301bc21d8f7908463dcc319842f1ee2017c7bb8895112643e48ad8827056e3bd402c851880c3017c7bb851b0a3e078402f8f770a3a147c0308f8083c32f3478c406f80be3ddc0378f730a120a942ee8f7903da3dc412f8978811316e45f5406f915607840f6806f00be3ddc2f586471ef20acc7b8804901120f4a0f0c05f1eee08d411e8f710c363de20e6c05f095e00120cfcfa91795065e3968f78825348a40d5411b8e523dfa031c4e3135e43b40cc406185ea3c6202fc06300be10e46ef80611ef210ac7b880370c1e107c7b9863305822254088d0f90576114c002405f80c615a4031805f1ee6109c6ef81ed00c22f2c0888ebd02120a6a088c1ef0d89017e02f8f7103da01841ec80cd02220644094811b1ce104a6030853b1ef104462b1806280bf018c0308f790866377c02f82171edd017e03184331bbe10647b9805f00c23de4319872f0ac61cd47c08f7f0c1a0b04449915b056e149478c883b1795018e0318061179601847bc80631bbe22740cb406380c23de40318f5b0cde07347b84063833e146c0308f790c6a04441378f6f0e5e1cd42af8f811efe1b2c1148f1900c60b9438388bf0f860784047812909723af41d782611ee23df401a83211ee508a62af811100c23de429b8f73006a3dc411483ae833f01847bc82371ee600d47b881110092121c7d68ebd033e3c62088c06102223de2137c0611ef209bc088c11103d909be18280611ef209bc7b880351ee647440eb426f800a0c1403080490bbe075a044c4b9011108a602484b922ad073601a8197a3a23dca088c1cb09c23dc48f18f7280c301847b981111bbe10f40cb822903da266c7b881cd0092157485981908453065c0888ddf087a01847b987370122001425b87df0451065e0888ddf032e10f4002825f8972023a0cbc7370222377c21e80611ee607b44cd8f7123963dfc41a8ef51ede0b4c155814e82231cc4088819703da01847b9843713423dc4002847305ae053c137810b04be3e0a16bcf7f032e07b40308f73086e26847b888351dea0aac39b8f6e8223065c0f680611ee610dc4d08f71215a39c441a8ef51196062c0888005096e28ea0cbc0611ee60ab42188f71023e065a167c6390c8207067be81ef1eb5065e0e08f7b0d6a12247be4061884a01847658ddf032e07b41588f710c3a15842b28863034f00449094197a3863c64595819f1d7901868e18f190c8e109439b872b0e623e0c7b78f811efe0b8436580611efa1ad412f81ae80c31a7431b8771005e1c140cb88b705fe238c3da81a70a4e0182054c2a3056a3de40548f70826b3e2437081348173169425b90fd0906188c05c416b8aca15a49554081843605ac96d8080859b46ac0744149930244ec0a490fc83071934762418183021e240c142c989c200d483441f1a03e3fac0f88f9e82cf059c15c823d046a0b1e7f1901503e23e5a160c3ed0cb106ae1f681aa857f0fb41e042bb87da0f0a0ccc3ed03310ade1f683dc856b102c40c42b38812206203fc07f10310ac62038818855f0ffc40c42ad87f62062152c3f710310a8e20a881884f7104c40c402186ea0082089c3b118e1015e089805684a3101412841c1806e07020c9c1250325073630e81cc848b179c137413f86a204fa0a8c34d0c01034e2d488cb008a2092054c61d0185007600e80a880f3054406985610e22491c12285f100f246ac7d94235880620620a8d30702a107a60a7809d036905d60ba80ef03c6005a0eac22d243103e62cc85a101f105464198151115242f400241518e420754419831903aa16f4388847703d2123c13d86a5065e05443328661004a13442f187310469075641981d5054a09ec19282a2854b07544198c7085470ec400242498aa24bac27b421f843e0d5c1c08342848b16e4124416f800a12d415282ad05460b64002912d018e16a403e844d01ea09142c7817b02de3ae2152c2a5054644b400280c70b5201f42268a3f04b2163a156d1a90553129440c42a5a25a00140638d1314a60a9425291ab10310a96689912d000a) (ReplayFast.packedGroup 6 0x6d48b4805d01020a0c8cb4081815203a402892d30216068c08e90bd036a0d44056805b06fa038c06c812700ba465c351800b84360204149800a80bb02a403e805c815b0a3c05480e9034604746898c70815312e400240a381420a2400181c9012604c204dc223012e093a04ac0c5115101ee1c8807a812704bc3c48140810f019c145800280f741141cb8079a0060e548104077812e0c0a033c14f039206d2032c06500cd01d62d7918d016d01a60349010805300a4836406780ce419a037c53924c101a670689a12035019e84289a11c910196032899b055a38aa032d05b056238ea01ec2c7133607c200dc0c30a1617ac01e801b222900ae1a48789005501860308e5280c71cdc1254061855a4242013c4b7058a031c013405f80be266c1568e3280bf390c1589060803300648448e4b134241a2026d0a305623972025c1cb13e23922022c0451ca638ac1598e5c808b011483882a320ed01164f882b52155006600c905d055a38ba00cc2b1003100f62f683cb08a100b6823903b006a4102014ce4f13424232006c005000e4b5400292d3001a00a4586400d80520014969800709ee05740069169249a2adc551813b15ae2b1c04a82548053493401e8007005a05740148aab22d2096455f402d800e001425a85d9044a02448b491a90e6e1f7c047819d043a1b140a4868b1f620334022847b0022342407e8c2f147a080c1198bca8053001402b8007000a12d4112814902ba024418285d902de0fa48b48737017204d4016821d08f6072406681930321003634980c909da1aba003d169024e04ac003800d0361001e12c8006801b01341c0814d029e45a4093800706ee012c0da80db02160d443a2812b001a063c0e483090dae00a2026d169024e0e040a6814f052204ac0038701009606d406d810b06a205ec0df804d0d3a430c7b28c9d01be3242026c0050972053c0da812b009a1b143ef81db226a072478d404b82564a341ab80050242499c1d3924d024e0614074804b248606c2025c6a301ca338442682a0801b04ac02e92cd10fe053c0749169024e042c003804b03620a1c00640278b4a175c11285d9173643f4029816a80431dbc007c03d000e4b540024007807a017c0da8027000e31c40d8800701d202bc085828301c20e0c07a814d22d23b7c0a78095024d001e0d8821b00f204ac003810b001e0e0c0a6814f03be00840b48126801f056c030814f03620a04003810b04360de403c812b000a12e40ef8021024e1c4c33691b302fe032c34e818704d2063c45487f1098e0b140638147001d01860d8828100f204ac081817b024e06fc0ef8eb725d202ea013c005044e0014013810b071201e409580e918e21e540a691690d5a053c09380e316b20864010405f807a001402f83250706044a02fc00500be07440a98157097208e4634405f83ce001201ec03d0242098c002403d80b62bac01e8121000a016c57584f30159016e02f8abd00b62aa40908005096a018456e90bf159a348402cc27f00b10186090805f157a03ac02d8aa9000a230c58784d50faa1fd410a405b80b6017e090815d00bd016e02d80050242169403084b70192476c0e340618242017e0b780d680b71a4c002405180a2130a02cc1c9000501462588004809701f4638404581ce03342b29212806f38c44cd8e40805f41ac84589a11c99006671f899b1c95000e00c8ddf00063dbc01782171ef100be0018f6f0032377c0228f1900b6017c7bb802f1f023b340e182e11ee601640d5841b084221a44398f7103da1f043d9803703fe22940b880511eb63bd409c8115021201ec7388ebd0096026a02cc05f1eee00646ef802f1f02070c7b980031ede4744288402f80063dbc00c8ddf00be3ddc0ff8f5b0cca0abc7f68f72800700646ef805f1eee000c1518f790e5a017c0228f191d9a3e0400c8ddf1eee000c1518f7900b23dcc323827103da1ae435d87331efa3dec7bf8f83005e02bc31b86690c221d4c365877114660ea2001c0191bbe01647b9805f1eee018400c80591ee6011478c805f0006067c76640038032377c0018ef500b23dcc0228f1900be3ddc0d588690f82019c990400380b23dcc00c8ddf008a3c6402f8f7700ca3de41518003082e3dc401b860f00c63b340d5811110d5018e0328f7900be3ddc00c8ddf00b23dcc1518003082e3dc4031811a8007006403280591ee607b40cf80191bbe017c7bb80651ef20a8c02c8f73008a3c6476681ab10d221cc3e087b30005019e16c82a6800700646ef805f1eee3de4151805b023e01445e5800300f622b42a982d91d9a05c2032c0591ee6017c7bb80191bbe011478c8243190a019413882b5015207b47b8861d0a1a014c2348f7f1d82484c7ad84d90a1613fc7c08ecd0d9618fc17281ad03f21c1a032c0591ee600646ef805f1eee018620d8f7100c60b5202cc0191bbe011478c805b00be3ddc157851f038606ac7c0886922b60adc3198196808b00ec7bc80191bbe017c7bb8045007619947bc4045855e3afc7b9403b8032377c02f8f770cae2f2c10b88991ede3e043f081c31ee500660378019083a3dcc21a8f790c66018402c81ed00be3ddc0d5886922b6122c15b8ebd0912019c0e0401980c201640f6806f00be3ddc00c80fb000a06ac229886d10a606a200cc0191ce201640f6803b1d86048a01dc2cd00dd))) (q (q (ReplayFast.packedGroup 6 0x1e603c8f12811313847a14035a03600d4808407ba14a0b2484440799e1a00d4783402780f601e2001c0270005021e0b58002810b052400140838112000a040c0d3000501f6461800280ef43f4001407584ce000a039c1bb000501c60ae800280d708940014067a466000a02fc8cb000501762dc800280b7173400140598aba000a02bc5610005015625a80028093176400140418bae000a01dc5d5000500c62e780028057169400140259f4e000a011c7df003d00862b28002803f003454681a515c900769418002802f15a4001400b851e000a003cf3f1e8e00d47a84003801603a40548007002e000c04a81368007002c0748017000606140024003800e01cc00b835d0006002c07480a9052a083418981cf003a00843328083004a026c011801f0bfa1b8c0c3870d0d8201ac17f4023800608342df800b01d2005c1ae8313052a073c04d927303e608ec2fa871705fe12148ce817902860cd416880230de60554146401f802e001c005801f01d1009600580e90042020c001801701520092010c01d002e0c4c0be8295039e0d74010402583d622ec2fb85f28043005c003800b01d2471c046806d01360bfc38b870d003f02cc04a824c803b005c189817d003a02348e2806d1055007618986650101005e00b80070159005e0108017000e000c00580e901520374083814100b22b4489a86c6802f001c0fa81af0006048401581b0800f0014926800b01d2000c0ac80570362053c02c81b48007002c07480a9002e09f400f9169036601f402d8007035e049c002814f02b21b1c3618185023a0a441bb8309016e1a740da80670b421c2c2688003027e02e436a87530dae0a7c7c6818f0e6e015400e91f2803f002c07481af003e1a7400282cb048e003c0ad83710f124b940d288e1023a1ea447681f50061007e00580e901521b0c00bc017003e0034039401f802e06bc00580e9015201cc03e811d0b420d4c0d98675031a007c18280250daa1ccc31087610d8a22cc05388cd0d5605dc3a686cf100a035410f830f11e2053a012c01f002e002c07480a900e60e0433a818d004a00ec27386c5066e0ca4330865b0e5a0c7c12d403b804a157c33586b50e72134c0024025802e002c07480a900e601f41c081b3035e03540b18c97061e074c0c7814f0dae1ff200fc017012201ca00bc01703ca009400580e922d206bc02e834906de012433a801f0082332c01d805e8083002c07481af0b3203e407880fe803f06bc02e834906de012400f801703c607941c286750456017c665875b258e166436a8195016a010414e82530add017e8b488d30f5200c40fa9169015901768b4815a8093005c0f2800b01d245a41c28675031a02a40248295010e017402f86c480bb198402e825a80bf45a400b804900be19d40c6826d065601761af88a880934b0c00591690476007c02480a1035e024c568809d02b5007e00b800b01d245a496182f306260bc400f86650e6e017401d800b047606bc0498ad10142028c0e491d1242a14040af405d802e0c140f29169035e19d40248025048e056c1b78031104623246658599031d012600580e922d200ee07888a8806302c41cc4025830e0104002401f802e002c07480a90d8a07bc8b488a902da001200bc00b01d2030c05d866b0d6a025c00b8175003e4c6c012855f01860c4c05d86ab002e002c074916925861ad43358097003e05d498d80250e6a145c0598ad1008202a46a780cd011a48740218031021e0292018c1af001603a4054823b04ae0ae40518093030200f401886d7059200ec0fe8f5e804b0c4c00580e901524854073826b238a01240b3401f802e002c07480c3017619ac35a80970d560c4c1c280a90476158c118873900ba0a741818173003e026404281d50155007e189800b01d202a48948b4518d2007c0288da6802f002c07492c3018602ec33586b5012e1aac1c28675031a02a42df8017046201d401280bd053a0c0c03586cd0e6a02fc2368b3280d7002c074829f04a60404038808b00d501d60d08004802f002c0749169018602ec33586b5012e1aac1c280a903b601dc2b58187004a077406691c7021e005c0778075115101de39c80e70c42471c012829d00ed025e00580e901521c64397809703ba18941f981668177030c00580e9015202ec39686c48177031400580e9070a09d419b80c301520c0c05d86c5070a1ccc28b80c68177002c074827701de09d419b8179028602ec39986d3018d0316005838504ea0ca487191690476044c44740c381861c5c35582c281870e1406280c3018f198435a816081870e1406280c3017503163868ca28187029c31281d68177002c07480a90d8902b605688a881730d343a28815045e054205bc6610cb6088405380ed022d02c614481b480e722a4058815b001603a400285b311da42f403981e8816322a418c80ad86be044c002408786261c343718299030e08fa040c7190b0d0176676873880570a14015405180920172005c02101020484057810b0f12056c0288087036203ec8b48127000a002c0da83a7249a1a4c15e82a9019e16240ec81b680171a8c071837d0e8e0d44141800a810f001420681b3036a34840434081800a03ec8c581e70bb60d64921820680bf1d3c19f8341065a0c4c0a2825c8053017c014405d809e04da028c0a900a203a40d1811d217a) (ReplayFast.packedGroup 5 0xb60058021002e00b41398031809e014c02f402d812213a400b802100a209ca012c1cb13363d2a00dc089000d004602b8011006200447d680330306009401a801b004200b417887350a663ebc000827904ca0414120812d0ea60434528403580420044012801b0a6600d402780f7242617bc2f585ed0a620b7c17b820a806b0044018c00500d600ac01884828067004435e803181e6021a012c05702f5006e0088fad0042004e09b804f04e5004601891c50066010c01091c70a6e0074009846f006a005416d91c5008e010c04080108027004c03881c68023004415c8bf5007d0046012801105e2006c01e81cb09c23e42012c391040a2a140c58024806b00dc03c4033a28200c656180cc805b00c4049802d055a3982018d0a7211a2274727402d89c2024a008c01100590026054800900d10076054801d0069009673b81cb1ce50076045899b0396407a00dc20900790046008899b0396410a008d03d09c240e2004c00913360ac470540099c120ab4807400180120004005806500223c740158d7f009e006a008c00b0022007415682af0042428200ec0110002002c842827100420182008c0011c76002c72482a500c200240328011009e00846bf4011802200ac005801b97360102008c001001601940048e3b1c920a9403080211e3900260058001001238ec72484e11cb90026004827b055a4252004d0a3113a4212000c00900020edc0088045003a016c018801b1762015402b80670295006e4f891d100350076008800100960132008cf8b00ba004401d802b0009004602b8f8a8003000401291d10022006e7fa81fb2059004601c801b000200cc0048f8b2236004400e8d7e8073006c000907700fa3e2a00dc0010066009400491d100363f940fd90168037133c02e801b00ea004c0089115095617ac1e784fd00e500ce6be8d2d0c3a00ca012c0011c56397430e8647004a16041e940258c3a2ec40048f8b22360044909801d810611a4012400180b238ac04a8e53047a39245d88009000200e427f801d0ca2498400d9115002201d200ec02b08d201ba000c0951ca608f4724801d0cae002404b802b23a2026402e800111e9026612490ef0a42376a04bc65707ce474447a409580ae025a02cc0590129006e00d8f7480b30a8c32b8059013222440604099854609ec02c90a100120174000820f1f6d016613d800b012e0164299820f03d9025e010911707c617ac0d3409584f6002c8334037806e13840e58f04806f3c3c4cd8f0a805f00bc01b82b1055a417a01ac0a9006a408a049d09904f6390a03dc07b0126072c4cd90968127417427090788117404480a84e1201d)) (q (ReplayFast.packedGroup 3 0x4234844908b09d61dc4786908700661ad457487532109002602b8001001e005c00d8f8b005a00243c4808f0051002604880570002154400d8057002e3e2c0578a51011e1f7c154807f1c69000602b801700363e2c00280030002008c0134001802e0014010819b003602bc001800f00ae3e2c3958731005a02445728ae90fbe000400a90a9183a018c0dc81651e2100060fb8019005e00a400487530ee2084400086b51c79006e00b8057005a006c066889117f1006e00d802d000a00ac020806b0c321a4c036808503ad006e00b801b0086023200dc005005a01ac03b4007800e009400d8f3c806700841228fbf02c5) (q (ReplayFast.packedGroup 2 0x1cdc00b8057004200340028237000602bc03d801d0046002400f8007002a0e5c0dc8313013d0056846909903964182008c00b00021cdc066801700ae3ec4362400f852e1b1a004c00b00021cdc00b80108003001402a801b0e561cc40168091002e015c0108f8b001e00042a8800915c629143ef82a920aa) (ReplayFast.packedGroup 1 0x16012401080010e6e002c001800f0016000402b800d002e00840018737002613a401892ab0d8d000e00b8011011e004400580010e6a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30355 : (runProg 6 (evenMask 217) (s30355,get4 s30355 0) p30355).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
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
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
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
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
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
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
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
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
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
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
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
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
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
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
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
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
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
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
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
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h15 h16 h20 h39 h76 h79 h80 h88 h103 h120 h124 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s30355 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3563,(R Z7633 u88 88),(R u1 Z3 1)⟩,⟨(R u20 Z998 20),Z4595,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1828,Z6116,Z1828,Z1828⟩,⟨(R u113 Z2517 113),Z6813,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z163 u12 12),Z3756,Z7769,(R Z163 u12 12)⟩,⟨Z1203,(R (R Z4908 u12 12) u76 76),Z1203,Z1203⟩,⟨Z1973,Z6350,Z1973,Z1973⟩,⟨(R u120 Z2763 120),(R Z6971 u88 88),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z356,Z4008,Z356,Z356⟩,⟨Z1411,(R (R Z5028 u12 12) u76 76),Z1411,Z1411⟩,⟨Z2175,Z6504,Z2175,Z2175⟩,⟨Z3018,(R (R Z7237 u88 88) u128 128),Z3018,Z3018⟩⟩,⟨⟨(R Z564 u79 79),Z4172,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1581 93),Z5958,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2321 109),Z6660,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3260 u128 128),(R Z7510 u88 88),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3614,(R (R Z7659 u88 88) u128 128),(R u65 Z27 65)⟩,⟨(R u93 Z1076 93),Z4687,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1850,Z6150,Z1850,Z1850⟩,⟨(R u113 Z2553 113),(R Z6838 u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z244,Z3813,Z7798,Z244⟩,⟨Z1304,(R (R Z4959 u12 12) u76 76),Z1304,Z1304⟩,⟨(R u39 Z2034 39),(R Z6404 u88 88),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u39 Z2804 39),(R Z7008 u128 128),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z372,(R (R Z4062 u12 12) u76 76),Z372,Z372⟩,⟨(R u29 Z1477 29),Z5434,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2199,Z6542,Z2199,Z2199⟩,⟨Z3044,Z7318,Z3044,Z3044⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z4368,(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5996,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u45 Z2339 45),(R Z6719 u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3326,Z7534,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3672,Z7697,(R u1 Z45 1)⟩,⟨Z1121,(R (R Z4738 u12 12) u76 76),Z1121,Z1121⟩,⟨Z1867,Z6204,Z1867,Z1867⟩,⟨(R u49 Z2591 49),Z6854,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z285,Z3861,Z285,Z285⟩,⟨Z1345,(R (R Z4980 u12 12) u76 76),Z1345,Z1345⟩,⟨(R u120 Z2076 120),Z6436,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u120 (R Z2889 u88 88) 120),Z7085,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4088 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1498 93),Z5537,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2238,Z6576,Z2238,Z2238⟩,⟨(R (R u124 Z3103 124) u128 128),Z7355,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4450,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1734,(R Z6028 u128 128),Z1734,Z1734⟩,⟨Z2435,Z6741,Z2435,Z2435⟩,⟨Z3422,Z7553,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3719,(R Z7740 u128 128),(R u1 Z99 1)⟩,⟨Z1167,Z4804,Z1167,Z1167⟩,⟨Z1945,Z6254,Z1945,Z1945⟩,⟨(R u124 (R u120 Z2665 120) 124),(R Z6873 u128 128),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨(R u15 Z308 15),Z3886,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1370,(R (R Z5003 u12 12) u76 76),Z1370,Z1370⟩,⟨Z2145,(R Z6470 u88 88),Z2145,Z2145⟩,⟨(R u124 Z2975 124),Z7119,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4120 u12 12) u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1533 93),Z5738,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u124 Z2274 124),Z6614,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3183,Z7493,Z3183,Z3183⟩⟩,⟨⟨Z962,Z4534,Z962,Z962⟩,⟨Z1811,Z6072,Z1811,Z1811⟩,⟨(R u49 Z2495 49),Z6795,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3503,Z7590,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3569,(R Z7640 u88 88),(R u1 Z8 1)⟩,⟨(R u20 Z1002 20),Z4615,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1832,(R Z6124 u88 88),Z1832,Z1832⟩,⟨Z2522,(R Z6819 u88 88),Z2522,Z2522⟩⟩,⟨⟨(R Z189 u76 76),Z3763,Z7773,(R Z189 u76 76)⟩,⟨(R u20 Z1212 20),(R (R Z4912 u12 12) u76 76),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u39 Z1983 39),Z6358,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u120 Z2771 120),(R Z6975 u88 88),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z360,Z4023,Z360,Z360⟩,⟨(R u20 Z1415 20),(R (R Z5041 u12 12) u76 76),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2179,Z6514,Z2179,Z2179⟩,⟨(R u124 Z3026 124),Z7250,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z671,Z4316,Z671,Z671⟩,⟨(R u93 Z1594 93),Z5966,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2325 109),(R Z6672 u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3268,Z7515,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3632,(R Z7669 u88 88),(R u65 Z31 65)⟩,⟨Z1091,Z4703,Z1091,Z1091⟩,⟨Z1854,Z6164,Z1854,Z1854⟩,⟨(R u113 Z2557 113),Z6842,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z262,Z3830,Z7810,Z262⟩,⟨Z1317,(R (R Z4965 u12 12) u76 76),Z1317,Z1317⟩,⟨Z2043,Z6412,Z2043,Z2043⟩,⟨(R u120 Z2818 120),Z7016,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z386,(R (R Z4070 u12 12) u76 76),Z386,Z386⟩,⟨(R u93 Z1486 93),Z5464,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2211 u47 47),Z6548,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u124 Z3082 124),Z7325,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u16 (R u15 Z785 15) 16),Z4384,(R u16 (R u15 Z785 15) 16),(R u16 (R u15 Z785 15) 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6004,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2359 109),Z6724,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3339,Z7540,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3680,(R Z7711 u128 128),(R u65 Z65 65)⟩,⟨(R Z1143 u88 88),(R (R Z4742 u12 12) u76 76),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1871,Z6212,Z1871,Z1871⟩,⟨(R u113 Z2605 113),Z6858,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z289,Z3874,Z289,Z289⟩,⟨Z1350,(R (R Z4986 u12 12) u76 76),Z1350,Z1350⟩,⟨(R u45 Z2095 45),Z6444,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2893,Z7089,Z2893,Z2893⟩⟩,⟨⟨Z466,(R (R Z4098 u12 12) u76 76),Z466,Z466⟩,⟨(R u29 Z1504 29),Z5589,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2242,Z6584,Z2242,Z2242⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7363,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u20 Z894 20),Z4494,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1751,Z6036,Z1751,Z1751⟩,⟨(R u16 Z2455 16),Z6751,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3454,(R Z7565 u128 128),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3725,Z7745,(R u65 Z115 65)⟩,⟨Z1172,Z4831,Z1172,Z1172⟩,⟨Z1951,Z6262,Z1951,Z1951⟩,⟨(R u49 Z2682 49),Z6895,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R (R Z3974 u12 12) u76 76),(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,⟨Z1382,(R (R Z5010 u12 12) u76 76),Z1382,Z1382⟩,⟨Z2154,(R Z6478 u88 88),Z2154,Z2154⟩,⟨(R u124 Z2983 124),Z7130,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R Z511 u76 76),Z4134,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1553,Z5768,Z1553,Z1553⟩,⟨(R u124 Z2285 124),Z6622,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R Z3207 u128 128),Z7497,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z984 u84 84),Z4547,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1815,Z6080,Z1815,Z1815⟩,⟨(R u49 Z2505 49),Z6799,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3530,Z7598,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3585,(R Z7644 u88 88),(R u65 Z19 65)⟩,⟨(R u20 Z1006 20),Z4652,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1836,Z6132,Z1836,Z1836⟩,⟨(R u49 Z2527 49),(R Z6823 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3774,Z7777,(R (R Z193 u76 76) u84 84)⟩,⟨(R u29 Z1255 29),(R (R Z4919 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R u39 Z1998 39) u47 47),Z6374,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u120 Z2775 120),(R Z6991 u128 128),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u16 Z364 16),Z4031,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1440,(R (R Z5049 u12 12) u76 76),Z1440,Z1440⟩,⟨Z2184,Z6524,Z2184,Z2184⟩,⟨(R u124 Z3031 124),Z7262,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z714,Z4333,Z714,Z714⟩,⟨(R u16 Z1623 16),Z5980,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u45 Z2330 45),Z6680,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3290 u56 56) u60 60),Z7522,(R (R Z3290 u56 56) u60 60),(R (R Z3290 u56 56) u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3639,(R Z7680 u88 88),(R u1 Z36 1)⟩,⟨Z1101,Z4708,Z1101,Z1101⟩,⟨Z1858,(R Z6186 u88 88),Z1858,Z1858⟩,⟨(R u49 Z2577 49),Z6846,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z269,Z3848,Z7844,Z269⟩,⟨Z1329,(R (R Z4969 u12 12) u76 76),Z1329,Z1329⟩,⟨(R u120 Z2068 120),Z6420,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2831,Z7029,Z2831,Z2831⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4075 u12 12) u76 76),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u93 Z1490 93),Z5476,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2219,Z6556,Z2219,Z2219⟩,⟨(R u124 Z3092 124),(R Z7336 u88 88),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u16 Z792 16),Z4396,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6012,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2363 109),(R Z6730 u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3355,Z7544,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3688,(R Z7729 u128 128),(R u65 Z69 65)⟩,⟨Z1148,(R (R Z4749 u12 12) u76 76),Z1148,Z1148⟩,⟨(R Z1920 u103 103),Z6224,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2615 113),Z6863,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z293,Z3878,Z293,Z293⟩,⟨Z1356,(R (R Z4992 u12 12) u76 76),Z1356,Z1356⟩,⟨(R u109 Z2121 109),(R Z6454 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2933 113),(R Z7095 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4102 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1509 29),Z5646,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2253,Z6592,Z2253,Z2253⟩,⟨Z3158,Z7371,Z3158,Z3158⟩⟩,⟨⟨Z929,Z4515,Z929,Z929⟩,⟨Z1760,(R Z6054 u88 88),Z1760,Z1760⟩,⟨(R Z2482 u128 128),Z6756,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3462,(R Z7571 u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3730,Z7749,(R u65 Z125 65)⟩,⟨Z1193,Z4859,Z1193,Z1193⟩,⟨Z1960,Z6270,Z1960,Z1960⟩,⟨(R u113 Z2720 113),(R Z6947 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z347 u79 79),Z3980,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1394,(R (R Z5015 u12 12) u76 76),Z1394,Z1394⟩,⟨Z2159,(R Z6486 u88 88),Z2159,Z2159⟩,⟨(R u124 Z2987 124),Z7185,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z536 u12 12),Z4148,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1557 29),Z5800,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2313 109),Z6632,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3216,(R Z7502 u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u20 Z990 20),Z4553,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1820,Z6088,Z1820,Z1820⟩,⟨(R u113 Z2509 113),(R Z6805 u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3538,Z7613,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3594,(R (R Z7651 u88 88) u128 128),(R u65 Z23 65)⟩,⟨Z1042,Z4668,Z1042,Z1042⟩,⟨Z1846,Z6140,Z1846,Z1846⟩,⟨(R u49 Z2531 49),Z6830,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3797,(R Z7786 u128 128),(R u1 Z201 1)⟩,⟨(R u93 Z1287 93),(R (R Z4954 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R u39 Z2003 39) u47 47),Z6386,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨Z2780,Z7002,Z2780,Z2780⟩⟩,⟨⟨(R u16 Z368 16),Z4048,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R (R Z1460 u76 76) u84 84),Z5148,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2188,Z6534,Z2188,Z2188⟩,⟨(R u124 Z3035 124),(R Z7308 u88 88),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z720 u80 80),Z4350,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1628,Z5988,Z1628,Z1628⟩,⟨(R u45 Z2335 45),Z6713,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3320,Z7528,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3647,Z7688,(R u1 Z40 1)⟩,⟨Z1114,Z4732,Z1114,Z1114⟩,⟨Z1862,Z6196,Z1862,Z1862⟩,⟨(R u49 Z2587 49),Z6850,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z276,Z3854,Z276,Z276⟩,⟨Z1335,(R (R Z4974 u12 12) u76 76),Z1335,Z1335⟩,⟨(R u120 Z2072 120),Z6428,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u120 Z2872 120),Z7060,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z406,(R (R Z4082 u12 12) u76 76),Z406,Z406⟩,⟨(R u93 Z1494 93),Z5501,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2229,(R Z6568 u128 128),Z2229,Z2229⟩,⟨(R (R u124 Z3099 124) u128 128),Z7344,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4414,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1723,Z6020,Z1723,Z1723⟩,⟨(R u109 Z2409 109),(R Z6736 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3375,Z7548,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z88,Z3710,Z7735,Z88⟩,⟨Z1155,Z4755,Z1155,Z1155⟩,⟨Z1937,(R Z6246 u88 88),Z1937,Z1937⟩,⟨(R (R Z2649 u56 56) u60 60),Z6867,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z297,Z3882,Z297,Z297⟩,⟨Z1360,(R (R Z4997 u12 12) u76 76),Z1360,Z1360⟩,⟨Z2136,(R Z6462 u88 88),Z2136,Z2136⟩,⟨(R Z2967 u60 60),(R Z7107 u88 88),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z502,(R (R Z4115 u12 12) u76 76),Z502,Z502⟩,⟨(R u93 Z1529 93),Z5716,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2267 u12 12) u60 60),Z6606,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z3179,Z7395,Z3179,Z3179⟩⟩,⟨⟨(R Z933 u84 84),Z4527,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1765,Z6064,Z1765,Z1765⟩,⟨(R (R Z2486 u80 80) u128 128),Z6772,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3467,(R (R Z7577 u88 88) u128 128),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3737,Z7756,(R u65 Z129 65)⟩,⟨(R Z1198 u88 88),Z4874,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1967,Z6280,Z1967,Z1967⟩,⟨Z2754,(R Z6959 u88 88),Z2754,Z2754⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3995,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1407,(R (R Z5022 u12 12) u76 76),Z1407,Z1407⟩,⟨Z2164,Z6496,Z2164,Z2164⟩,⟨Z2997,Z7207,Z2997,Z2997⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4156,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5868,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u109 Z2317 109),Z6648,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3235 u47 47),(R Z7506 u88 88),(R Z3235 u47 47),(R Z3235 u47 47)⟩⟩,⟨⟨(R u20 Z994 20),Z4583,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1824,Z6102,Z1824,Z1824⟩,⟨(R u113 Z2513 113),Z6809,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3543,(R Z7622 u128 128),Z3543,Z3543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3564,(R Z7634 u88 88),(R u1 Z5 1)⟩,⟨(R u20 Z999 20),Z4599,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1829,Z6118,Z1829,Z1829⟩,⟨(R u113 Z2518 113),Z6814,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z174,Z3758,Z7770,Z174⟩,⟨Z1204,(R (R Z4909 u12 12) u76 76),Z1204,Z1204⟩,⟨Z1974,Z6352,Z1974,Z1974⟩,⟨(R u120 Z2764 120),(R Z6972 u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z357,Z4011,Z357,Z357⟩,⟨Z1412,(R (R Z5036 u12 12) u76 76),Z1412,Z1412⟩,⟨Z2176,Z6508,Z2176,Z2176⟩,⟨(R Z3020 u60 60),(R Z7247 u128 128),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4183,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1583 93),Z5960,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2322 109),Z6662,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3261 u128 128),(R (R Z7511 u88 88) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3615,(R Z7661 u88 88),(R u65 Z28 65)⟩,⟨(R u93 Z1077 93),Z4691,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1851,Z6152,Z1851,Z1851⟩,⟨(R u113 Z2554 113),Z6839,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z247,Z3816,Z7803,Z247⟩,⟨Z1307,(R (R Z4960 u12 12) u76 76),Z1307,Z1307⟩,⟨(R u39 Z2035 39),Z6406,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u39 Z2807 39),Z7012,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u16 Z373 16),(R (R Z4063 u12 12) u76 76),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5436,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2205,Z6543,Z2205,Z2205⟩,⟨Z3051,(R Z7319 u128 128),Z3051,Z3051⟩⟩,⟨⟨(R u16 (R u15 Z779 15) 16),Z4378,(R u16 (R u15 Z779 15) 16),(R u16 (R u15 Z779 15) 16)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5998,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u109 Z2356 109),Z6721,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3328,Z7535,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3674,Z7699,(R u65 Z62 65)⟩,⟨Z1138,(R (R Z4739 u12 12) u76 76),Z1138,Z1138⟩,⟨Z1868,Z6206,Z1868,Z1868⟩,⟨(R u113 Z2602 113),(R Z6855 u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z286,Z3866,Z286,Z286⟩,⟨Z1347,(R (R Z4981 u12 12) u76 76),Z1347,Z1347⟩,⟨(R Z2078 u103 103),Z6438,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),Z7086,(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4094 u12 12) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1499 93),Z5544,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2239,Z6578,Z2239,Z2239⟩,⟨Z3105,Z7356,Z3105,Z3105⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4462,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1735,Z6030,Z1735,Z1735⟩,⟨Z2452,Z6742,Z2452,Z2452⟩,⟨Z3427,Z7554,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3721,Z7741,(R u1 Z102 1)⟩,⟨Z1169,Z4811,Z1169,Z1169⟩,⟨Z1946,Z6256,Z1946,Z1946⟩,⟨(R u120 Z2666 120),Z6876,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z3889,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,⟨Z1376,(R (R Z5005 u12 12) u76 76),Z1376,Z1376⟩,⟨Z2150,(R Z6472 u88 88),Z2150,Z2150⟩,⟨(R u124 Z2976 124),(R Z7127 u128 128),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z508 u76 76),Z4130,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1534 93),Z5754,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u124 Z2276 124),Z6616,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3202,Z7494,Z3202,Z3202⟩⟩,⟨⟨Z979,Z4535,Z979,Z979⟩,⟨(R Z1812 u103 103),Z6074,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2496 49),Z6796,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3506,Z7591,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3572,(R Z7641 u88 88),(R u1 Z9 1)⟩,⟨(R u20 Z1003 20),Z4618,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1833,Z6126,Z1833,Z1833⟩,⟨(R u49 Z2523 49),(R Z6820 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3765,Z7774,(R Z190 u84 84)⟩,⟨(R u20 Z1213 20),(R (R Z4914 u12 12) u76 76),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u39 Z1984 39),Z6362,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u120 Z2772 120),(R Z6976 u88 88),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u16 Z361 16),Z4024,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u20 Z1418 20),(R (R Z5042 u12 12) u76 76),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2180,Z6516,Z2180,Z2180⟩,⟨(R u124 Z3028 124),Z7251,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u16 Z682 16),Z4318,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R Z1604 u79 79),Z5968,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u109 Z2326 109),Z6674,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3274,Z7516,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3633,(R (R Z7672 u88 88) u128 128),(R u65 Z32 65)⟩,⟨Z1095,Z4704,Z1095,Z1095⟩,⟨Z1855,Z6170,Z1855,Z1855⟩,⟨(R u113 Z2558 113),Z6843,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z263,Z3842,Z7818,Z263⟩,⟨Z1323,(R (R Z4966 u12 12) u76 76),Z1323,Z1323⟩,⟨Z2048,Z6414,Z2048,Z2048⟩,⟨(R u120 Z2820 120),Z7022,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z392,(R (R Z4071 u12 12) u76 76),Z392,Z392⟩,⟨(R u93 Z1487 93),Z5467,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2212 u47 47),Z6550,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u124 Z3086 124),Z7327,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u16 (R u15 Z786 15) 16),Z4386,(R u16 (R u15 Z786 15) 16),(R u16 (R u15 Z786 15) 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6006,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2360 109),Z6725,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3351,Z7541,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3682,(R Z7717 u128 128),(R u65 Z66 65)⟩,⟨(R Z1144 u88 88),(R (R Z4744 u12 12) u76 76),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6214,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2612 113),Z6860,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z290,Z3875,Z290,Z290⟩,⟨Z1353,(R (R Z4989 u12 12) u76 76),Z1353,Z1353⟩,⟨(R u45 Z2096 45),(R Z6446 u128 128),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u49 Z2895 49),Z7091,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z478,(R (R Z4099 u12 12) u76 76),Z478,Z478⟩,⟨(R u29 Z1505 29),Z5603,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2243,Z6586,Z2243,Z2243⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7364,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z908,Z4496,Z908,Z908⟩,⟨Z1755,Z6046,Z1755,Z1755⟩,⟨(R Z2456 u47 47),(R Z6752 u88 88),(R Z2456 u47 47),(R Z2456 u47 47)⟩,⟨Z3456,(R Z7567 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3726,Z7746,(R u65 Z116 65)⟩,⟨Z1173,Z4849,Z1173,Z1173⟩,⟨Z1954,Z6264,Z1954,Z1954⟩,⟨(R u113 Z2708 113),Z6897,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R (R Z3975 u12 12) u76 76),(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨Z1383,(R (R Z5011 u12 12) u76 76),Z1383,Z1383⟩,⟨Z2156,(R Z6480 u88 88),Z2156,Z2156⟩,⟨(R u124 Z2984 124),Z7154,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z512,Z4138,Z512,Z512⟩,⟨(R u29 Z1554 29),Z5772,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2290 u76 76),Z6624,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R Z3208 u128 128),Z7498,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z985 u84 84),Z4548,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1817 u103 103),Z6082,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2506 113),Z6800,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3531,Z7599,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,(R Z7645 u88 88),(R u65 Z20 65)⟩,⟨(R u20 Z1007 20),Z4655,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1837,Z6134,Z1837,Z1837⟩,⟨(R u49 Z2528 49),(R Z6826 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z194,Z3793,(R Z7781 u128 128),Z194⟩,⟨Z1278,(R (R Z4920 u12 12) u76 76),Z1278,Z1278⟩,⟨(R (R u39 Z1999 39) u47 47),Z6378,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u120 Z2776 120),Z6992,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z365,Z4043,Z365,Z365⟩,⟨(R u124 Z1443 124),(R (R Z5050 u12 12) u76 76),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2185,Z6526,Z2185,Z2185⟩,⟨(R u124 Z3032 124),Z7266,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z715,Z4334,Z715,Z715⟩,⟨Z1624,(R Z5982 u88 88),Z1624,Z1624⟩,⟨(R u45 Z2331 45),Z6682,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3317,Z7523,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3641,(R (R Z7684 u88 88) u128 128),(R u1 Z37 1)⟩,⟨Z1107,Z4729,Z1107,Z1107⟩,⟨Z1859,(R Z6188 u88 88),Z1859,Z1859⟩,⟨(R u49 Z2578 49),(R Z6847 u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z270,Z3850,Z7846,Z270⟩,⟨Z1330,(R (R Z4970 u12 12) u76 76),Z1330,Z1330⟩,⟨Z2069,Z6422,Z2069,Z2069⟩,⟨(R Z2839 u103 103),Z7039,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z4078 u12 12) u76 76),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u93 Z1491 93),Z5479,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2220,Z6558,Z2220,Z2220⟩,⟨(R u124 Z3093 124),(R Z7337 u88 88),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u16 Z797 16),Z4399,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6014,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2364 109),Z6732,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3359,(R Z7545 u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3691,(R Z7731 u128 128),(R u65 Z70 65)⟩,⟨Z1149,(R (R Z4750 u12 12) u76 76),Z1149,Z1149⟩,⟨Z1924,Z6238,Z1924,Z1924⟩,⟨(R u113 Z2616 113),Z6864,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z294,Z3879,Z294,Z294⟩,⟨Z1357,(R (R Z4993 u12 12) u76 76),Z1357,Z1357⟩,⟨(R u109 Z2122 109),(R Z6456 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2942,Z7100,Z2942,Z2942⟩⟩,⟨⟨(R Z485 u12 12),(R (R Z4103 u12 12) u76 76),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u29 Z1510 29),Z5671,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R Z2263 u60 60),Z6596,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3169,Z7374,Z3169,Z3169⟩⟩,⟨⟨(R Z930 u84 84),Z4516,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1761,(R Z6056 u88 88),Z1761,Z1761⟩,⟨(R Z2483 u80 80),Z6757,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3463,(R Z7572 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3732,Z7751,(R u65 Z126 65)⟩,⟨(R Z1195 u88 88),Z4866,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1962,Z6272,Z1962,Z1962⟩,⟨Z2731,Z6949,Z2731,Z2731⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z3991,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨Z1395,(R (R Z5016 u12 12) u76 76),Z1395,Z1395⟩,⟨Z2160,(R Z6488 u88 88),Z2160,Z2160⟩,⟨(R u124 Z2988 124),Z7202,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z554,Z4151,Z554,Z554⟩,⟨(R u29 Z1564 29),Z5801,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2314 109),Z6634,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3229,(R Z7503 u88 88),Z3229,Z3229⟩⟩,⟨⟨(R u20 Z991 20),Z4555,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1821,Z6090,Z1821,Z1821⟩,⟨(R u113 Z2510 113),(R Z6806 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3539,Z7614,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3595,(R Z7652 u88 88),(R u65 Z24 65)⟩,⟨(R u29 Z1044 29),Z4671,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1847,Z6142,Z1847,Z1847⟩,⟨(R u113 Z2549 113),Z6831,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3799,Z7789,(R u65 Z221 65)⟩,⟨(R u93 Z1292 93),(R (R Z4955 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2030,Z6394,Z2030,Z2030⟩,⟨Z2785,Z7003,Z2785,Z2785⟩⟩,⟨⟨Z369,(R (R Z4050 u12 12) u76 76),Z369,Z369⟩,⟨(R u29 Z1470 29),Z5158,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2189,Z6536,Z2189,Z2189⟩,⟨Z3038,Z7311,Z3038,Z3038⟩⟩,⟨⟨(R Z721 u80 80),Z4352,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5990,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u45 Z2336 45),Z6714,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3323,Z7531,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3649,Z7689,(R u1 Z42 1)⟩,⟨Z1117,(R (R Z4733 u12 12) u76 76),Z1117,Z1117⟩,⟨Z1863,Z6198,Z1863,Z1863⟩,⟨(R u49 Z2588 49),Z6851,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z277,Z3855,Z277,Z277⟩,⟨Z1341,(R (R Z4977 u12 12) u76 76),Z1341,Z1341⟩,⟨(R u120 Z2073 120),Z6430,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 Z2878 120),Z7082,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4083 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1495 93),Z5502,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2232,Z6570,Z2232,Z2232⟩,⟨(R (R u124 Z3100 124) u128 128),(R Z7352 u128 128),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4415,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1724,Z6022,Z1724,Z1724⟩,⟨(R u109 Z2411 109),Z6738,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3376,Z7550,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3712,Z7736,(R u1 Z90 1)⟩,⟨Z1158,Z4757,Z1158,Z1158⟩,⟨Z1940,(R Z6248 u88 88),Z1940,Z1940⟩,⟨(R u124 (R u120 Z2659 120) 124),(R Z6868 u128 128),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z298,Z3883,Z298,Z298⟩,⟨Z1362,(R (R Z5000 u12 12) u76 76),Z1362,Z1362⟩,⟨Z2138,(R Z6464 u88 88),Z2138,Z2138⟩,⟨(R Z2968 u60 60),(R Z7110 u88 88),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z503,(R (R Z4116 u12 12) u76 76),Z503,Z503⟩,⟨(R u93 Z1530 93),Z5723,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2268 u12 12) u60 60),Z6608,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z3180,(R Z7489 u88 88),Z3180,Z3180⟩⟩,⟨⟨Z934,Z4530,Z934,Z934⟩,⟨(R u39 Z1770 39),Z6066,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R (R Z2487 u80 80) u128 128),Z6774,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,⟨Z3475,Z7582,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3738,(R Z7758 u128 128),(R u65 Z130 65)⟩,⟨(R Z1199 u88 88),Z4875,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1969,Z6284,Z1969,Z1969⟩,⟨(R Z2756 u56 56),Z6961,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z353,Z3999,Z353,Z353⟩,⟨Z1408,(R (R Z5023 u12 12) u76 76),Z1408,Z1408⟩,⟨Z2166,Z6498,Z2166,Z2166⟩,⟨Z2999,Z7212,Z2999,Z2999⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4164,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u29 Z1568 29),Z5919,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2318 109),Z6654,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3237 u47 47),(R Z7507 u88 88),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u20 Z995 20),Z4584,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1825,Z6106,Z1825,Z1825⟩,⟨(R u113 Z2514 113),Z6810,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3547,Z7625,Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3566,(R Z7635 u88 88),(R u1 Z6 1)⟩,⟨(R u20 Z1000 20),Z4603,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1830,Z6120,Z1830,Z1830⟩,⟨(R u113 Z2519 113),Z6815,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z180,Z3759,Z7771,Z180⟩,⟨(R u20 Z1206 20),(R (R Z4910 u12 12) u76 76),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1975,(R Z6354 u88 88),Z1975,Z1975⟩,⟨Z2768,(R Z6973 u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u16 Z358 16),Z4015,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1413,(R (R Z5037 u12 12) u76 76),Z1413,Z1413⟩,⟨Z2177,Z6510,Z2177,Z2177⟩,⟨(R Z3021 u60 60),Z7248,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4184,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1590 93),Z5962,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2323 109),Z6664,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3263,Z7513,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3619,(R (R Z7666 u88 88) u128 128),(R u65 Z29 65)⟩,⟨(R u93 Z1082 93),Z4692,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1852,Z6154,Z1852,Z1852⟩,⟨(R u113 Z2555 113),Z6840,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z255,Z3817,Z7805,Z255⟩,⟨Z1311,(R (R Z4961 u12 12) u76 76),Z1311,Z1311⟩,⟨(R u39 Z2037 39),Z6408,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u120 Z2815 120),Z7014,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z380,(R (R Z4064 u12 12) u76 76),Z380,Z380⟩,⟨(R u93 Z1484 93),Z5455,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2209,Z6544,Z2209,Z2209⟩,⟨(R u124 Z3080 124),(R Z7320 u88 88),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u16 (R u15 Z780 15) 16),Z4379,(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z6000,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u109 Z2357 109),Z6722,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3335,Z7537,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3675,(R Z7704 u128 128),(R u65 Z63 65)⟩,⟨Z1140,(R (R Z4740 u12 12) u76 76),Z1140,Z1140⟩,⟨Z1869,Z6208,Z1869,Z1869⟩,⟨(R u113 Z2603 113),Z6856,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z287,Z3868,Z287,Z287⟩,⟨Z1348,(R (R Z4982 u12 12) u76 76),Z1348,Z1348⟩,⟨Z2083,Z6440,Z2083,Z2083⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),Z7087,(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨Z455,(R (R Z4095 u12 12) u76 76),Z455,Z455⟩,⟨Z1500,Z5550,Z1500,Z1500⟩,⟨Z2240,Z6580,Z2240,Z2240⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7361 u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4470,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1736,Z6032,Z1736,Z1736⟩,⟨(R u16 Z2453 16),Z6746,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3430,(R Z7556 u128 128),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3722,Z7742,(R u1 Z103 1)⟩,⟨Z1170,Z4816,Z1170,Z1170⟩,⟨Z1948,Z6258,Z1948,Z1948⟩,⟨(R u124 (R u120 Z2671 120) 124),(R Z6889 u88 88),(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨(R u39 Z310 39),Z3892,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1380,(R (R Z5006 u12 12) u76 76),Z1380,Z1380⟩,⟨Z2151,(R Z6474 u88 88),Z2151,Z2151⟩,⟨Z2978,Z7128,Z2978,Z2978⟩⟩,⟨⟨(R Z509 u76 76),Z4131,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1535 93),Z5756,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u124 Z2280 124),Z6618,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R Z3205 u128 128),Z7495,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z980,Z4536,Z980,Z980⟩,⟨(R Z1813 u103 103),Z6076,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2497 49),Z6797,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3527,Z7592,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3575,(R (R Z7642 u88 88) u128 128),(R u1 Z14 1)⟩,⟨(R u20 Z1004 20),Z4619,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1834,Z6128,Z1834,Z1834⟩,⟨(R u49 Z2524 49),(R Z6821 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3767,(R Z7775 u128 128),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1225 u56 56),(R (R Z4915 u12 12) u76 76),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R u39 Z1987 39),Z6366,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u120 Z2773 120),Z6984,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u16 Z362 16),Z4027,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u20 Z1424 20),(R (R Z5045 u12 12) u76 76),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2182,Z6518,Z2182,Z2182⟩,⟨(R u124 Z3029 124),Z7257,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z688,Z4326,Z688,Z688⟩,⟨Z1606,Z5974,Z1606,Z1606⟩,⟨(R u109 Z2328 109),Z6676,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3280,Z7517,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3635,(R Z7673 u88 88),(R u65 Z34 65)⟩,⟨Z1098,Z4706,Z1098,Z1098⟩,⟨Z1856,Z6178,Z1856,Z1856⟩,⟨Z2575,Z6844,Z2575,Z2575⟩⟩,⟨⟨Z267,Z3843,Z7825,Z267⟩,⟨Z1327,(R (R Z4967 u12 12) u76 76),Z1327,Z1327⟩,⟨(R Z2056 u56 56),Z6416,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u120 Z2822 120),Z7024,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4072 u12 12) u76 76),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u93 Z1488 93),Z5474,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2214 u47 47),Z6552,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u124 Z3087 124),(R Z7332 u88 88),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u16 (R u15 Z787 15) 16),Z4387,(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6008,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2361 109),Z6726,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3352,Z7542,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3684,Z7725,(R u65 Z67 65)⟩,⟨(R Z1145 u88 88),(R (R Z4745 u12 12) u76 76),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z1905 109),Z6218,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2613 113),Z6861,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z291,Z3876,Z291,Z291⟩,⟨Z1354,(R (R Z4990 u12 12) u76 76),Z1354,Z1354⟩,⟨(R u109 Z2110 109),(R Z6450 u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2927 113),Z7092,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4100 u12 12) u76 76),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u29 Z1507 29),Z5608,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2244,Z6588,Z2244,Z2244⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7367,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z926,Z4506,Z926,Z926⟩,⟨Z1756,Z6050,Z1756,Z1756⟩,⟨Z2466,Z6754,Z2466,Z2466⟩,⟨Z3458,(R Z7569 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3727,(R Z7747 u128 128),(R u65 Z117 65)⟩,⟨Z1187,Z4850,Z1187,Z1187⟩,⟨Z1956,Z6266,Z1956,Z1956⟩,⟨(R u113 Z2713 113),Z6922,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z329,(R (R Z3976 u12 12) u76 76),Z329,Z329⟩,⟨Z1386,(R (R Z5012 u12 12) u76 76),Z1386,Z1386⟩,⟨Z2157,(R Z6482 u88 88),Z2157,Z2157⟩,⟨(R u124 Z2985 124),Z7165,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u15 Z529 15),Z4146,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u29 Z1555 29),Z5774,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2298 45),(R Z6628 u128 128),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3209,(R Z7500 u128 128),Z3209,Z3209⟩⟩,⟨⟨(R Z986 u84 84),Z4550,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1818,Z6084,Z1818,Z1818⟩,⟨(R u113 Z2507 113),Z6801,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3533,Z7606,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,(R Z7646 u88 88),(R u65 Z21 65)⟩,⟨(R u20 Z1008 20),Z4656,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1838,Z6136,Z1838,Z1838⟩,⟨(R u49 Z2529 49),(R (R Z6828 u88 88) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3794,Z7782,(R u1 Z195 1)⟩,⟨(R u93 Z1281 93),(R (R Z4952 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R u39 Z2001 39) u47 47),Z6380,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨Z2777,Z6994,Z2777,Z2777⟩⟩,⟨⟨Z366,Z4044,Z366,Z366⟩,⟨(R u124 Z1446 124),(R (R Z5056 u12 12) u76 76),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2186,(R Z6530 u128 128),Z2186,Z2186⟩,⟨(R u124 Z3033 124),Z7285,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z718 u80 80),Z4336,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u16 Z1625 16),(R Z5984 u88 88),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u45 Z2332 45),Z6684,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3318,Z7524,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3642,(R (R Z7686 u88 88) u128 128),(R u1 Z38 1)⟩,⟨Z1108,Z4730,Z1108,Z1108⟩,⟨Z1860,Z6192,Z1860,Z1860⟩,⟨(R u49 Z2579 49),Z6848,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z273,Z3852,(R Z7847 u128 128),Z273⟩,⟨Z1332,(R (R Z4972 u12 12) u76 76),Z1332,Z1332⟩,⟨(R u120 Z2070 120),Z6424,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2867 120),Z7054,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z4079 u12 12) u76 76),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u93 Z1492 93),Z5480,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2223,Z6560,Z2223,Z2223⟩,⟨(R u124 Z3094 124),(R Z7341 u88 88),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u16 (R Z803 u12 12) 16),Z4402,(R u16 (R Z803 u12 12) 16),(R u16 (R Z803 u12 12) 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6016,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2365 109),Z6734,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3372,Z7546,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3707,Z7733,(R u65 Z71 65)⟩,⟨Z1152,Z4753,Z1152,Z1152⟩,⟨Z1930,Z6242,Z1930,Z1930⟩,⟨(R u113 Z2617 113),Z6865,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z295,Z3880,Z295,Z295⟩,⟨Z1358,(R (R Z4995 u12 12) u76 76),Z1358,Z1358⟩,⟨(R u109 Z2128 109),(R Z6458 u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2946,Z7101,Z2946,Z2946⟩⟩,⟨⟨Z491,(R (R Z4104 u12 12) u76 76),Z491,Z491⟩,⟨(R u93 Z1527 93),Z5701,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2265 u12 12) u60 60),(R Z6600 u128 128),(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨Z3173,(R Z7376 u128 128),Z3173,Z3173⟩⟩,⟨⟨(R Z931 u84 84),Z4518,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1762,Z6058,Z1762,Z1762⟩,⟨(R (R Z2484 u80 80) u128 128),Z6769,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3464,(R Z7575 u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3733,(R Z7753 u128 128),(R u65 Z127 65)⟩,⟨(R Z1196 u88 88),Z4869,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1963,Z6274,Z1963,Z1963⟩,⟨Z2734,Z6950,Z2734,Z2734⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z3992,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z1396,(R (R Z5019 u12 12) u76 76),Z1396,Z1396⟩,⟨Z2161,(R (R Z6490 u88 88) u128 128),Z2161,Z2161⟩,⟨Z2989,(R Z7203 u88 88),Z2989,Z2989⟩⟩,⟨⟨Z558,Z4152,Z558,Z558⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5846,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u109 Z2315 109),Z6636,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3233,(R Z7504 u88 88),Z3233,Z3233⟩⟩,⟨⟨(R u20 Z992 20),Z4556,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1822,Z6094,Z1822,Z1822⟩,⟨(R u113 Z2511 113),Z6807,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3540,Z7618,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3596,(R Z7653 u88 88),(R u65 Z25 65)⟩,⟨(R u29 Z1056 29),Z4675,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1848,Z6146,Z1848,Z1848⟩,⟨(R u113 Z2551 113),Z6832,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3810,(R Z7795 u128 128),(R u65 Z226 65)⟩,⟨(R u93 Z1293 93),(R (R Z4956 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z2031 39),(R Z6398 u128 128),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2787,Z7004,Z2787,Z2787⟩⟩,⟨⟨(R u16 Z370 16),(R (R Z4051 u12 12) u76 76),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u29 Z1473 29),Z5173,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2197,Z6538,Z2197,Z2197⟩,⟨Z3041,Z7312,Z3041,Z3041⟩⟩,⟨⟨Z722,Z4363,Z722,Z722⟩,⟨(R (R Z1654 u88 88) u128 128),Z5992,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u45 Z2337 45),Z6717,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3324,Z7532,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3651,Z7691,(R u1 Z43 1)⟩,⟨Z1118,(R (R Z4736 u12 12) u76 76),Z1118,Z1118⟩,⟨Z1864,Z6200,Z1864,Z1864⟩,⟨(R u49 Z2589 49),Z6852,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z282,Z3856,Z282,Z282⟩,⟨Z1343,(R (R Z4978 u12 12) u76 76),Z1343,Z1343⟩,⟨Z2074,Z6432,Z2074,Z2074⟩,⟨(R (R u120 Z2887 120) u128 128),(R Z7083 u88 88),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4086 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1496 93),Z5526,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2236,Z6572,Z2236,Z2236⟩,⟨(R (R u124 Z3101 124) u128 128),Z7353,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4426,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1725,Z6024,Z1725,Z1725⟩,⟨(R u109 Z2420 109),Z6739,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3413,(R Z7551 u128 128),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3713,Z7738,(R u1 Z91 1)⟩,⟨Z1160,Z4763,Z1160,Z1160⟩,⟨Z1941,Z6250,Z1941,Z1941⟩,⟨(R u120 Z2660 120),Z6869,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z299,Z3884,Z299,Z299⟩,⟨Z1368,(R (R Z5001 u12 12) u76 76),Z1368,Z1368⟩,⟨Z2140,(R Z6466 u88 88),Z2140,Z2140⟩,⟨(R Z2970 u60 60),(R Z7111 u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z504,(R (R Z4118 u12 12) u76 76),Z504,Z504⟩,⟨(R u93 Z1531 93),Z5732,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2269,Z6610,Z2269,Z2269⟩,⟨Z3181,Z7490,Z3181,Z3181⟩⟩,⟨⟨Z936,Z4531,Z936,Z936⟩,⟨Z1789,Z6068,Z1789,Z1789⟩,⟨(R u49 Z2492 49),Z6793,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3491,(R Z7587 u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z141,Z3739,Z7761,Z141⟩,⟨Z1200,(R (R Z4906 u12 12) u76 76),Z1200,Z1200⟩,⟨Z1971,Z6288,Z1971,Z1971⟩,⟨(R Z2757 u56 56),Z6962,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z354,Z4006,Z354,Z354⟩,⟨Z1409,(R (R Z5024 u12 12) u76 76),Z1409,Z1409⟩,⟨Z2170,Z6500,Z2170,Z2170⟩,⟨Z3011,(R Z7214 u128 128),Z3011,Z3011⟩⟩,⟨⟨(R Z562 u76 76),Z4167,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5939,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u109 Z2319 109),Z6656,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3258 u128 128),(R Z7508 u88 88),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u20 Z996 20),Z4587,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1826,Z6108,Z1826,Z1826⟩,⟨(R u113 Z2515 113),Z6811,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3551,(R Z7629 u128 128),Z3551,Z3551⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3568,(R Z7637 u88 88),(R u1 Z7 1)⟩,⟨(R u20 Z1001 20),Z4604,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1831,(R Z6122 u88 88),Z1831,Z1831⟩,⟨(R u113 Z2521 113),(R Z6818 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3762,Z7772,(R (R Z188 u76 76) u84 84)⟩,⟨(R u20 Z1207 20),(R (R Z4911 u12 12) u76 76),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1976,(R Z6356 u88 88),Z1976,Z1976⟩,⟨Z2769,(R Z6974 u88 88),Z2769,Z2769⟩⟩,⟨⟨Z359,Z4016,Z359,Z359⟩,⟨Z1414,(R (R Z5040 u12 12) u76 76),Z1414,Z1414⟩,⟨Z2178,Z6512,Z2178,Z2178⟩,⟨(R Z3023 u60 60),Z7249,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4314,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1592 93),Z5964,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2324 109),Z6668,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3267,Z7514,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3620,(R Z7667 u88 88),(R u65 Z30 65)⟩,⟨(R u93 Z1083 93),Z4702,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1853,Z6156,Z1853,Z1853⟩,⟨(R u113 Z2556 113),Z6841,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z261,Z3823,(R Z7807 u128 128),Z261⟩,⟨Z1316,(R (R Z4964 u12 12) u76 76),Z1316,Z1316⟩,⟨Z2041,Z6410,Z2041,Z2041⟩,⟨(R u120 Z2817 120),(R Z7015 u128 128),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z383,(R (R Z4066 u12 12) u76 76),Z383,Z383⟩,⟨(R u93 Z1485 93),Z5459,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2210 u47 47),Z6546,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u124 Z3081 124),Z7322,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u16 (R u15 Z781 15) 16),Z4382,(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6002,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2358 109),Z6723,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3337,Z7539,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3677,Z7706,(R u65 Z64 65)⟩,⟨(R Z1142 u88 88),(R (R Z4741 u12 12) u76 76),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1870,Z6210,Z1870,Z1870⟩,⟨(R u113 Z2604 113),Z6857,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z288,Z3873,Z288,Z288⟩,⟨Z1349,(R (R Z4985 u12 12) u76 76),Z1349,Z1349⟩,⟨(R u45 Z2084 45),Z6442,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),Z7088,(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨Z459,(R (R Z4096 u12 12) u76 76),Z459,Z459⟩,⟨(R u29 Z1502 29),Z5552,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2241,Z6582,Z2241,Z2241⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7362,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z883,Z4476,Z883,Z883⟩,⟨Z1749,Z6034,Z1749,Z1749⟩,⟨(R u16 Z2454 16),Z6750,(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3452,Z7559,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3724,Z7743,(R u1 Z104 1)⟩,⟨Z1171,Z4825,Z1171,Z1171⟩,⟨Z1949,Z6260,Z1949,Z1949⟩,⟨Z2681,Z6893,Z2681,Z2681⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R (R Z3973 u12 12) u76 76),(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,⟨Z1381,(R (R Z5007 u12 12) u76 76),Z1381,Z1381⟩,⟨Z2152,(R Z6476 u88 88),Z2152,Z2152⟩,⟨Z2979,Z7129,Z2979,Z2979⟩⟩,⟨⟨Z510,Z4132,Z510,Z510⟩,⟨(R u93 Z1536 93),Z5760,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u124 Z2282 124),Z6620,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R Z3206 u128 128),Z7496,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z983 u84 84),Z4546,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1814 u103 103),Z6078,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2499 49),Z6798,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3528,Z7594,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3579,(R Z7643 u88 88),(R u1 Z18 1)⟩,⟨(R u20 Z1005 20),Z4651,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1835,Z6130,Z1835,Z1835⟩,⟨(R u49 Z2525 49),(R Z6822 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3773,Z7776,(R (R Z192 u76 76) u84 84)⟩,⟨Z1254,(R (R Z4916 u12 12) u76 76),Z1254,Z1254⟩,⟨(R u39 Z1996 39),Z6368,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u120 Z2774 120),Z6986,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z363,Z4028,Z363,Z363⟩,⟨(R (R Z1436 u12 12) u60 60),(R (R Z5046 u12 12) u76 76),(R (R Z1436 u12 12) u60 60),(R (R Z1436 u12 12) u60 60)⟩,⟨Z2183,Z6520,Z2183,Z2183⟩,⟨(R u124 Z3030 124),Z7259,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R Z696 u13 13),Z4332,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u16 Z1616 16),Z5978,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨Z2329,Z6678,Z2329,Z2329⟩,⟨(R (R Z3289 u56 56) u60 60),(R Z7521 u128 128),(R (R Z3289 u56 56) u60 60),(R (R Z3289 u56 56) u60 60)⟩⟩⟩,⟨⟨⟨Z35,Z3637,(R (R Z7677 u88 88) u128 128),Z35⟩,⟨Z1099,Z4707,Z1099,Z1099⟩,⟨Z1857,Z6182,Z1857,Z1857⟩,⟨(R u49 Z2576 49),Z6845,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z268,Z3847,Z7835,Z268⟩,⟨Z1328,(R (R Z4968 u12 12) u76 76),Z1328,Z1328⟩,⟨Z2067,Z6418,Z2067,Z2067⟩,⟨Z2828,(R Z7026 u128 128),Z2828,Z2828⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4074 u12 12) u76 76),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u93 Z1489 93),Z5475,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2217,Z6554,Z2217,Z2217⟩,⟨(R u124 Z3088 124),(R Z7334 u88 88),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u16 Z791 16),Z4388,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6010,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2362 109),Z6728,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3353,Z7543,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3686,(R Z7726 u128 128),(R u65 Z68 65)⟩,⟨(R Z1147 u88 88),(R (R Z4746 u12 12) u76 76),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z1906 109),Z6222,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2614 113),(R Z6862 u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z292,Z3877,Z292,Z292⟩,⟨Z1355,(R (R Z4991 u12 12) u76 76),Z1355,Z1355⟩,⟨(R u109 Z2115 109),(R Z6452 u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2928 113),Z7093,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z482 u12 12),(R (R Z4101 u12 12) u76 76),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u29 Z1508 29),Z5645,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2247,Z6590,Z2247,Z2247⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7369 u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z927,Z4514,Z927,Z927⟩,⟨Z1759,Z6052,Z1759,Z1759⟩,⟨Z2472,Z6755,Z2472,Z2472⟩,⟨Z3460,(R Z7570 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3729,Z7748,(R u65 Z118 65)⟩,⟨Z1192,Z4854,Z1192,Z1192⟩,⟨Z1957,Z6268,Z1957,Z1957⟩,⟨(R u113 Z2719 113),Z6946,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z332,Z3979,Z332,Z332⟩,⟨Z1388,(R (R Z5014 u12 12) u76 76),Z1388,Z1388⟩,⟨Z2158,(R Z6484 u88 88),Z2158,Z2158⟩,⟨(R u124 Z2986 124),(R Z7169 u128 128),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u15 Z531 15),Z4147,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5797,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),Z6630,(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨Z3211,(R Z7501 u88 88),Z3211,Z3211⟩⟩,⟨⟨Z988,Z4552,Z988,Z988⟩,⟨Z1819,Z6086,Z1819,Z1819⟩,⟨(R u113 Z2508 113),Z6803,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3536,Z7612,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3593,(R Z7647 u88 88),(R u65 Z22 65)⟩,⟨(R u20 Z1009 20),Z4667,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1845,Z6138,Z1845,Z1845⟩,⟨(R u49 Z2530 49),Z6829,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3795,Z7784,(R u1 Z200 1)⟩,⟨(R u93 Z1286 93),(R (R Z4953 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R u39 Z2002 39) u47 47),Z6382,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨Z2778,Z6995,Z2778,Z2778⟩⟩,⟨⟨(R u16 Z367 16),Z4047,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u124 Z1452 124),Z5093,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2187,(R Z6532 u128 128),Z2187,Z2187⟩,⟨(R u124 Z3034 124),Z7307,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R Z719 u80 80),Z4347,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u16 Z1626 16),Z5986,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u45 Z2334 45),Z6690,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3319,Z7525,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3644,(R (R Z7687 u88 88) u128 128),(R u1 Z39 1)⟩,⟨Z1111,Z4731,Z1111,Z1111⟩,⟨Z1861,Z6194,Z1861,Z1861⟩,⟨(R u49 Z2586 49),Z6849,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z275,Z3853,(R Z7848 u128 128),Z275⟩,⟨Z1333,(R (R Z4973 u12 12) u76 76),Z1333,Z1333⟩,⟨Z2071,Z6426,Z2071,Z2071⟩,⟨(R u120 Z2869 120),(R Z7056 u88 88),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z4080 u12 12) u76 76),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u93 Z1493 93),Z5489,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2224,Z6564,Z2224,Z2224⟩,⟨(R u124 Z3098 124),(R (R Z7342 u88 88) u128 128),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4403,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1712,Z6018,Z1712,Z1712⟩,⟨Z2381,Z6735,Z2381,Z2381⟩,⟨Z3373,Z7547,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z87,Z3708,Z7734,Z87⟩,⟨Z1154,Z4754,Z1154,Z1154⟩,⟨Z1936,Z6244,Z1936,Z1936⟩,⟨Z2628,Z6866,Z2628,Z2628⟩⟩,⟨⟨Z296,Z3881,Z296,Z296⟩,⟨Z1359,(R (R Z4996 u12 12) u76 76),Z1359,Z1359⟩,⟨Z2133,(R Z6460 u88 88),Z2133,Z2133⟩,⟨Z2965,(R Z7106 u128 128),Z2965,Z2965⟩⟩,⟨⟨Z492,(R (R Z4114 u12 12) u76 76),Z492,Z492⟩,⟨(R u93 Z1528 93),Z5708,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2266 u12 12) u60 60),Z6604,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3176,Z7390,Z3176,Z3176⟩⟩,⟨⟨(R Z932 u84 84),Z4519,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1763,Z6062,Z1763,Z1763⟩,⟨(R (R Z2485 u80 80) u128 128),Z6770,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3465,(R Z7576 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3735,Z7754,(R u65 Z128 65)⟩,⟨(R Z1197 u88 88),Z4870,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1966,Z6278,Z1966,Z1966⟩,⟨Z2742,Z6953,Z2742,Z2742⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z3994,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨Z1406,(R (R Z5020 u12 12) u76 76),Z1406,Z1406⟩,⟨Z2162,Z6494,Z2162,Z2162⟩,⟨Z2990,Z7206,Z2990,Z2990⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4155,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u29 Z1566 29),Z5856,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2316 109),Z6644,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3234 u47 47),(R Z7505 u88 88),(R Z3234 u47 47),(R Z3234 u47 47)⟩⟩,⟨⟨(R u20 Z993 20),Z4567,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1823,(R Z6098 u128 128),Z1823,Z1823⟩,⟨(R u113 Z2512 113),Z6808,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3542,Z7620,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3613,(R Z7654 u88 88),(R u65 Z26 65)⟩,⟨(R u93 Z1070 93),Z4676,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1849,Z6148,Z1849,Z1849⟩,⟨(R u113 Z2552 113),Z6833,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3811,Z7797,(R u65 Z227 65)⟩,⟨(R u93 Z1299 93),(R (R Z4957 u12 12) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u39 Z2032 39),(R Z6402 u88 88),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u39 Z2801 39),Z7006,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u16 Z371 16),(R (R Z4052 u12 12) u76 76),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u29 Z1474 29),Z5422,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2198,Z6540,Z2198,Z2198⟩,⟨Z3043,Z7313,Z3043,Z3043⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),Z4364,(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5994,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u45 Z2338 45),Z6718,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3325,Z7533,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3671,(R Z7696 u128 128),(R u1 Z44 1)⟩,⟨Z1119,(R (R Z4737 u12 12) u76 76),Z1119,Z1119⟩,⟨Z1865,Z6202,Z1865,Z1865⟩,⟨(R u49 Z2590 49),Z6853,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z284,Z3857,Z284,Z284⟩,⟨Z1344,(R (R Z4979 u12 12) u76 76),Z1344,Z1344⟩,⟨(R u120 Z2075 120),Z6434,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),Z7084,(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4087 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1497 93),Z5531,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2237,Z6574,Z2237,Z2237⟩,⟨(R u124 Z3102 124),Z7354,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4432,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1733,(R Z6026 u128 128),Z1733,Z1733⟩,⟨(R (R Z2433 u79 79) u103 103),Z6740,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3417,Z7552,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3718,Z7739,(R u1 Z92 1)⟩,⟨Z1161,Z4803,Z1161,Z1161⟩,⟨Z1943,Z6252,Z1943,Z1943⟩,⟨(R u124 Z2662 124),Z6871,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z300,Z3885,Z300,Z300⟩,⟨Z1369,(R (R Z5002 u12 12) u76 76),Z1369,Z1369⟩,⟨Z2144,(R Z6468 u88 88),Z2144,Z2144⟩,⟨(R u124 Z2973 124),(R (R Z7117 u88 88) u128 128),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4119 u12 12) u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1532 93),Z5733,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u124 Z2271 124),Z6612,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3182,Z7492,Z3182,Z3182⟩⟩,⟨⟨(R u20 Z941 20),Z4532,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1799,Z6070,Z1799,Z1799⟩,⟨(R u49 Z2494 49),(R Z6794 u88 88),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3496,Z7588,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3741,(R Z7762 u128 128),(R u20 Z160 20)⟩,⟨(R u20 Z1202 20),(R (R Z4907 u12 12) u76 76),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1972,(R Z6291 u128 128),Z1972,Z1972⟩,⟨(R u120 Z2762 120),Z6966,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u16 Z355 16),Z4007,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1410,(R (R Z5027 u12 12) u76 76),Z1410,Z1410⟩,⟨Z2171,Z6502,Z2171,Z2171⟩,⟨Z3017,(R Z7215 u88 88),Z3017,Z3017⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4170,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u93 Z1580 93),Z5954,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2320 109),Z6658,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3259 u128 128),(R Z7509 u88 88),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u20 Z997 20),Z4588,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1827,Z6114,Z1827,Z1827⟩,⟨(R u113 Z2516 113),Z6812,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3553,(R Z7631 u128 128),Z3553,Z3553⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30355 ok30355)
