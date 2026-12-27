import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s15130 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 8855392028460266979400) (lf 286731) (lf 286731)) (lf 4094074925) (lf 7315693637) (lf 3211625)) (node (node (lf 3691241495) (lf 828752501791981604) (lf 3691241495) (lf 3691241495)) (lf 57729796874309) (lf 139104127639725) (lf 123158389325888)) (node (node (lf 8486322021408760414342) (lf 1044943972181000200) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 134704738771141) (lf 974905) (lf 756691603112132638)) (node (node (lf 134702859460757) (lf 1071946878650286116) (lf 134702859460757) (lf 134702859460757)) (lf 1827019) (lf 3490077) (lf 1008900882987483180))) (node (node (node (lf 2483134469) (lf 1008922873220038740) (lf 2483134469) (lf 2483134469)) (lf 4228309023) (lf 7047274567) (lf 3416479)) (node (node (lf 3825377289) (lf 1062950677531951160) (lf 3825377289) (lf 3825377289)) (lf 127557845983430) (lf 13503521126143666995246) (lf 963886874261880899)) (node (node (lf 128105521160359) (lf 1062939679260966924) (lf 128105521160359) (lf 128105521160359)) (lf 119311441748167) (lf 1139548161054703836) (lf 1080950779504230430)) (node (node (lf 105015777091735) (lf 8707908139066776682552) (lf 105015777091735) (lf 105015777091735)) (lf 15101305037) (lf 3375413) (lf 8264961099116549947444))) (node (node (node (lf 11208417415) (lf 91269867290632) (lf 11208417415) (lf 11208417415)) (lf 46734412161093) (lf 16577781927) (lf 783715955963707422)) (node (node (lf 85837127663780156267462668) (lf 101158827950088) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 100344237589254090412032012) (lf 16175194349) (lf 711654507326717980)) (node (node (lf 15906218149) (lf 7969669061156398088212) (lf 15906218149) (lf 15906218149)) (lf 5973401673) (lf 8523620417) (lf 8264952085320225423400)) (node (node (lf 466999) (lf 1062977062656868432) (lf 466999) (lf 466999)) (lf 15101321375) (lf 3293509) (lf 1080963973643763766))) (node (node (node (lf 1946329107) (lf 747682760227078164) (lf 1946329107) (lf 1946329107)) (lf 13490512007) (lf 7449976939) (lf 95668450885678)) (node (node (lf 1400995) (lf 1044925280483049480) (lf 1400995) (lf 1400995)) (lf 1513271052884082760) (lf 1103514964915290292) (lf 1008892084880932892)) (node (node (lf 12282405043) (lf 8560172038198548529174) (lf 12282405043) (lf 12282405043)) (lf 119311374647496) (lf 3482023) (lf 810742495222071340)) (node (lf 516139) (lf 1990885) (lf 3408215) (lf 112158642372672)))) (node (node (node (node (lf 1335429) (lf 1080973870188331080) (lf 1335429) (lf 1335429)) (lf 8389107741) (lf 15906709733) (lf 3244397)) (node (node (lf 118209782145159) (lf 1044925283906158628) (lf 118209782145159) (lf 118209782145159)) (lf 57729259970569) (lf 139104396091565) (lf 138546787147840)) (node (node (lf 22542605918217) (lf 129749620490248) (lf 22542605918217) (lf 22542605918217)) (lf 134704470204565) (lf 7852597337) (lf 783713200876404766)) (node (node (lf 9002839869819446395028) (lf 8560118003799113007142) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1663131) (lf 3440927) (lf 8264961095818015064110))) (node (node (node (lf 11074183301) (lf 1008923972731666518) (lf 11074183301) (lf 11074183301)) (lf 8523341855) (lf 7449927719) (lf 3506559)) (node (node (lf 1261056277933637640) (lf 1044943975603830854) (lf 1261056277933637640) (lf 1261056277933637640)) (lf 15772262603) (lf 16040943791) (lf 1080981565829988419)) (node (node (lf 15637881001) (lf 1044936275599491084) (lf 15637881001) (lf 15637881001)) (lf 135804250415255) (lf 9335178535360133824700) (lf 918821193858514974)) (node (node (lf 135801968320663) (lf 1044942872669454404) (lf 135801968320663) (lf 135801968320663)) (lf 14832803997) (lf 3359035) (lf 963869282075672628))) (node (node (node (lf 4899020807) (lf 10402529288) (lf 4899020807) (lf 4899020807)) (lf 117111747322053) (lf 7584161833) (lf 783718705078321192)) (node (node (lf 10551960982613777399830) (lf 127550328242184) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 120960038027460) (lf 1990771) (lf 7527028272577902870556)) (node (node (lf 11745452199) (lf 828743700665794580) (lf 11745452199) (lf 11745452199)) (lf 6510288981) (lf 8389533793) (lf 954855485616947240)) (node (lf 3825639465) (lf 1843297) (lf 3342663) (lf 918844280247222336))) (node (node (node (lf 46732801187861) (lf 972858891627593748) (lf 46732801187861) (lf 46732801187861)) (lf 8486466154191170060422) (lf 16040943819) (lf 98960543318068)) (node (node (lf 88255274414891845003001860) (lf 1044926379994693640) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 8929188018558074372242) (lf 7986667575) (lf 8855337961075482624028)) (node (node (lf 64325255864357) (lf 8707908120375079010326) (lf 64325255864357) (lf 64325255864357)) (lf 761931) (lf 3211529) (lf 954857684640202796)) (node (lf 1564861) (lf 1892547) (lf 3391835) (lf 1135023662652096576)))) (node (node (node (node (lf 1335443) (lf 9298113888429124780108) (lf 1335443) (lf 1335443)) (lf 16980091053) (lf 16443613413) (lf 3342703)) (node (node (lf 963870386419851398) (lf 972868789379727398) (lf 963870386419851398) (lf 963870386419851398)) (lf 57730333745161) (lf 9298240007368016167084) (lf 1080973872671359048)) (node (node (lf 57727112241161) (lf 1098997064119549960) (lf 57727112241161) (lf 57727112241161)) (lf 1761367) (lf 7047159865) (lf 9297942726354516951070)) (node (node (lf 31339772698647) (lf 7969876246530466807864) (lf 31339772698647) (lf 31339772698647)) (lf 6510321741) (lf 3195173) (lf 963865983540789294))) (node (node (node (lf 1105927) (lf 1135030259856408672) (lf 1105927) (lf 1105927)) (lf 565315) (lf 16040927463) (lf 85766403784732)) (node (node (lf 1286299) (lf 1062968269717995608) (lf 1286299) (lf 1286299)) (lf 44535388921925) (lf 7584211053) (lf 1080987068958376032)) (node (node (lf 1417261) (lf 108857020432396) (lf 1417261) (lf 1417261)) (lf 8191327264458147414166) (lf 8523849841) (lf 1008893186406088734)) (node (node (lf 9076653869361651826838) (lf 972886377069412422) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 6510338135) (lf 3350935) (lf 900818889976905780))) (node (node (node (lf 42333143932939) (lf 138004547862536) (lf 42333143932939) (lf 42333143932939)) (lf 8412634141899923931268) (lf 132506789404873) (lf 1008898686447255592)) (node (node (lf 15100797085) (lf 1044916484389896200) (lf 15100797085) (lf 15100797085)) (lf 16040681671) (lf 8389566549) (lf 774704906270769180)) (node (node (lf 1433769) (lf 8560172037099036901396) (lf 1433769) (lf 1433769)) (lf 794713) (lf 925761) (lf 1134999473396121640)) (node (lf 532537) (lf 843877) (lf 3457357) (lf 1080973869248479296))) (node (node (node (lf 810733704834072708) (lf 85222218137622) (lf 810733704834072708) (lf 810733704834072708)) (lf 40136939708425) (lf 68727060930637) (lf 109955995140131)) (node (node (lf 8412526040113556504708) (lf 1044936275599491080) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 64327403610133) (lf 1112522164304265398) (lf 9298113862040845713436)) (node (node (lf 93091568025198314593337364) (lf 8560036937906308562980) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 680011) (lf 3326223) (lf 1135001672419377196)) (node (lf 1564851) (lf 1925283) (lf 3375457) (lf 1135024762163740736)))) (node (node (node (node (lf 1409359877) (lf 1080976069211586636) (lf 1409359877) (lf 1409359877)) (lf 4362592303) (lf 16443547813) (lf 3375481)) (node (node (lf 5972877333) (lf 101163324801080) (lf 5972877333) (lf 5972877333)) (lf 128107668906183) (lf 9298240007367613317292) (lf 1008918477656555596)) (node (node (lf 57728185999369) (lf 1044916484389896204) (lf 57728185999369) (lf 57728185999369)) (lf 103367511432038939215151174) (lf 2072827) (lf 900806791725056030)) (node (node (lf 93696104730989123407855638) (lf 891813886658396216) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 6241820701) (lf 3309863) (lf 95665967857710))) (node (node (node (lf 4764803079) (lf 10401988616) (lf 4764803079) (lf 4764803079)) (lf 1614019) (lf 16577847527) (lf 1080953531236483100)) (node (node (lf 10478020865789331144716) (lf 1071986464089030764) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 44535388872717) (lf 7584194641) (lf 123158389571680)) (node (node (lf 11068532865973856059428) (lf 1062968266563715084) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 48934106603593) (lf 1040481) (lf 783718698434543656)) (node (node (lf 3825655861) (lf 9003056051943247773766) (lf 3825655861) (lf 3825655861)) (lf 6376054815) (lf 3547567) (lf 1008905281033994292))) (node (node (node (lf 1543675923) (lf 107762541953036) (lf 1543675923) (lf 1543675923)) (lf 12027736542807803314182) (lf 8855486620552901755048) (lf 94562496806956)) (node (node (lf 303139) (lf 828752495148040200) (lf 303139) (lf 303139)) (lf 15973728458) (lf 139104664461525) (lf 900805692213428252)) (node (node (lf 1974445) (lf 8560262109091584475156) (lf 1974445) (lf 1974445)) (lf 123709622509769) (lf 3195139) (lf 9298113868637915480104)) (node (lf 101717040857256) (lf 843843) (lf 3424597) (lf 963882476215304256))) (node (node (node (lf 7822230220957683957892) (lf 1044920335768289302) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 57730333745223) (lf 110016824881924623630630988) (lf 116553870237760)) (node (node (lf 88859811120685952352403462) (lf 972885277557686280) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 102762974726248130400632852) (lf 7986913369) (lf 9298239962830412316700)) (node (node (lf 134702859493557) (lf 891802891542118436) (lf 134702859493557) (lf 134702859493557)) (lf 1810635) (lf 3375389) (lf 8855392013067104190508)) (node (lf 9224227824150015983770) (lf 7852597349) (lf 3228003) (lf 123153758814272))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 954873080621727816) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 4094074909) (lf 7852564549) (lf 3228009)) (node (node (lf 5838725143) (lf 90170356006948) (lf 5838725143) (lf 5838725143)) (lf 44535120437257) (lf 139104396091621) (lf 131952334995520)) (node (node (lf 8486322024707295297670) (lf 1062958370958917640) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 119311307415701) (lf 7986815065) (lf 8855193846986918133790)) (node (node (lf 6936804533563976614036) (lf 1098968476817162276) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1826971) (lf 3522845) (lf 810743594733699118))) (node (node (node (lf 4630618117) (lf 9298239993616737894484) (lf 4630618117) (lf 4630618117)) (lf 8523341879) (lf 7047274535) (lf 3359103)) (node (node (lf 5972860937) (lf 107762542051396) (lf 5972860937) (lf 5972860937)) (lf 127557845983428) (lf 16175194347) (lf 1135023662652096579)) (node (node (lf 12416524453) (lf 1062940778772611084) (lf 12416524453) (lf 12416524453)) (lf 122610110881991) (lf 1139548161054703804) (lf 1134993975837982750)) (node (node (lf 101717107859607) (lf 891820483728162884) (lf 101717107859607) (lf 101717107859607)) (lf 16980386013) (lf 3391797) (lf 900818886352961588))) (node (node (node (lf 13355901063) (lf 101165472088072) (lf 13355901063) (lf 13355901063)) (lf 46734412128261) (lf 15503777959) (lf 86865915412510)) (node (node (lf 12684861589) (lf 108856348868616) (lf 12684861589) (lf 12684861589)) (lf 100344827939109294114947084) (lf 16175194345) (lf 9297870667660967264284)) (node (node (lf 1062952877763674276) (lf 6789140490831622602772) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 5973401673) (lf 1024113) (lf 7527091329569755938856)) (node (node (lf 35737953542185) (lf 8707908156658962727000) (lf 35737953542185) (lf 35737953542185)) (lf 1827031) (lf 3162439) (lf 100064014368822))) (node (node (node (lf 3557007381) (lf 828747553519894548) (lf 3557007381) (lf 3557007381)) (lf 15503909063) (lf 16040960235) (lf 95668451393582)) (node (node (lf 1466531) (lf 828753594659684360) (lf 1466531) (lf 1466531)) (lf 5839167571) (lf 2023543) (lf 1080949679992602652)) (node (node (lf 1482805) (lf 972859988790345750) (lf 1482805) (lf 1482805)) (lf 123159866671304) (lf 3514795) (lf 819749694476828716)) (node (lf 1007679) (lf 1876131) (lf 3424599) (lf 963886874261880896)))) (node (node (node (node (lf 1204359) (lf 1135017065716875336) (lf 1204359) (lf 1204359)) (lf 12685058221) (lf 16443580645) (lf 3211631)) (node (node (lf 819742003734659206) (lf 1062939682415673380) (lf 819742003734659206) (lf 819742003734659206)) (lf 57730333810761) (lf 139104127590573) (lf 10939777088)) (node (node (lf 57727112241189) (lf 134148203872264) (lf 57727112241189) (lf 57727112241189)) (lf 9003002018649834406084) (lf 860249) (lf 7527055295275178770462)) (node (node (lf 9002857884217955877012) (lf 7969876236634862157862) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 9224371956932425629850) (lf 3490079) (lf 900815587818078254))) (node (node (node (lf 13221666949) (lf 1080981566769725526) (lf 13221666949) (lf 13221666949)) (lf 12819292319) (lf 7986798663) (lf 756694358065217564)) (node (node (lf 1261056277933621256) (lf 1062958374113345606) (lf 1261056277933621256) (lf 1261056277933621256)) (lf 1925323) (lf 16040911023) (lf 1135024762163740739)) (node (node (lf 1044936279962468516) (lf 1062950674377408524) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 118211661586583) (lf 8523800687) (lf 954849990877544478)) (node (node (lf 7010591510958326464662) (lf 8560262135479863541828) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16980353229) (lf 3391803) (lf 1008905279020466228))) (node (node (node (lf 4899282953) (lf 118757658394632) (lf 4899282953) (lf 4899282953)) (lf 117111747289221) (lf 62129453998121) (lf 92369916002344)) (node (node (lf 10551960982613777399822) (lf 129749619933192) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 129756131049668) (lf 7986913395) (lf 8855193845887406506012)) (node (node (lf 12819226791) (lf 7969822183543728963604) (lf 12819226791) (lf 12819226791)) (lf 5973385289) (lf 8389533761) (lf 963862685005905960)) (node (lf 3825639465) (lf 12986944728738600517712) (lf 3408201) (lf 954873077803057216))) (node (node (node (lf 117108525670547) (lf 1130522263658627092) (lf 117108525670547) (lf 117108525670547)) (lf 1646665) (lf 16040943787) (lf 1008905283517022260)) (node (node (lf 8412526040113757855906) (lf 882806686598234120) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1744981) (lf 69826975031351) (lf 900805695837372444)) (node (node (lf 64324987297813) (lf 6789149506826970382372) (lf 64324987297813) (lf 64324987297813)) (lf 1007709) (lf 3293449) (lf 963864884029161516)) (node (lf 1548467) (lf 1892515) (lf 3440987) (lf 116556688949312)))) (node (node (node (node (lf 7158066364012550996100) (lf 9298122895628379537484) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 16980091037) (lf 15906676933) (lf 3457393)) (node (node (lf 7896026205551422750854) (lf 1044926383417786406) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 99135754527527676485877828) (lf 8855504637150434525356) (lf 1080973874818842696)) (node (node (lf 31338833158153) (lf 1062977062656868360) (lf 31338833158153) (lf 31338833158153)) (lf 65426915254343) (lf 13872483031964266987576) (lf 783713205037154334)) (node (node (lf 65424767508519) (lf 8560172056890246201400) (lf 65424767508519) (lf 65424767508519)) (lf 6510321693) (lf 3162407) (lf 1008901980485582894))) (node (node (node (lf 1006706695) (lf 1135039055949430896) (lf 1006706695) (lf 1006706695)) (lf 581699) (lf 16577798375) (lf 954848888547205148)) (node (node (lf 1302683) (lf 1108004263508508699) (lf 1302683) (lf 1302683)) (lf 44535388921869) (lf 62129856913489) (lf 1135030262339436640)) (node (node (lf 24741897609229) (lf 118753162035212) (lf 24741897609229) (lf 24741897609229)) (lf 9076798002144061571222) (lf 8523849825) (lf 1080950780444147742)) (node (node (lf 9076653868811560468630) (lf 1044943972181082182) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 8523620447) (lf 3375425) (lf 8855392017465150701620))) (node (node (node (lf 42334217805837) (lf 130852286480392) (lf 42334217805837) (lf 42334217805837)) (lf 8412670170696942895236) (lf 132506789404841) (lf 1080956280485314600)) (node (node (lf 1843359) (lf 1062930883167813640) (lf 1843359) (lf 1843359)) (lf 130856783528134) (lf 7852433461) (lf 810733699129049116)) (node (node (lf 16174669993) (lf 972858889278717972) (lf 16174669993) (lf 16174669993)) (lf 729161) (lf 794689) (lf 92367432974376)) (node (lf 466985) (lf 876645) (lf 3244369) (lf 1135017065582231616))) (node (node (node (lf 954848892909928580) (lf 972862741730230294) (lf 954848892909928580) (lf 954848892909928580)) (lf 48933703852103) (lf 68727060930605) (lf 109955995164736)) (node (node (lf 30239724216359) (lf 1062950674377408520) (lf 30239724216359) (lf 30239724216359)) (lf 64327135043605) (lf 135805122822326) (lf 8855401011470265925660)) (node (node (lf 93091568025198314593222676) (lf 828752496758816804) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 104576584825608356753915930) (lf 3375385) (lf 94566456229932)) (node (lf 1564827) (lf 1990819) (lf 3408225) (lf 117656200593472)))) (node (node (node (node (lf 2483101701) (lf 1135019264740130892) (lf 2483101701) (lf 2483101701)) (lf 4362592287) (lf 15369543845) (lf 3449251)) (node (node (lf 3825393673) (lf 972878684984377400) (lf 3825393673) (lf 3825393673)) (lf 128107668906181) (lf 1957999) (lf 1080976071694614604)) (node (node (lf 11342766245) (lf 82468740972556) (lf 11342766245) (lf 11342766245)) (lf 103366625961301253300994070) (lf 2056427) (lf 918821190502973470)) (node (node (lf 93696104703966975552176150) (lf 1044936275599687736) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 6241755165) (lf 3326247) (lf 900815591442022446))) (node (node (node (lf 1543626759) (lf 85222083428360) (lf 1543626759) (lf 1543626759)) (lf 1630403) (lf 16040911047) (lf 1134992876326379548)) (node (node (lf 10478164980977407000588) (lf 1099008061853302892) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 59928820162573) (lf 7584161873) (lf 1135039058432458864)) (node (node (lf 11068532865973856059404) (lf 972858889278226446) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 5973401685) (lf 1040449) (lf 7822203205952626606120)) (node (node (lf 4362543159) (lf 9076843028238220197958) (lf 4362543159) (lf 4362543159)) (lf 8523603999) (lf 3178821) (lf 1080962875072053300))) (node (node (node (lf 10134659219) (lf 10402529292) (lf 10134659219) (lf 10134659219)) (lf 98531217821732469624815622) (lf 1049465172316979368) (lf 1008900885470511148)) (node (node (lf 319523) (lf 882795691481792520) (lf 319523) (lf 319523)) (lf 15973728454) (lf 139104664461493) (lf 918820090991345692)) (node (node (lf 1974441) (lf 8707908119275567382548) (lf 1974441) (lf 1974441)) (lf 123709622493385) (lf 3219847) (lf 8855401018067335692328)) (node (lf 12416630952) (lf 106994141370981130044981282) (lf 3473749) (lf 1008918473160097856))) (node (node (node (lf 954862087519248516) (lf 1062934734277804054) (lf 954862087519248516) (lf 954862087519248516)) (lf 48933166964745) (lf 139104396091627) (lf 117653516083264)) (node (node (lf 127005875314855) (lf 1044942872669356040) (lf 127005875314855) (lf 127005875314855)) (lf 102762974708232082422267924) (lf 7986913337) (lf 1080949680932519964)) (node (node (lf 101716973625493) (lf 972867685371740196) (lf 101716973625493) (lf 101716973625493)) (lf 2056413) (lf 3391773) (lf 9298113870836938735660)) (node (lf 1548349) (lf 7047258181) (lf 3309923) (lf 1135039055815114816))))) (node (node (node (node (node (lf 1106053) (lf 963880279876485192) (lf 1106053) (lf 1106053)) (lf 4094009373) (lf 7852564517) (lf 3309929)) (node (node (lf 5838921751) (lf 137999715794980) (lf 5838921751) (lf 5838921751)) (lf 57730333745221) (lf 132507057823917) (lf 131948912074816)) (node (node (lf 1384489) (lf 118753162035208) (lf 1384489) (lf 1384489)) (lf 134704738771093) (lf 958569) (lf 774706001621647390)) (node (node (lf 9002857885867424759972) (lf 1107975676206120996) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1728715) (lf 3359007) (lf 8264952088618760306734))) (node (node (node (lf 2483200005) (lf 1080980467258097748) (lf 2483200005) (lf 2483200005)) (lf 4228243487) (lf 7986864231) (lf 3383707)) (node (node (lf 5973155849) (lf 1044942876092203076) (lf 5973155849) (lf 5973155849)) (lf 1663051) (lf 16175194343) (lf 116559172321364)) (node (node (lf 15637749925) (lf 882806686598234124) (lf 15637749925) (lf 15637749925)) (lf 135804250415303) (lf 1139548161054572732) (lf 86869874835486)) (node (node (lf 135802102669479) (lf 8560181070686570725444) (lf 135802102669479) (lf 135802102669479)) (lf 15101304989) (lf 3424565) (lf 918833285130879028))) (node (node (node (lf 13356032135) (lf 107762541953032) (lf 13356032135) (lf 13356032135)) (lf 97926681079912863791333380) (lf 1908841) (lf 86869874860062)) (node (node (lf 990895282651873428) (lf 5368807432) (lf 990895282651873428) (lf 990895282651873428)) (lf 100344827939107644646129676) (lf 16175177961) (lf 711654511487467548)) (node (node (lf 1433647) (lf 738671708118220820) (lf 1433647) (lf 1433647)) (lf 729175) (lf 1024097) (lf 900812289283194920)) (node (lf 4362543157) (lf 14967038111) (lf 3211591) (lf 8855392018564662329398))) (node (node (node (lf 5704491029) (lf 85222083919892) (lf 5704491029) (lf 5704491029)) (lf 14430036103) (lf 15906726091) (lf 819754099167117364)) (node (node (lf 29140078370853) (lf 882796790993436680) (lf 29140078370853) (lf 29140078370853)) (lf 14430150867) (lf 8523800663) (lf 1134992876326354972)) (node (node (lf 64324987412517) (lf 1044917583902015510) (lf 64324987412517) (lf 64324987412517)) (lf 778333) (lf 3383707) (lf 900814488306450476)) (node (lf 417835) (lf 1925351) (lf 3539287) (lf 1008922871206674496)))) (node (node (node (node (lf 1335431) (lf 7896161338824648720460) (lf 1335431) (lf 1335431)) (lf 12685058205) (lf 15638241477) (lf 3244399)) (node (node (lf 963857191810515078) (lf 1107975678689460260) (lf 963857191810515078) (lf 963857191810515078)) (lf 48933703852041) (lf 139104127393965) (lf 8456265792)) (node (node (lf 31338833174537) (lf 1044953867785797640) (lf 31338833174537) (lf 31338833174537)) (lf 8117540287063797563540) (lf 860217) (lf 7895990176750040891422)) (node (node (lf 9002857885867424645268) (lf 8560262118987189125158) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1810525) (lf 3522847) (lf 918829986595995694))) (node (node (node (lf 13221798021) (lf 9298240000213807661152) (lf 13221798021) (lf 13221798021)) (lf 12819226783) (lf 7986798631) (lf 774708756574732316)) (node (node (lf 237595) (lf 129752774836304) (lf 237595) (lf 237595)) (lf 1663115) (lf 1080995317913796782) (lf 117656200593475)) (node (node (lf 3154485291) (lf 1107986671322202124) (lf 3154485291) (lf 3154485291)) (lf 135804116066455) (lf 115457101795695841518534718) (lf 8855401012569777553438)) (node (node (lf 9076653869361651925158) (lf 8707836088069808390212) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16980353181) (lf 3440955) (lf 1080962874132135988))) (node (node (node (lf 9740205152082650513412) (lf 127553751547912) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 8412670172896167502018) (lf 7047028777) (lf 92363473551400)) (node (node (lf 999903581552459926) (lf 81369229328392) (lf 999903581552459926) (lf 999903581552459926)) (lf 129757137707210) (lf 16577896691) (lf 9297915703657241051164)) (node (node (lf 16040452263) (lf 8560117993903508357140) (lf 16040452263) (lf 16040452263)) (lf 5973385289) (lf 8389402689) (lf 1008898681950699560)) (node (lf 466997) (lf 15101305049) (lf 3457353) (lf 963880277192015936))) (node (node (node (lf 117108525670533) (lf 1044920335634071572) (lf 117108525670533) (lf 117108525670533)) (lf 44535120453701) (lf 9224444023324234301610) (lf 1080962877555081268)) (node (node (lf 8412490009117514285188) (lf 891813885987192840) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 64327403610181) (lf 135805928259798) (lf 9298077833243826683932)) (node (node (lf 93089501971846011145191444) (lf 747687703466000420) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 778323) (lf 3326217) (lf 1008900880973955116)) (node (lf 1548459) (lf 1990891) (lf 3539291) (lf 1008923970718318656)))) (node (node (node (node (lf 1089541) (lf 963882478899740748) (lf 1089541) (lf 1089541)) (lf 1564735) (lf 15906676901) (lf 3482023)) (node (node (lf 1543675913) (lf 1062940781927301158) (lf 1543675913) (lf 1543675913)) (lf 119310502125765) (lf 9298240007368015970476) (lf 109959619084355)) (node (node (lf 57728185999397) (lf 1071984262045827080) (lf 57728185999397) (lf 57728185999397)) (lf 48934106488855) (lf 1024123) (lf 810734798640676894)) (node (node (lf 30239992635415) (lf 8707746009480191049784) (lf 30239992635415) (lf 30239992635415)) (lf 6241820749) (lf 3211559) (lf 1080959575597252654))) (node (node (node (lf 1543577607) (lf 10401972232) (lf 1543577607) (lf 1543577607)) (lf 614467) (lf 15638257863) (lf 963856087936163868)) (node (node (lf 1269907) (lf 1062977065811017832) (lf 1269907) (lf 1269907)) (lf 59928551710789) (lf 7584211025) (lf 123156242088032)) (node (node (lf 59926403915789) (lf 127550328799244) (lf 59926403915789) (lf 59926403915789)) (lf 9076798001593970114710) (lf 8523849793) (lf 774711499179786280)) (node (node (lf 1515577) (lf 1062958370958999622) (lf 1515577) (lf 1515577)) (lf 6510338079) (lf 3408193) (lf 9298113875234985246772))) (node (node (node (lf 25840603750411) (lf 134150821412872) (lf 25840603750411) (lf 25840603750411)) (lf 8412670172895966150788) (lf 1080992019110461640) (lf 92369916510248)) (node (node (lf 1843357) (lf 82468740972552) (lf 1843357) (lf 1843357)) (lf 14899822790) (lf 139104664576213) (lf 819740898383806492)) (node (node (lf 1974447) (lf 1044916484390387732) (lf 1974447) (lf 1974447)) (lf 123709622509781) (lf 7584096321) (lf 7822338313941447966760)) (node (lf 101717107974313) (lf 827459) (lf 3375445) (lf 109959619084352))) (node (node (node (lf 954862087519248530) (lf 972859991139221526) (lf 954862087519248530) (lf 954862087519248530)) (lf 57729796874311) (lf 62129722466349) (lf 112161125400640)) (node (node (lf 88859811084653856798556166) (lf 891820483057057800) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 102762974726248130400632900) (lf 974965) (lf 963856090620674076)) (node (node (lf 134702322573461) (lf 8560118002699601379364) (lf 134702322573461) (lf 134702322573461)) (lf 1827037) (lf 3408153) (lf 900814491930394668)) (node (lf 2056383) (lf 8929278100447367282850) (lf 3514795) (lf 1080987063388209216)))) (node (node (node (node (lf 4630585349) (lf 8855401042256591503444) (lf 4630585349) (lf 4630585349)) (lf 8523358271) (lf 1892455) (lf 3187075)) (node (node (lf 5972877321) (lf 972878682836893752) (lf 5972877321) (lf 5972877321)) (lf 118760746303684) (lf 62129856929839) (lf 1135019264605519939)) (node (node (lf 12416524455) (lf 1044917583901540364) (lf 12416524455) (lf 12416524455)) (lf 103367511432038939215151126) (lf 8389566573) (lf 954849988058808350)) (node (node (lf 93696104730989123407757334) (lf 1062950674377605176) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 8389369885) (lf 3391789) (lf 1008901982499110958))) (node (node (node (lf 2617434119) (lf 85222217662472) (lf 2617434119) (lf 2617434119)) (lf 1663171) (lf 16040911015) (lf 89620667678748)) (node (node (lf 10478164998020038606868) (lf 1108015261108060268) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 59928551661581) (lf 13577312605488510992464) (lf 131952335110256)) (node (node (lf 15906218155) (lf 90165322481678) (lf 15906218155) (lf 15906218155)) (lf 5973401685) (lf 8523751521) (lf 810740296198815784)) (node (node (lf 4362543159) (lf 1044953867785797712) (lf 4362543159) (lf 4362543159)) (lf 15101321431) (lf 3195205) (lf 918834384642506806))) (node (node (node (lf 14161207443) (lf 129752774836236) (lf 14161207443) (lf 14161207443)) (lf 14430052551) (lf 1080992019110232232) (lf 1080958479508570156)) (node (node (lf 1351843) (lf 90165322481672) (lf 1351843) (lf 1351843)) (lf 53331750395977) (lf 139104664330421) (lf 954848888547180572)) (node (node (lf 131953073684648) (lf 738672807629848598) (lf 131953073684648) (lf 131953073684648)) (lf 1008925627905638600) (lf 3227907) (lf 1008898683964227624)) (node (lf 12416614568) (lf 1892581) (lf 3539285) (lf 1080976068271767616))) (node (node (node (lf 1237015) (lf 1107970730551590934) (lf 1237015) (lf 1237015)) (lf 57729259986953) (lf 132507057873069) (lf 123156241842240)) (node (node (lf 8486322024707362447522) (lf 108857020432392) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 102762974726248130400518164) (lf 974953) (lf 1134992876461064220)) (node (node (lf 134702591025317) (lf 1044925280483409956) (lf 134702591025317) (lf 134702591025317)) (lf 1810587) (lf 3440925) (lf 9298122878036193493036)) (node (lf 4362575917) (lf 7047258149) (lf 3342691) (lf 131949851967552))))) (node (node (node (node (node (lf 1204357) (lf 1008916276150272072) (lf 1204357) (lf 1204357)) (lf 8389107757) (lf 6778560549) (lf 3342697)) (node (node (lf 118209782210711) (lf 972867689868099620) (lf 118209782210711) (lf 118209782210711)) (lf 48933166948361) (lf 139104396091597) (lf 138549404860480)) (node (node (lf 31338833174565) (lf 127550328799240) (lf 31338833174565) (lf 31338833174565)) (lf 121510330671253) (lf 958521) (lf 774706005782396958)) (node (node (lf 9002857885867424759956) (lf 8560262117887677497380) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1728667) (lf 3408159) (lf 819750793988456494))) (node (node (node (lf 4630814725) (lf 1135023662786642004) (lf 4630814725) (lf 4630814725)) (lf 8523341871) (lf 7449927751) (lf 3441023)) (node (node (lf 1261056277933637652) (lf 1062957274601717828) (lf 1261056277933637652) (lf 1261056277933637652)) (lf 1679563) (lf 16175194287) (lf 116556688949315)) (node (node (lf 128105521160357) (lf 101160438923276) (lf 128105521160357) (lf 128105521160357)) (lf 119311441649815) (lf 1139548160517701820) (lf 900806795349000222)) (node (node (lf 135802102669463) (lf 972885277557784644) (lf 135802102669463) (lf 135802102669463)) (lf 16980353237) (lf 3424567) (lf 954862082686713908))) (node (node (node (lf 108862792450183) (lf 108862053597192) (lf 108862792450183) (lf 108862792450183)) (lf 97926681115941660810297348) (lf 7584161865) (lf 774711505823563816)) (node (node (lf 1302559) (lf 118753161478152) (lf 1302559) (lf 1302559)) (lf 130306960629957) (lf 132507124990184) (lf 756690503600504860)) (node (node (lf 61026049777679) (lf 7969741118750436147220) (lf 61026049777679) (lf 61026049777679)) (lf 6510288981) (lf 1024065) (lf 918826688061112360)) (node (lf 4362543157) (lf 1826975) (lf 3293511) (lf 1008906380545622070))) (node (node (node (lf 5704687637) (lf 972862741596012564) (lf 5704687637) (lf 5704687637)) (lf 15503777927) (lf 15906726059) (lf 98966985769012)) (node (node (lf 88255274378863047984037892) (lf 972868784883023880) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 16309215443) (lf 8523800631) (lf 85770363207708)) (node (node (lf 31339638464533) (lf 1062931982679932950) (lf 31339638464533) (lf 31339638464533)) (lf 761939) (lf 3178761) (lf 918828887084367916)) (node (lf 94905178124558540946620442) (lf 1990887) (lf 3359067) (lf 1080980466318344256)))) (node (node (node (node (lf 1597575) (lf 8855392030659290234956) (lf 1597575) (lf 1597575)) (lf 16980091061) (lf 15638241445) (lf 3309935)) (node (node (lf 963870386419851410) (lf 828753601303609382) (lf 963870386419851410) (lf 963870386419851410)) (lf 57729796874249) (lf 9298240007368016167116) (lf 13087260736)) (node (node (lf 57728185999399) (lf 1062968266563715080) (lf 57728185999399) (lf 57728185999399)) (lf 9003002018649834406036) (lf 729145) (lf 8855220868584682405918)) (node (node (lf 1499191) (lf 882806687403638840) (lf 1499191) (lf 1499191)) (lf 6510321749) (lf 3178789) (lf 954858784151830574))) (node (node (node (lf 107763146588293) (lf 1080987064327864416) (lf 107763146588293) (lf 107763146588293)) (lf 1441187619047702584) (lf 6912794663) (lf 89620667170844)) (node (node (lf 253979) (lf 1044953871208480856) (lf 253979) (lf 253979)) (lf 1679437) (lf 1974385) (lf 1080987066810892384)) (node (node (lf 15772000427) (lf 972885277557686284) (lf 15772000427) (lf 15772000427)) (lf 9076798002144061571270) (lf 1040509) (lf 963857190132301854)) (node (node (lf 9076626847213796245654) (lf 9003074065242245660740) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1826911) (lf 3506491) (lf 98964502741044))) (node (node (node (lf 1006739467) (lf 129752774836232) (lf 1006739467) (lf 1006739467)) (lf 7822338331541218279556) (lf 108807456308923179341512744) (lf 918826693899681832)) (node (node (lf 1302685) (lf 972858889278226440) (lf 1302685) (lf 1302685)) (lf 129757137707204) (lf 2007157) (lf 774704902110019612)) (node (node (lf 1433773) (lf 9002839851673342902292) (lf 1433773) (lf 1433773)) (lf 729173) (lf 925793) (lf 1080956277062369320)) (node (lf 4362543145) (lf 123709958095064) (lf 3391821) (lf 1008916274136809536))) (node (node (node (lf 117110136348821) (lf 1062934734143586324) (lf 117110136348821) (lf 117110136348821)) (lf 57729259987013) (lf 1941613) (lf 98966986276916)) (node (node (lf 8412526037914533249156) (lf 101160438923272) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 48933972254741) (lf 135805928128694) (lf 8855392004271011168284)) (node (node (lf 93091568025198314593337380) (lf 7969741127546529169444) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 778315) (lf 3244303) (lf 1080958476085624876)) (node (lf 1548443) (lf 1925315) (lf 3318163) (lf 1080981565829988416)))) (node (node (node (node (lf 872488965) (lf 1008918475173527628) (lf 872488965) (lf 872488965)) (lf 4362592311) (lf 16443547845) (lf 3252619)) (node (node (lf 3825393685) (lf 1107976778201088038) (lf 3825393685) (lf 3825393685)) (lf 128106595147973) (lf 9298226494919463764140) (lf 963882476215304259)) (node (node (lf 57727112224777) (lf 972858889278226444) (lf 57727112224777) (lf 57727112224777)) (lf 65426780905495) (lf 1040507) (lf 8264952079822667284510)) (node (node (lf 65424633159703) (lf 9076680890955053170744) (lf 65424633159703) (lf 65424633159703)) (lf 8389369941) (lf 3227943) (lf 1135002771931004974))) (node (node (node (lf 2617319431) (lf 16844423176) (lf 2617319431) (lf 2617319431)) (lf 680003) (lf 15638257831) (lf 1008895937198424092)) (node (node (lf 1269899) (lf 1108013062084804712) (lf 1269899) (lf 1269899)) (lf 59928820162629) (lf 7584194665) (lf 123153758814275)) (node (node (lf 11068316684945203691532) (lf 1044953867785797644) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 1777753) (lf 1040497) (lf 7822194198753371848744)) (node (node (lf 3825655861) (lf 8560262136579375169606) (lf 3825655861) (lf 3825655861)) (lf 8523604055) (lf 3440961) (lf 954862085505450036))) (node (node (node (lf 1215997189164187654) (lf 135250333057032) (lf 1215997189164187654) (lf 1215997189164187654)) (lf 1630279) (lf 1080992019110461608) (lf 94568939257900)) (node (node (lf 15033680028) (lf 747687700647411720) (lf 15033680028) (lf 15033680028)) (lf 15973564614) (lf 139104664576181) (lf 8855256896282189807644)) (node (node (lf 1417385) (lf 1098959680724140052) (lf 1417385) (lf 1417385)) (lf 119311441764553) (lf 3162371) (lf 8855392010868080934952)) (node (lf 12416630964) (lf 827427) (lf 3391829) (lf 954875276826345536))) (node (node (node (lf 954862087049461892) (lf 1130522263792844822) (lf 954862087049461892) (lf 954862087049461892)) (lf 44535120453641) (lf 68726792233005) (lf 112155286855744)) (node (node (lf 88859811120682653817520134) (lf 107757508788232) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 102762089264516544363790356) (lf 7986913385) (lf 1008892086894460956)) (node (node (lf 103916265447573) (lf 882795692287361060) (lf 103916265447573) (lf 103916265447573)) (lf 1810643) (lf 3424537) (lf 7896161321232462676012)) (node (lf 1466523) (lf 1876069) (lf 3195235) (lf 1135030259721961536)))) (node (node (node (node (lf 1409392645) (lf 963886876946251860) (lf 1409392645) (lf 1409392645)) (lf 4228309039) (lf 7449944167) (lf 3219847)) (node (node (lf 5973155863) (lf 1044936279022436408) (lf 5973155863) (lf 5973155863)) (lf 127556839325892) (lf 13503584177088541573222) (lf 112161125810252)) (node (node (lf 15637749927) (lf 90165322481676) (lf 15637749927) (lf 15637749927)) (lf 103367511432038939215052822) (lf 139104664527037) (lf 1008893184392560670)) (node (node (lf 101717107957927) (lf 1107986671322398776) (lf 101717107957927) (lf 101717107957927)) (lf 15101305045) (lf 3457325) (lf 819754092523339828))) (node (node (node (lf 4765048839) (lf 90170355646472) (lf 4765048839) (lf 4765048839)) (lf 1613893) (lf 16577781959) (lf 85770363232284)) (node (node (lf 10478164998020038606860) (lf 81365202731016) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 100344827939109294114947140) (lf 132507192107241) (lf 138549404876924)) (node (node (lf 12684992677) (lf 675621313334919188) (lf 12684992677) (lf 12684992677)) (lf 6510288983) (lf 8523751489) (lf 7527082322370501181480)) (node (node (lf 3825655849) (lf 1062968266563715152) (lf 3825655849) (lf 3825655849)) (lf 1843423) (lf 3227973) (lf 1008906378532094006))) (node (node (node (lf 1220629) (lf 129752774836238) (lf 1220629) (lf 1220629)) (lf 15503794375) (lf 1080992018976014504) (lf 94568939765804)) (node (node (lf 1368227) (lf 972867685371379720) (lf 1368227) (lf 1368227)) (lf 62127843418185) (lf 1135041812513980628) (lf 963856087936139292)) (node (node (lf 3691421747) (lf 828744800177422358) (lf 3691421747) (lf 3691421747)) (lf 123159866687700) (lf 3449251) (lf 1134999473530830888)) (node (lf 516147) (lf 1925349) (lf 3359063) (lf 1135019264605519936))) (node (node (node (lf 2080563219) (lf 747687708499165220) (lf 2080563219) (lf 2080563219)) (lf 48933703852101) (lf 139104127639757) (lf 123151745310784)) (node (node (lf 8486285992611741450374) (lf 972886377069330440) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 117112149942421) (lf 974937) (lf 6420223629252828135454)) (node (node (lf 134702591025301) (lf 1062939679261327396) (lf 134702591025301) (lf 134702591025301)) (lf 1827027) (lf 3473693) (lf 963864886713696300)) (node (lf 4362575901) (lf 7852630117) (lf 3178857) (lf 138546921832512))))))
set_option maxRecDepth 524288 in
private def p15130 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x299e20481050c1d285e20481050866183e2628456836306c43078a1714cb2614531c4ff12f5285e082897b142e25b40868973013a257452cc1a703b5285e21a810501be285c0804a55886a0a5c206845a942f25ec0d28a328c1f06c421a823b020a0a641348a1d064a285a23cc5ef0c1d06c64bc803912fe041412c8973036225b423c81db0862260421780db14a7063c50485c70bde1664524c0f9028e24f20bcc4cb1306221414d83011492137c4f481790a4d28d6184817f09c111e608284790b7725ec0ed809d014625744a281a7130a07740bf84f989f2260a23cc1db12fe06c44b684790b76102c50bc983123f13d44c245bb92fe06c44b68039096225fc22d829b12ee00641198a5488f3006401c8233034e257404a894503ba05fc4c1891f08f210344bb82bd048a12c650b85ba88f3115c22d84af09860a6c4c089770a3a118415e8478836300e411980df086e279c080895d034a26140d885c50c3e16f42588a03813a25ea258c233003202544a28a4314aa25dc2068a3c84b325e401c8233020a04344b680df086e03fc4f181451302118421382590b8e17bc30784b109410bb64be8a35140629644bd82ed14a5296e2628435081204a422b4a5389fe2612176ca5912f610d42048a5b12da00dc00d85690c3e16f4052897305da25dc14b8a5294c30a5c22a4a5b886a037c52d8a5f92e6048452ec1a50201296e5278a59886a0a6452bc40914a7131422a4a518032293a51ec239147928fe2668a3e946f13c40d4895c946b25f44bf8a03146a25ec51b896d006e29444b9801b0ad2187c2de8a53052e25dc118801d14ab091415e891e94a710d4529898509f2260c0948a1c94a70bb44bb840d09e704a422d42ed8462007412382ed05de13cc4c1817f128928de4bf8a3512f610d45298a3712e5294e4bf8a51946a293e052897a949b15ec2c34a4b886a08ec13484f1052e13344bb8983003a0bb2279c01d048e0bb41758983081613ca51ac43504760a641348327064a25744c28035148215b42b585b10bde18442cc8a3512da036c216819701ed28d621a823b053209a41928a351309292626484cb1306102c2704a3581be14044b9812101fe11740a284af094e260423084250941280e4be8979146a280c4be4a478136257251ec02b147928fe27082eb060228fa51cc0db085e03da501c019147226142158a0294870bac1818a3f848e25da51cca3912da290c4ae8a3f034a026c4b94a458c4217cc1e54a3f886e037c51f4a43886e037c0d48a3f823e040251cc039003228e40264019802a007400c8a3e9483013404a8015003a28fe4a28977060608e42068a3d8536094a51ac97b0b8628d42878973034e04a40ed4a3b8466036c21780f704b6063c18884f08b8725e44bd8039130a28c42e1861d0ace006e00d804c947315b42d885c9141128de4f38a35813a2572519c0a512e528c6119842b0626096a4f1c14d13c5003e002800f082e0c041294a2f80ee28b62828982945710e4282814b8296260a03bc00500160c140bf8076945317bc2cc4a2789fa2612512c3ed0959288e4fc85fe944304a44b942ed8462100c1768246943f15b42d885c9140d271e1b1825d06bd0c5e11c89c683e3065c0c6401b8036005c48f41b188560c5c12d41af835e07c40d84a1d8816116a0b3c0d902cd063606d818c8b2f165c2b7c6170add286e1938268800f001c002808a831b108c01e80f6831306340f581888c130f0c12e832e81230114304408f8122002c0474a19854e0b5224cc05b00e1125624c83df0929167e30a859e942f18742e18a08942b106c07842ff85fe0e2a509c05b011928461ee83df0959181e2d886068c27104c30944f3899a1382277c4ef07ce13ca507c239073e0e8412a45a78c36169a506c1a70661282e42a84f91095280e01c8a02941310bc503c23304b128160158072940327142b344e989d228040264a038466096402685c3140318742b345d98c361762274c23301b6164c2e180f709d2096a4ffc43108ad27f6226874e93f708c412249f98c3a170a4fbc37d07120b22073c0d901cd27d611883fb050209120b3c16707fa009407449f389ba14924f8c05b00e508860578221010203224f7c4d909aa0fd24f6c31d13d7157c2c4482d905a1fe43fa85310fed20b64f5882f0a6a20b24f5c53f0a9620c2293c3ab0a4d01ee28c85250a4e133420883f480eb01d4003807a8ab700ac12745598006156c2ac45778c3615da4f4c40d0499279e06f81a3024204024f2c3fd01cd278e06f8437023e03fa4f0c1610359277e11c80dd005a004a163c413058e09324eec41b005a09422c8c61f0b21052e26684f08293052c0a481f893b70e842c2c2a7059101b603685848be3110408045bf854e0b62036c6250be101ae036806b0025040e06f8443020511e612285bf08f127661d1820f13af146429349d58c3e16f2304c443020116fe30486170b7d177e31285de93a715ec2f9459d8c4216722afc55f0bc527462d2861b0af9273e2de861f0c01184e231849088bf10cc22a445d88ba0f7422f45618ac2184a070c0e101c607e24e6c5b50af718842bd45a38c42168a4e5c33b05c60be24e4c0ad073a02f2174c2e9071515962b285df0639271e20b8252938b18742c946238b6617d631285848b1717d42c545818c4a188a2b1c5630b01) (q (ReplayFast.packedGroup 6 0xcac0eb442581be04740d2844101fa05340bc41b1811206c40d3c2f3034e13ba0d8c2f312ba237400084450361100e515800085e70bcc4b944018a1600021eac0df07a90ba61d0826900160a9c1df82e8806b00dc01a80df12d90ffe18c83730bc6186c2f54035806e00d44b6895d07ab068c0484361948a175a195c17f145906c60d8829f012a251451684cd082e28d20d8c09503622512182c44114b90bce286800085b70c9451342d780020c1412cc4f7130502260448984836300041b083051459023e2b68607089d022627e800080330e8412c400191ba000406d897d011210d400c826b05ae041450e8a5508ba116c4c18977095e0fdc1f08409098608c4143897f130225ec2148461011e2614265852b03610b5e4be8089086a08ec00c826b110a220c16b895d008609a420083c3065625ec1438977081a0b6a16bc2f30002065c4c28a0305e6063c16b897d011210d400c826b064a13c41f084f285e7000401b897d011210d400c826b05e6287452a845d08b6260c4bb83f707c21024118828712fe25ec00080db12fa022421a84c31302023c2148461130a03dc265859b07b616c42fe42f385ae04a44be42ed8086100216dc2db01462512080c23b00860cb4134400192da2374044804512fa10d416b89e712ba00d400c826b024228744c180df020206944c284cb01fe051452a845d08b613a44bb84af094e1024118898112fe109423084a10c16184430f85b10bee15c41ed800100ae24f216bc9730112237416b88dd12e625f4215808885b700ac1298251060e096216bc043148d0966153838a82f30b5c1c082da811325e400c808902f225ec13d88dc82f300640bc897704e223720bcc97d003209ac094845d09862604262897f08c2109c2578233110a08e4206845b07ce10dc219840312da26144c180db0a5605e41ff81b187b617e424f86170c1903e65348944811325cc044850f12f5022646e897912e600644be827112ee022407c41a186020d82044c40d011103e6050894481130c0c51e401b8c4a16a40f3401992fa006c00c808911ba010c4ae8a03086a0a64094845b143a0f844c1891f011f0c94276408991ba010c12c4047886a0f5200cc97d003623740478047025200644bd80a3128a077452c817f09f2261203bc3e508ad00664be88dd0032006c047807712da25e42178047025224f406d823300620014442888303ba076c0b0818f034202240d8817703f20bcc07c85950c3e16f4176835f01aa27c2179c97d028a051c4c08431098611ac25641b1885e036c11989450ad603e42ca859b0c3e16c42de85c90362260421884c308ae0fdc206897705e6091a2b5c145028e260421884c308ae0574205820b0315011e03b8046862b0efc1e742f3881a102c179897680ef2374020895d140601044ae808f024202544a2807703b6260c0d2891e811f25cc4bc88dd149e25cc018800504b201044b680a1128a10bc08680db003208cc02683150ad215ac4c2861f0bde0ca42de859905da28e44f8835f031e034404742ed85da290a00dc01b11b916ee11c82528a3f10cc22b44e9886a0fdc06f81210122116c0d2829914c90bb6181830505da25da258c17f060a138223cc17f03b910ae04d80a512ba25ec200c43504760a6450d43e987d20fac00943d79452171a1eac40d14c10f4e1e1838a85e70bcc4c14259948e25ca0d8c427140d006e4be81b1003604141fb8259086a295422b8977098a10044bf425987a6006c12c896d020a25e41ea8a6708622604082810d12e600dc0ed83d707a2294a1eac98507ee22144bf83ff0802260c4bb83d507ce100c53141d982fe0762201c23905360c0427089e909be083c29343d588b60a6c53143d3803609644b6810d12e604141fb8433142e116c4bf840112ee0a6c2dd4259803604141fb843708ae116c12c897313ce25741e989770802299c4bf43d38536280a12cc0a512f6131414c825912fd0c5601b819301ee164c30e856714a20132176c4031305006e00d83d307a20fdc176831507aa299200dc3d307a20fdc176831507aa25ec1eb842b12da00dc00d85690ad6187c2f785bd0b3203dc0c78a5b149625cc1968a4688570c5421a80df14be0f4c1e883f705da0c5452783d5886a08ec14c826908aa0c9419384af097e26144ae8981006a2904295856b08f2127a18ac9790072006c1e88a1e85db0f5c1e8897f07fe10044c1897705da295418a897b07aa26142588037085625b2258c01b0ad617bc2cc842b12da03dc0c98a208857048451943d5886a08e414b826914aa0cb44ae809b14410c5614b8239060227a415382cd07420d8a176c3d112f200e41768437086625b44c285c3003213a2176c03912fe10044bb83ff13060f541e882ed12f6006c2b685b10b9228c44c284cd07aa0f442b6856b0b6217bc2e4859904b628ec1888315146e25b2176c03900320a6c180804d0ada16c42e4825b06220d820d8c97d03620bb2122c29708b106c60d88409020a091421a860e848b06c450b8985020a25e401c842b14ce0f9c1f28437086225b44c0810d12e609144bd8a310b8e17bc2cc81db01b6063c5244245820a04344b981db098a117414d8977003210244c2824509ea260a122c039046612c44428883048a091c15782eb091e124c270851f027a05840bf81f9128a0684534c09512b9) (ReplayFast.packedGroup 6 0x164080886f114206ac047888b024a09143a182b9114d023e1c4837d059a15740b488a70b0600ac2964023802e0e241be82cd0322228408088b50046229c077888b0976023a077c37d070e048c0cf802d083615c414a856d01de05ec18741018876130c094824508ae229c1fb849e8117225400b80330c0e051c2b785690ace27544fc82c7115604044e280f7031e022a080c3d1084610b445a88bd02020a5c24f88a6828f09dc147828d115622d417688b08117159c4fc80b501660b1c4558043011503d60a3842901e9181e44a8389070604142fd81091116103c27682d88bfb04140a384ed1171023e084828f0846023a065c3bb019517ee44a8111116914a602285288bf3130424ec38907060b6216dc2db04d612722fbc4f105a512762048431093917c64238275109117be04c883a88b3102422c43d387fa0f4a2f6c26b08a917ae21b84568bd3025443841218242115a2f3c40909260f9422a45e38bc60a2414788a28bc7212414088448baf0c942e9c4fd10ad12661c4838305a50c2e015849880e302d4058837d070e01cc18580708ba302d4059832701190fa605a80b707d1173e12684948b9b2114016883e886710cc15d82b710b110ce42d82bd114505f61d3820f086503ae0be80ea817f014c05f45b78b4e16da234c51b08d20e2a2e4c4d709b60fd22e3c9a9120e09c44d9426584ca05e22e1ca0101ed1706109824c8b530eb42d445bd83fa16aa158c37105620bda2ddc20101ca072c0b940ed882a03b21f6c41107da124a2dcc3e7144916c620a80ea8b5f0c940d845ad883210540d44347868e0be22d5c12d027516a610989d6894f129c16c448585c60cec18e447d890a11f41fa433384220cca1c0c3810599169620985ba8b370e8c12643338746165a0d2c1a50665166621285dc84c7098c1fa45978912275a2c9c063017916362ec82f48037057c00d440d8af615d2122c40d0489160e205840d135d0fb61f684e08647106c19141278052049a2b8c41b005a094a047c3fd011d15be00b8033009915b6091817d01dd0c8e01685ba811f023c026432186460c841c544058606096a00ec41f00390c5e0158316824f049c207817b01dd05a60b484048ad7101c4fd4405880a03a22aec407093d0aa615482508ab710d414b8a1c8aaf10d414c845a8a5b0a5c0d34529888603fa01ec03d032203da293c5d906210f4e2c88601089d0b9617283d28a4b106c07642cf878616fa165c2cb06f20b3a1fdc3fb0045148e1c1838905a91486184825289f30f1c06644f38792035a278c431081212fc22b44ed898627fa274c3a1079d132e1d181f8870b118418a430b82fe0c2a00eca0709660072011c023070913261e384b78456033202bc1e90365000e02b856f000512862098148862f0c2418b449f857227ea1fdc9cf07f6113a1ebc43b03610b6e16383d705b50e1615c89f48297052c163437f86fe0e1416a449d897e115207ac0570b2e03d20a5c5c9029603d221ec14d087a03fa230c37508c111b61df8a1888d7110c0d8446186f20b52220c0d913c910ce28c89f2817b02b405e40cb815e032a074c0d901d102fe05680be818302b406040b9815a02e205dc0ad0175032605780c881eb036c07a442b8a2e14b2213c5b90b1910962dc8582880717bc2e344018c2a17421f0c6150b990f6e30d85a4860b188418242f38c420bca1b9c6210b9d0c1e312830686bb185c2e942e98c3a0ba2195c5ed06e50c462f58372860f179c1b943058bd20dca0f3c5af03cd0bfe2d681e685e716ac0f340038aba000a174c55700050b6e01f8a3885af037450a42c7807e2822134c5190a4d059e08a816684b708e42ad425984720b1a12ac23913d103fe06f80fe818b02c406240f181ba03c2077c0dd01dd03ae06e80ea81db0374076424f8472093a129c23904a9094628d846c849b146429242478a32148a0fcc5190a4106c611d8268819b02cc06641a98a3214a20d3c23904a1068611c824c811301040444101887e0402081c0450205067e11c89dc82eb05d40fc417786f20b620a5c5b10b35052615382cc8113037c0d485f0803b288c227400191ba000400e811912e604444b68105011206940ed40fd81be069422080fc81f3037c182401d91ba000400e828912ee08e4148897b04fa25e41358885110603e4181802b0ab6094c1f083dd082e260c0a4832509ee26120a4c2e906b903e646e8001003a0a244bb8239052225ec13e897904d603e4193804304d210fc4c281a104b103e607c88dc807318842eb4037939a08ba00ec01d080225ea01ac30705fd0076000801d05b600e200ec03911ba0bcc00e8037006a04744b640c381b6051c07a401d8002289c00e81a712b902461188246803b0224048896d11ba0bcc01c8095128a10fc000842301860a544bb823107f600740a4844f0bfe18742c9818d0a0a063c0a541498002108c06d81490b8217bc2fd859901ea06340c784f1080613244c0849d07b505260008505130605fc0d840c3847600045178268812323741798039110a220c06f80450886047404880ff012a06940cf8149128a261406182d702ee01d207bc0db01ed06c60008a3f082212dc4bf4039800206c401c8329144d00e60008a2712ba23744bc803905e60004210823303620c4412d85c70bde1664212896d01b603dc0c78095128a))) (q (q (ReplayFast.packedGroup 6 0x271402c401d804e21340178853083e008c00188490966023c023885507f2113c30086030b220d7402088450472104c01e883f003a00fc0458493055e0b8200ec4b3083e113c2ff89c5000a00c400e8847009e210402cc0c3107100f6013884d004612cc20f844f0bfe271400180b5016e01dc4ef8123023600c44218841003a00f4423804310790106013884d004612cc20f8040808f009c4268853083e21242598023008e01044224047808e009c4268853109212cc02c8070811f009c42680230006050401083d3107d01c618080b1062e1ba44008065107501661c48383052a0b4a023c02700b2213201fc015005603a40b5883a805f009c42685d3004e2134017803f008e0a5402cc50b1095011e01f802f04c2009c4268845109209ac0238423108210f408e850d1085011e013884d0976008c020c3fb10690086013884d0046000c0988020807f211c017826b007e21041638027109a211c210826b0046100c3028041047e212425d844f0a0a14341fe8855108620fc2e680588043050441a883f00421102020c027053d00fe017826b108e00fc013884d0a1a210c08e80fc807f008c0a2814d00822102017c00308c6009c4268849008e12ec01f85050d261a440178854807f2124013884d0bc617c4145884b064a0f5c007803e808f009c4268003082200fe2828854804f000c20484c5014a10c42f680030812131401f809310860294047883f0862118c0388847013e210401182c70b8a009c42284550536143c425403f90ae02940388847013e21040118003007e210c0c982da807f10c40018463007e1314011812908b209ac02384ac814b01c424c409f80e2000c1c48383023e17da049c1290a3d01c61c1838900e20b62047c12509e101c600184f1011e0a6442581290a1e210a013c02713aa16442b58071055e04c406d408f886a295c0014089864a215a020c03f008101c6013840701cd011e0a28041885e052a017c4cd07e9008e001802f004601040238a1700e2022404784ff112d023e08484ff111902264488109110d01c6082807080f3093424840718812050403b84c500e20f944fb849280e310243074047820a102426285ea808313142048041008e10dc0904041808e01c441e804113c61272038c02f1086027c4254047805e212c023883d0bde011c2628409020a07cc0fb8079011e147c0d98105098a102428f8857005e07645054047820a011c038808f00f300a403c4071805e13142048105016a0e0c1c380b30a3e02240388005011a0cbc21a845681130414204851f10ae02245054047805e212c262810503de0df40fb83871076011c03b883f0112062c42a830f05e205ac3d9824d0f6e14c43da4089820a0e241c1855b0bed01de0168078808f20ec017884b098a0df41c3830d108a0bbc4258409020a0e0c1c3851f10ae115c278843510a6211c19783130a56207a011c003005e041403b8023082a01e40a0802901d6011c044884d1096142442a40898112024c051886c812704440518860811322bc0888890808f000c011810500ee00bc03c8029000a022407c8047012621e4439850310f9024e04e809510cd011e425883b013220f2011c10507120e0c0938023008d022605a8383070e02cc020808903460f54197809280ef01dc05280f502d1029642180f7109901de017810500f200a403b8843109a1444425407780ee22bc052889e80ef046443180a3113500be082838906fa00bc076841500f2050401682c900ee03bc0804077898a01dc06d410182022134420810f108503be1c480ed020a01e40028383008d03b6017810507120e0c04780ef108603dc076884c81df0414017808f07120e0c07780ed02d103be082802f011e0e241c180f501db03bc14c82d4811f05ec41f8841020e210a017c105005e10242ab80ec805f0414017800500f2008e1c483830046049a017c105016a07bc1be80b7011e00bc0a089df01d627dc2fc85ce805f023c08281ef06fa051c262845d08ae0a6c1f383e507d227dc247802f096209320a3c127020a10f424e408f820a0f741ef8413081210544fb812701fe05540a7808e824f059c093884c820304040a3417b82f6044c086887e82f7223c084888082d3227c08b888081eb046407a416782ce224c084888882cf044408b887e828f227c088888e824f2104085883e82030464086889281ef045408c883e81eb2134089888881df131421b845881db13c424c40db898a1024249408f83de0df424a849308220932045c0b5016e0fbc1f8801280f305040764003800622b202cc4190ad9013e05a80b701be01140094047887a0b62001c85d10be000c4274023808a0b52001c38907060b6401188a10006005c05a80b1008e013c082811b023e15bc44588b50ad20ff44ea859101d215740b4816702c6229c45d886f00560c2403c404f887a010404d887a8047000c1c4838305b204741c48383029a14a416a4003802e00cc027838906fa0b3444a80db011621ec011810d0bf60424450888b024e103c43785fd00b2000c1198231115603bc4534023912a00cc02780f51172011c2b78a010045011e13b828f050622ac45a88a70986011a011c04f0066225407a88b9011621ec06d801707120df416681f303ee15bc2b4856713aa16444fc82c7115610ec01180f7031a0f6445a85590986) (ReplayFast.packedGroup 6 0x8841fa433188420cc21f4c06501750f960e681d10e790f7e29c85530fc10af61ef82bd12660adc49742bd85760af44d343df937e24e415c89ac87b7056c22d43d9840a062a1a4c229004508ee13a828f11e908861ec823b0441022e171806501160c1a04fc09f05b508f61a4823c87b3154c29c868e8083081402043d784fa23da0c8c18b00ca06421e9c22505fd0f4603180a68767121c2d443a984221224123438f8422165a1c4c24b0b320be2055c34d009602aa1c3c2db01060672110c2210d010c3610980c4847b0194186423b877e08ec11e82d487070e0c1e7438187460da61de83ce82970a240a543618afa176417b435d87ba0f94249434780660a3c026433187fa113a18fc9d70b520e8c06b431786b60f3a189c0650336062a039c77908ee203a005c00b00e50c3e487851d12210c3605d830993a60f2a181c38f07620d844e542ff810e293401142a988fe0aa2179c4e5063d08360ff820c85e3271c14f836283630c9c0d842ef91f20a0448642ed830a0c5c0c1420d840a0832170c3b3076a0ec439742db8436008a16bc3c3066106c602181b0816b0fd409780b48207083c0d44045820600bc02242d3875a06a2106c2090ee101be106806e858f0a244d3419f8a721f520c4c19f0342096c20b8188857f102c2078184807f081401f42b18906121c129412b81ba037c09541198e0a01e43604115844a1ce2077c0ef1339044e4d889bd04fa2412088c4330005043620981a080db01b40644107820e043c086810b022e0452087c1070232043c08a410d91b204444b54107821a0ac4083811302290ac64c4810911e104364ba8971021a2382155c2ab0562042c08b88e68563237c088896e8557261c486810913190a6e1f383dd09bd0106029847500810a661128022852f0e9c4f7824c848b0d14041819d0045080e26982028203088c08041d984460762090c0671395040608084e70b12169c0af81b7024105962d181708273167417981650271080e1018245049502fe1a280be84c3018c10180ad049205b41b582608493080c0318249010d05de1ba817683b30edc0ec401f8422007a0f8c1f10d6509160348244852b121c0fc426f8106029a131c4cf04c509a629d86f684cf0eac243814884c711bc0fc40e7840a01062d580e7008109861ed82fe8337066c2be416f8b4605ba128c5b7045d092e101839900d202f2124c57d07b605b2122c9d102e108e623282d8844314ec35c4073800a01ca105c3bb04520322065c229019507de0e081d10f7d03f61e180fc83e319f429a86b483df0aac17241d989d610aa0d1c4a909560fd20cec589033715dc053419985b205e41558262829b0ee419e814c832f0d3412082f506e20afa09dc0e7027505ee1e280cc81f303e40bd41938eda14ec3c0413781ce04da08ac8e311ae045447440f98a7603e2013c3b9004d064620680aa83170e640c5418d873207fc0c5c065017905ee0bd87f4830f07440e9874c82f714dc3fc416b8416136c2458246828b05142c44169841227220b3c25f02f102d623e80b507e905361718026829709bc47e414782c206aa0a2c5770151024e04987f90a5e024c3fb413189c610aa091c0390ae9048604081988127024c29d883080df0ea403740938a6a024a080c3bb044103f61bf833081f3154441740f7890e09a207ac25d02f103be15e898e81db0dd41c040eb8b7a039e2cf857e8187092416540bf810a029a05bc54b0d5e1ac41fa40b585560942052c219042e1e2204fc623045d01be03780c4812720c42a387f881230ee4064408f894612941fa4025877e0092045c369056102261c7834680630a9c01840878406164a03cc205008101de1df85be80e30efc274405987420522009c417002500b60168524809f0eb42e04045808a11aa023c02d05ad01061cd80be807f0e6c01b80be807b0e5c0328209017900d60fe822e80631284164402f810e1322013c9ed0191009616c8379079d008e1dc80830191008601580350b49007e2468268803b06740ef819a802700ac290400f804e2134009826b0bc6212413a88470516212c28284fd10aa215c007843f0b5d004e013884d0006004c2608853083e12bc011808f0a16143428284fd1096210c42a8857082200bc266883f09620ff441d844f004a18044ea859101d2058c27082eb060202444224013803a004c1c4838305a610e400f8856803b004c1338013003a1744425843b10a61074013884d109212cc145808f002610ec4248027109a00742e8884b0516011c1f283dd000607bc1be8078803b004c1f480150876214c0f9843f10ae110c42083e507ba009c4268023000602c40fb883d0366065c0f8859513aa16440108493055e212425989f50dae21142e6802b04960ff4074883b00d21f12009c027109a007400985e2805f048c075401f804e13f44264013803a09ac013884d016a02dc00983fd07f220fc42a89df001e2124145884a802700741358027109a004c42a884904ea0a2c423884b001e175c0d84013803a009c4268013000a212413582750516211c42581b109ee0222009c4cf003a09ac00188350472009c426802f10a6107c01181ef03ee17c42d28849051612cc42583031076007c009814100ee0b5c0918186802720ec0278841099e02d40f781f7016e20fc0c5816b0cda03a4009858f0062)) (q (ReplayFast.packedGroup 6 0xf3a0ccc68d0022190c1e08517074608dc11a83cf024e0d64068867b0c620edc05683990a4e08c411b8399069e06a20bbc0d10c61004600883a30331039e1dd822900460cf40de401183c600440bb80e7081a08c411b81a703561a8431a8397038506ae28a81ab0c660e740d641ab877202bc11b8235067a0dc40d541a78a2a0e941e783af0d4e1ab434683970106086c0e3401183c605dc0738515015e08dc11a83bb034e020c20686a1072e0c1c2bc803d002218d20d3c3bb045205dc0738515034e071a0f1c17701ce14541de83cf06ee0e3412e82d700fa078c11483bb038d078e1b486a702ee0ef41e783a5071a039c31f8231046e070e03281c30079071e0578237046a0cac21380c881cf05dc118823701ce1aac1de83cf06d20e341d083a50d461a7431d80650d12071c0e1c57d0bb20d3c17b40e782ee0c541dc838d073e1a8c19e812b01ce17820dec5890abe04aa0d6c0af046e08d41dc8345060a06ae2f0812a834f0e3418a4199862a05de1ad8359066e066401c8177077204ac2f2842705b6069c34641a980ca0bda0d3c3b90256068e2f284270691039e1dc812b0bca109c05780e703c6008a0bbc337046208dc35081770d5613441cb82f482ef05dc1ca83990d2e18d4109867b01ee1544354419986b20cdc2f0819906ca04ac33d853b0d5906661ad835903320eec1dc86ac8333178419b80af046e08d409586a102921aac0bb85d5060e145c3564177866e08c411b82f505ee133c032804f0c6905261188237046a1454268858d062104ae11b823301060c6a093c40d0cf1043e17d836705f9024e04985530126151429c87fe821310d40bc40e7846a08dc18240e3874606a2004c009044101ee004807a816b002405a40df80120a5a06ec0090345036e0048198811f002404740b780120fe2035c00900d5026e00483f480230e9418a400d841e1382004c0e30012003406d809b05620f8c24381a7081a004204dc00d098205641f883e3092e01dc04d4011885e1062006c00d02920eac008809a801b004406d83e30012094c00683a70135003600880dd001a02da06ec00901b60f8c129801102aa056c0ac809b0b52275c217817d03f605da008c0db07c6002450781490022069a06dc0db01ce056c0ac810f024e04ac06f80dd01aa10dc24586870cae103c32584771242248c08488ca8257043c04d412781b60b2a087c0db0b52039c0ac815b02aa0fac1f183f30596043c0fd820f02ee049c1df83a303ba07e42708457025505de33a862f0cae103c330864b0cce01e409680e5026d049e22081270a82195434f863d0cbe19bc0e1803e824f194433581c3024d043e06d82cb0b52039c0ac815b01be03744eb83a302ee0c5c2618215083206ac2a08651021e049a0d5c0df01ba195434f863d0cbe043c01f40e781b60dec165800d884216a41f583e301be0fcc06e80d3077e0e8c18f81f9079e07a4107821109c2103422a81ab001a05440ee810707f5003623e800d01cd06ae33a85510d35039e23e841f087e00fc2a8865c816f0fc41f583e307e602da06dc0db02b2038e21e841c81c307fc01b818c816f0df433e80b70d65036e23783f107c6037c06e80e30926036c24b81550356041c0d680e10cae19d43178661081e039a070c3f101b60f8c249815b01c2125a093c6370cb600fc34c40e18886037406f810f024e14640de817d041e038410a822f0b6a14ec2bd84330c7906f606e80df08d506b60ad804f08f20c320d5c15b02aa1924323864f0c9603ac31580d50aa61942075c05301d601e2071c3f107c616141d5817709821242008c40d04a5003606f800d0022038c0da81bd035a06ac194808c891710dc33a447d8d0618bc32b80410cc111ae0ee8106883f086410d8640881f195c31780530ce90df61be854d081d0df634385550d750dee20f86830a861a1a18bc37b06fa03820f8c39f062d026e04d81f088b30e7c18a433184fa0cc2169c21305a5102e205840903f1115e1cf831708b5113e24382ca85e70edc17943e987320fa21c1c37d0705052e140814a881b0e7c2064139840204e20ccc3c3033102d604780b4817f070405f410f836a043a08ac21b0229110e0fe81ff0c59108607c84210d1614f434143ef84ba0fba20ec41d0d05110610e82190cc504ae06f80dd020e04ac29d8654887f154431c443d8a76154435e41c783fe0e6c05e41bd838e06f4332443b85c60e2221bc53b0a8e1afa219c18d0d4910be2a9853b0d690a561d58294885b0ef41aa83ce86d30d541b44387868a0e1a214c34f062510862aa85410d79107e2a385510d75107629b868a883319f429c868a861b0eb4186440f8a921a0a206c35b0629101e12089a886d30e7c1b440a1869a064204dc5530a8a1a1a04bc09711aa257c050893e812f025c466809b1291025e04b809511dd0dc628a839706090b061cd806507d209042bf857d08021764160837105ed0d2e1a58241072a0bf20cbc395032d0be626982f887fb272c1fe8022833b06740644403841e09321c4c39900d20e220a6c08302990ff62ec858887f7192c329853f0ca90fbe1bf860880f710e44eb846300f50886231843b07dd01b61da806d079502d611080b4852f088414b41a38442068a0ccc2210331023e110808e87f308842e4406b844201aa1fac22113dd01ee110807a87df) (ReplayFast.packedGroup 6 0x2d62ef8484811315e4044857c80db01b40e1408f80c6066a045c477040e04ea044c5d9015a022a036c089019e006c170853903da02d410e801b024e0d440f180890b5211ec02783c9011e1ebc0be80b706be01b416e87d508a2097c150406d81060e44036822502aa1e62047c391039a023c3f580670242048c118408f809e133c1c880bf05ba023c3ea40bf839a0804041806d017e089407281530f3102fe1e5806d0be6077c0b7408f8b5211ec241804f09aa026c0478166811313cc00d80b503c614e409383b1067e1b9c0df83c70af215f42ef85770bb202fc3d7820f02fa1fac17180650112133c27a824d0632095c23040bf80c6073405f80a70f8601f425b40b58036049c0f1838f074e0d441d484cf091216a429c86e70fd60b8c0328389032e1ebc16e80b50fa9051e0ea814680e701cc411404d83de0132090c4d3024108de15d88c684630cfc137401b8036070a0a9c153046108ce23a87fa8463154c3a9421d8a72154c3b9401b82aa006a0f7c0110acd07b629c85530e4906fe12986e68193074c1f2407b80f20b74184402384ba0894064807d02f2080c03d8022827701e4029813a803b06fc00e41c7839a0f420dec34d047900262dc8008803f0d3c00f4117822e0cc20d6c1c71059065e19f83028263086410d870a8037154c00d40f581ea07b421c83ee81bf086410e821b0e2502ce10c821b0e1d006e00d81e2816308a4059402b84260eb405881ef046e00aa011c3c30359006e1ef819705ba067c00d81bd079216a423d8213075a03d4252807b097e037c1f7802305e1006e00d84f2816709741e185f50b02032403e80f506fe126c098833480d7080c131401b87be065c16e819f005e033c0de83c50166097410180f506fe0e3c23484a5035614e40eb87990dce1f0c1a88773038201e42bc806b00360d5c44e41ab841e02dc126406b80d61b9a0cbc5530462154c0f181ab0a721f841c88225076a06f41a8806d079601f42f9857b06e600e411983ad0426013c2d484cf08de11ec13187d5032e1fac04d84a50055098e1e1825d01ea0dfc03d833484671b9c119825380f21dca0d5c1ab0a721c9211ec241003d08de25280de80570eb428c802b061908d626d84d701b7023c06d41ab8792024c2a981ab046314e43cc41ab8466033c01783df0722088411a817d0356075c11888990af214e400dc0ad0f861dcc3d7821f025a081400d423587be08841a8853907221dcc3f5807900a601942bf857d047a0b0420085d906de0db40cf80890586080c131423382b206f2118c079010e1d82110c5390dcd03c603287a6805303c4014830c8013284400441ef8a3607ba0f6c25d0a4609741e180f504060dfc0f6420384ba11820fdc953120a02544b141ed88d212b2035c7eb0f5e01ac3e141e38792024a0e5c291050a23da0e3c1c70aaa15042a68832838f071c299853d0ff5071e3fe85490ffd070e2a981bd8a72153c3fe41b985a20c820d6c37f066906ae0e881c1039a1e7a010c2c900420b320d4c5c702960f5c4d1412f825e050a0bbc53b0de905ae29d882a82931fbc29b87f2824f14e43f940e7869e039a008c01105d103ce10d82190e1903ae23b80ea81cf019c17c40b5875212240b584d7011e02d422884c6802300442a980110a721a32038c1490afd0046008867f0a761ada035c15f0372080a01ec10702b200b2015c0b105ca0994156806a80470c34015801304a6104c169401d81e6007200fc06703510046011801f024e19ec0088673067208c411b803d0c6202b41cc806505ee17543468237046a145c1db8306807b008c00f81270cf6034432180e70d19008e093868d007a007c0938011046e08cc339867b0c620edc06886430452020c1a18177004500f6056812700e206ac33c803d0cee0e7434481ad01a6190a0d6c3b7046e08cc2728127002219cc1a083190bbe18642af8627073e08a42158537093605f4342866901ee121c0f681f9098e0aa426784450136144c22981cb0c9906ae00f81270cf501c6056839b007b007c09380110ce619ec1a08517046e08cc11a83b709ca0ffa00fc127003e1a24297868c803f00f4038812706aa19e40088673066e08c411b80d50c620e6403282f70bba10941ec86590666007c34282df0ced00f6093807106aa19e419b803d0d1206ac09380110ce608c411b82330732019417b85db0bba0f84212829307b2111c32c83330d0900f60938231046e0e5c26882f50bba109401e81ab81aa18c2038c1270d1a049c03886770356049c00883530ce506ae28b8127002219cc11b8235035a0b7c34280d501a618c40d5864307360eec183857900f21964199852f0d1106b60938517002219cc1188237046608d406a80d30c6206ac321839b07760c1418385cb0af20a4c03c84470cb2056434241ab815a18c20d4c4d3021d05de4f5831a824f049c22c853b0d4e06a431f817700220d3434a41a9874a0c54093c1a90a761ab419b812701a619120d4c3550a761a9c0d480d50c7d06a619b8176834f0684086841703f104ae29382f6824f0ee409589eb05b500de0ff81c5006e021a008c01101a6049c322419987460f3a0bbc231046e0e6403283610319049e29d81268293100416241278d1a066434480110c86069c33d83b7024e05dc0568397067605220d3c0110c860d6412e83c108c2)))) (q (q (ReplayFast.packedGroup 6 0x1b42046c5e910c9010e14d8a1c803b010c3d6401b80360072044c01b0f9d017600d8806808714ec3dd4019814e0292005c0a50016056c3a8400b80361fdc00580190fe20d543f481070fa60404372804b03a602840ac820c8033006c3fb80f70ffe010c00583370031010e1a4825704520ee42c5862909ca10ac24d8178804307340474019834603f2005c021003202bc3f881070fd2030c0054021803611643fb4019803602bc3f887f701a6020c391400b80360bac08086e50fee0efc05787f101a61c8c03280f90032002c0218869054e02243ef4019803602bc3fb80d3020e0bac08086e500ca03e439183bf0fe200644398875128221dc04487df07420a9c01040198036019439187f7077e1fc4509808d10d6219c434805d011200643ef40438016250402182d481f3258c0918952815f006c3fb81070fa6035437280af01f21fa41a681270fbe090449780530ee2041c3e987e90fbe09041a688f90096055c3a8412780361fdc05789da81f3006c07c40af803602bc3f480f986d21fda057c01b0fee0ef408387d3069a03e41e7408980ca0e6419e82e3077202bc04441238016284a083c7ff020e14dc3fd410780361fdc1df810706f2129c3cb839f0fd2040437280d30e460894032812304061fc2091c01b0fee0e7c3f4838d02430ee4041833d029a0ff427d819c820f006c3fb80d30e460c5420683590fd21fc404087fe8203006c06a87f681fb020c17940f980361fdc1d0839f0ae20e9437287df04d60684127825507ba001407c877100a624dc463828f126503e60a7815701fe0aac3a840f781a61c8a037c01b00dd01ae10d872c809f013c03580f7024e0a0c4d540f7851e0b1a073c01b0a76201a066c44713f9030e3e983390fd102d605a852f0a761d4205ac75f0a8e1d4a053c5470a8614bc3fe40a5814a14dc29d87fa814b1ffc2a8883280f711cc238876680db086c066401b8aa60f2406b809304ce01ec00d806d0fb101ee1e480d7014e154c0f180a507620cfc11080b50242121c03d80c3033d02d605a80a50442078c073833f0876133c14a812081e3036c078407b874e0e3c10e807b04ce0f7a03dc39300f5039e29c87ea81b7018c03386dc814b070c05281e2807300e41a5406b866e01aa06bc1c301f1031e10d80c680db0abc036403d820a00f2067c4770465033610c8710818f08a41128798818b06040ba40c1837e1f8205fc301059502e613b89b6816b14e43d740b1816a062a053c1e30386083c07b8120814b0ecc090409f84020e6c09b81e50491021622e810680fb086c04f404f80d6013a037c01d0125015e0f5805680d701ac0e5812680d709fc145828d11f5017e09481dc80b7241c089827911f9013e1778904808b05640d6402f80b62812015c10d0255007607c815901f2007410780f703260074015804f0fb605f43f2834f005e1efc0fb805f019e1b841028065062601f406786e1040a03042be85d90ac602b43fc82230a2e05ec1168793025a079c0ca817b045a00740be87e5041e01ac3e7836304820d2c07e84cf008a093412382591315017e3fc87bf09ce1f941a783950a2e13bc3f6835f076e021417188b3090a17842af83050c4e0a940ec849b078e0b62017c01d02fa1f941a787f9019e08ac370820500ca03042bc85df00be00bc3f6405f876e139417180a70639013e29d802b01f2033c37b881700f207442bd85b5017e017a015c02b0e3e035c07c801d0ff201bc3f280810fda08d40274081845213940a6402b805614ec07c805f82aa1e72015c02b01ad011e0e8803e8057007402784db09ae14ec07c873103a202fc2d985f505b6036c4144029825a008e102813a803b064c00e816f0f550076011801d005203e40aa86e10f7e057c0db80f90f2604b410f826101ca056c3a64023803a00a401181c5017209a2011c53b0f8d00760c980f9019e0554023802b00521eac3d087410f0a1c5c05281fd010200742738022808f00ac01180290a761efc080871e805303e40aa804700521eac015874d03921e4c06b87f9005e031a014c0470eda00ac3c980290ff21eac3a680e5039208040ee80cf0e3e013c1dd80c511b20c3426787ed0096017c0b987cf01621682023c53b0246039c01581dd030e08ac07c875d0f3a1e043dc86f701ca0864031803f102e011c24380ed0596250c18580cc8247035c073c02b019e14ec011c18701f21e743c087b900461cc2060c6e102ce0e6c06040c78f561b8403182270fda091438f822b0f561b843f683b709ca0d1404780a780fa13e2047c063014e048c04740c5844e084c1d6824500be0312015c15b01f1008e3fc80bf0b6a00e42d985f5018e0b6c06b8829042600ac410801f047e113c40b8395037a039c403836d004502f61e180bc8247048c2b9406989a601a412589d10b75011e02385b1059503760418345011d02e610b81fd045e02e42da40bd854e0b3c1c582e701b902e6056806302be168c2bd80bd017205b40b8836b026a04cc09c419783a20e1a014c213075a16b4014416f8a761ee20b3c76d00a61b820a9c3bb016104de029813700f1050e12689d70822124c2318238825715c40a14127935226f41438906803b06ec128801c811f023c043412386ce159205ac0b50af1048603683de817f07f410c822e80db154c036408981120fa415c82b30255) (q (ReplayFast.packedGroup 6 0x1de02580a880b301640a68076817f01bc26580bf01d905ce2a8817282cf059c03740ed80de0e8407683ce801b00340ba41938efe1bd401f8814832300ac0c94187902600fc3be41758816115209cc13d025e26b2006c3e707ba0d7400640d381a601ba067c1cf02b10226478813d132500ee09c8089007501ee015800b00f61dbc23980cf020d0026004806e82d307fc0fe808e821f26fc4da81b112cd033649b89c3057626f2065c175122502764828237121d024e066806f0196002c04983a1073e0f340cc8043027e14bc3f0809d0fd61b9c0b480370afa26442ec8507021d032e2a3813f0086066403783cd07420e7c066853b104e206c01b89a71322032c0e7883302b61d7a021c0cd00de0f340cc81d50086062a071c0e3030d010e1cf83a1009e10d4021845b081202d4025813f11f20c3c05581910a7600dc413419980de0f341d0839f019a0dd41bb82550342106c0c4804d03aa02d40cb83d50349065e09f82aa832b00ac00c815b02aa14a405581b3035e00dc10a81b50322151c0c9c6f1007e1dea0c8c037032102ae07180aa8323002c29787ea83170dd41bb818a81270e940668092831728341974167877e059a0c3c7d70e8e1f7c36d820902b10606086803882f703540374175920e0aec46441678b7e130402c415d86b209741c241598176012c0c841578e3a14ec395414f8412081c047414d8982184a00fc44b003d052e144801e827f0d4c00f413d8506007a09dc281003d0126024801e825f0a3400f412b84fa007a091c277003d048613a801e822b09c400f411384da007a081c28f003d03f6226801e81df111c00f40a5819a06aa00dc0a50035039e066810281c714ec2a3881a81b700ac0ae40bb869a007a006c9d7001a07e2051c3db08a9027605d86e6813307ec04e80990146235204ec953127e0274466404f809e0a8c00f40d18aa214dc09d872481970b7c00f40bb80ca1faa058c1d303a21d3a044c2bb01dd01c61cd8071017501fe1a281c680b71c143b980810ed1015629785470dce06443f5404b8096007a026c2a100b6007a01dc139124a0adc4934039853e04bc00f40378482007a01ac4290a0202c200fc0350faa00e401a80e70e320eec06880e3003e1f3404184e501020d1401087cb02fa1e8a00fc035003e099c06d401f806a02240738719077a03f41aa87cb066e0e8c33880d101c61f2401b838f0eca08141ec85790afa17d42ec820b019600ec03f81550f16015408487a3039a01a400f819104860132084c235014900de01a803681fb00d40cc808881cf00d406980888143018c09140378a6e1f4201ac0a10a76039c01a879b1006086407e4035806e039c1d1853b085a00d207ec0d502e2038a050c53b02aa028440440f1807e078401140d18072017606a801a806b201401a80e30faa017406880d30e4d03462a3819701fa202c031880302fa1ec201ac7d5006a151c4054035900a017406887270436074416d85f50b6600d43ba83330aa22022071c6eb0a761b6206ec32305d9036e05087d08173039404f405b80b6052c05c814d11fd03361d1801a815f146400c40ab8fbe026e29787e0810b03c406d86d2808b007403180ae807300dc3e9852f0fa900de2a3853b101500ae01c8167008a00e40558037027e044c06980d502b2055c0a7802b0a6e1e62015c0850056026c04282110746093426785370e4a1fac3f9822500ca0ff41ca87e0813708441d1824d077a0f3c1ac845d01361f5c3e4844903a6019402580cd11e205fc468409b88ba112404d80a0819b01d40ee894c8137012c16f8906805708441d187490e8e1c041ca8065022a04841df874b063e0f3c09e835900561d1422e82df019a101a042c0850e721d1c380839b010f0da40be874b07a61cf2042c173010a1e341cd81d306d205f43c880dd0f0502160b9822503a614dc0be81dd02ea021c1cd849b044a1ebc17f81790fe614a412e8084810f074c2248225025608440ee8175010e11bc071816d09b2026c276810882eb1e94031824506d21f62043c2250f5e0e6c17f80870afe158425e82df06d210343e641738a6e1c92099c2190265059e01b8543001502ae022803701aa00e429b86e68073154401bc04501aa056407b81670422044c0ac8107008a034c0ab814f006e1d3c3908795044a0e6c1d1824d099e00e43f384dd06d2007417f87ee807308941cd806507fa1fbc1de83cf06b202ac01c87d0806f044c0ac81070736059c02280d3029e02cc01b801d02fa04040b8c1d101c105be0e780e0815715d42c382990fde0da41ac87e703a61f4403280aa82db26844cd82bb1251050641380e10df904fe02280d3027e050418f816782b200620afc9130972241a0a6c14b04ea24320a5c05b01720a2c139890081730a3c14680b8822701140ac814f001311b403b800900b1011600d804480b7016c089829104f626ca097c12f0352052c11d413b81061fca085c8e511f6042c46d4139932a267415c892a826f267c49682b9132d04ce10d86fe825f06a4097828304da2402097c8fb04ee2692095c211090204ba093c53b0e5103de07b86e28247073412241078fba14ec40c41018a76209207ec065032d03e60e8807c81af035c069853b0e6503de06b80d5018714ec37d40af803a019c37740a58746100a050c5510a6e1f52047c6cf0a76) (ReplayFast.packedGroup 6 0xac006809d057a09540c4824f04b603340ea800702060262006c10d0bce013a002c0d3000600ac22e8041005e012c09f80fd121900060018005001a01bc1aa835901a600ac06a8001008200bc0b4800f019e030a007c06f001a0d54080400182a200140048000800b059c000c0010007074c009400180de00ac0018011092a0e8c1ae83590bce02bc000800506aa00e41928327001e07740eb83ed023a015c2cd400f80720c9c237801b014a05fc2328321001e023408180308023000c000800500de0d541ac815b02aa13140ed81dd0086058406a80390bf20c941938529036607d41908465021205840ad8155098a00e4294802b092e105405a81950096042a001c06f01aa0004002800300de00440948039064e0c9408e801513b2075a00ac3a300ae275a008c06f13b20772001c06f06aa0d6419b802b00060044005814f001602d402580548023034c03b815501be151c29d81408007000c000811100de0f34002800d06aa0d64069802b02b6054409480af00720c84152801101660054377807301e21de200ac54701c21be2008c02b0ede1f9c371807b006e014c0328070800701bc0068107000a056c1ac81dd06aa276406a80e280030014006806f06aa0d640d0810d082e035400f80e70002041c0ad80e2800301bc1ac83550342105c0868005003e039c191840502c603541ee83f7049e005412a800d005600ec00180010032012c024809501d2163c2c88601007a045c49a8011138100f619b810f0022246c19389308023036409a808f00a201840084019864600040d08417021a2314484890b026a023c032851d0ef5000e0378359007a040c090806300ce0aec00188510031019e41a883700330f340dc84c70031018e46182bb120500f603783590196048c04a803d06520c9c4dd84f5137100f648e82bb12d100ee0378359007600f408189190576256a01ec8bf0576234a01dc9550a0a255a00fc06f03ba056c1ac8355079a069c00c4005801a01bc1aa8359007609540c48405049e0684086800507ba105c01e816d00c623bc04b812b003d018e08188c1057623ca01ec10702b6055407f803d0eaa1cfc03384d3129d00ee006803b020e05540ad806f06aa0d6406980d5079a018c03e807911dd01f6006810702aa056c037835506b2034c03e813d022623b421a80a3081602aa03ec8eb00f3012c36487470eaa037c070406380fa018c09e813b11e100ee0378359005600ec03c84c50bcd01e6037835900720c9409b807900fb263c477814b133501e627e808880c723ac0818992803f0c9c4cc400d895e007c06d8105001900c601c8327006202544a8813d12a900c64b2813d12c1007e257806f06b2054422e801f001b154403780d50019007e0378359095e02bc1e683550096007c031884d02be12d448a80310372060203bc02b00de03540b480d30aa202c401780c302b20402017c7570d9600bc38140638096007c48340418ede1d3c3f386e3016208140ac4031806202f200ec15d00dd003603783bd095e00ac020854306d2002c1d1801d079e021403a835901de069c006895511a204f44a84041895e14dc00481510ea500be10d80e0803b01bc1df802b0746083c0a1401380b600ac03781d1039a018c0a88013003a1d843c180090f4a010406a86d28027018c0a881d100b6004c00480210fde1e44015876b00de1f6402080d50dbd004e031815100b6004c0e081d10f0e00ac3b187c100de035436a804100121ef2009c05b00c600bc0378359002607a40b081b506aa037404981f503e6054403b8a11037200e421880a280ef01bc1ac801303d2024c0fa81f300de0ef40e8802b02f20c8415380a70286002a017c05b00c601bc0a880f5077a024c1e7401382c206d40378013028e278406a8019041e0cb4194804d024a0afc0c2818308be1374017829c802705840e881b500de03ec08d811f014e002c1078185030602dc28c85010a1a276423f8467002603141c188a5116e21341ac8115064a22a2031c05b03a202c429b875280b7056c06481d10ea6056c037802b0e6a055439c812d02ce03543a386c7004614bc237804793b2002a01ac487017d009e0c6873b0eaa1d640758736804300ac013817b02d203e40bd802102ce009c0aa80d30056037c0938035008e14ec38340358a761b12013c02102ce009c01a802102aa00ac03780d50f320a642c3857b0181009e0bd80350106082c2c3857b004e0084069802b0102016c36e807902ce1f5a013c035010600840aa815b00de0d1403e8229041613942c480270a5e15dc1b3800b00ba018c1ad80770d8e021c39c407d80de00d4010815502b6018c1ad807c80ef074c03b407d868a020c06387530122074c025814480c7116403740358042059c01580d30e0a00840aa8709025a1c9428b83b7006a055c19e82e30e3605ec1ca87050d8204640568065004615e42be83070bb20ad417b403581a6008401a81670e3500d6010815b01a61c040e9872500561c14297800b02fa017438a80b90d81008601a80d3004205cc39040358042154406b402182f600ac03e8083077205ec01580a901da150c00587730dce081401087af02fa00d43f5402181060ee41a280a100c6073403f802103be15d427a816481db1ff4054c17b0a6e08a400c80f70142020400e817d0fcd01f60e8816900f9))) (q (q (ReplayFast.packedGroup 4 0x1fbc001800c8027059c04587d880231544379400f82e21544035400d81a210a2002c551000900263bb80e1011d00160008021103a038407b400180de00041c0800900de0ef400781f1001a0004037800501aa0e040aa815b01a600ac009805b002205a4099822f0b6a15ec013808f0d9a11dc3644013801e0034000806f000a03541c0815501a600ac0e9801102d2004c2a3806d032208bc07085b30d86054c0a04013800a0554000806f01aa0e0401580d3001a074c00881310a8e1bb407088108023002c0088477013500462978772801f00040378005001e130c012400f800a01bc000804f009a056c0aa8529005600b41c0819701690036000806f077a0f3c000806f000a00342608024801b01bc1cf8001001a26fc4878203020604e412a89c2801b01bc1cf800501aa0554015800d001e080c05d400f8dba1f5c3b480290f1d0036003800d133a23cc101812e801b0014000815b03b607740c5825d00850026037802b07420a9c02c82c8800f073c009400580de0ef400083cf074600142a1855100150016003817b000a011403a80030002002448b88cf1276254c4a58017006607740eb805f023a04140c78959128e0d1c21185c28013007409f400580de0354002800786d201ba002c01d000200140a88009020e0004002813f01a6) (ReplayFast.packedGroup 3 0x1600080210292008401580010ed600140ad874b000e002c0be805d0f52032436f80e5013e00d43ec400780de0354010802b00021dac0aa8791025a004c36f400580de03540088009001a000401080d3000a003c0ab4005800a05440088009001a0004010821b000e1d6c0b7881c800f15440064005801200340698001004203cc00380048023003401080010022002600680010042001c0bb800d01a60004010815501e600ac0b4822f0b6a15ec004818d007e059c406400d80420004015806f0ed61f8c36f800d02b605543a5879100d204b40b387a90fb2008c2378477008d0036010802b00021dac3f1820501a6)) (q (ReplayFast.packedGroup 1 0x1c0aa80f3000600242a38167030d002600180d3004200040bd8005000e0554079802b001214ec0c9400984ce001e0038021000205ac00240078aa2) (ReplayFast.packedGroup 0 0x5004200040bd817701a6008400080050056)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15130 : (runProg 6 (evenMask 217) (s15130,get4 s15130 0) p15130).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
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
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6507 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h12 h60 h64 h72 h76 h80 h88 h96 h103 h104 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s15130 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z5770,(R u1 Z13 1),(R u1 Z13 1)⟩,(R u29 Z1505 29),(R u49 Z2528 49),Z3794⟩,⟨⟨(R u12 Z518 12),Z6358,(R u12 Z518 12),(R u12 Z518 12)⟩,Z1830,Z2769,(R Z4536 u96 96)⟩,⟨⟨Z986,(R Z6850 u68 68),Z986,Z986⟩,Z2176,(R u64 (R u60 Z3059 60) 64),(R Z5197 u96 96)⟩,⟨⟨Z1352,(R Z7542 u104 104),Z1352,Z1352⟩,(R u109 Z2319 109),Z3456,(R Z5502 u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5846 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u29 Z1565 29),(R u49 Z2578 49),Z3875⟩,⟨⟨(R u12 Z579 12),Z6514,(R u12 Z579 12),(R u12 Z579 12)⟩,(R (R Z1869 u68 68) u104 104),(R Z2810 u39 39),Z4651⟩,⟨⟨Z1024,(R Z6954 u70 70),Z1024,Z1024⟩,Z2217,(R Z3205 u128 128),(R Z5264 u96 96)⟩,⟨⟨Z1392,Z7718,Z1392,Z1392⟩,(R u109 Z2357 109),Z3563,Z5593⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5978 u68 68),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1723,(R u113 Z2616 113),Z4198⟩,⟨⟨Z696,(R (R Z6720 u68 68) u70 70),Z696,Z696⟩,Z1946,(R u88 Z2870 88),(R Z5062 u96 96)⟩,⟨⟨(R u88 Z1134 88),Z7181,(R u88 Z1134 88),(R u88 Z1134 88)⟩,(R u60 Z2250 60),(R u64 Z3274 64),Z5347⟩,⟨⟨(R u60 (R u12 Z1423 12) 60),(R Z7803 u104 104),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,(R u109 Z2412 109),Z3639,(R Z5659 u96 96)⟩⟩,⟨⟨⟨(R u12 Z460 12),Z6182,(R u12 Z460 12),(R u12 Z460 12)⟩,(R u103 Z1798 103),(R u49 Z2682 49),(R Z4378 u96 96)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6800 u68 68),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R (R Z2053 u8 8) u39 39),(R Z2996 u124 124),(R Z5143 u96 96)⟩,⟨⟨(R u93 Z1281 93),Z7356,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R (R Z2292 u76 76) u124 124),Z3335,(R Z5432 u96 96)⟩,⟨(R u29 Z1474 29),(R u113 Z2508 113),Z3718,(R (R Z5724 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5785 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u29 Z1510 29),(R u113 Z2549 113),Z3813⟩,⟨⟨Z558,Z6378,Z558,Z558⟩,Z1834,Z2775,(R Z4547 u96 96)⟩,⟨⟨Z992,(R (R Z6858 u68 68) u104 104),Z992,Z992⟩,Z2182,(R u60 Z3066 60),(R Z5224 u96 96)⟩,⟨⟨Z1357,Z7582,Z1357,Z1357⟩,(R u109 Z2326 109),Z3463,Z5527⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5856 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u29 Z1569 29),(R u49 Z2588 49),Z3885⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z6578,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,(R u109 Z1905 109),(R u103 Z2829 103),Z4679⟩,⟨⟨(R u88 Z1033 88),(R Z6986 u70 70),(R u88 Z1033 88),(R u88 Z1033 88)⟩,Z2225,Z3209,(R Z5284 u127 127)⟩,⟨⟨Z1406,(R Z7742 u104 104),Z1406,Z1406⟩,(R u109 Z2362 109),Z3589,(R Z5602 u96 96)⟩⟩,⟨⟨⟨(R u12 Z150 12),(R (R Z5998 u68 68) u104 104),(R u12 Z150 12),(R u12 Z150 12)⟩,Z1749,(R u60 Z2646 60),Z4258⟩,⟨⟨(R Z747 u16 16),(R (R Z6725 u68 68) u70 70),(R Z747 u16 16),(R Z747 u16 16)⟩,(R (R Z1972 u70 70) u104 104),Z2893,Z5079⟩,⟨⟨(R u88 Z1175 88),(R Z7240 u104 104),(R u88 Z1175 88),(R u88 Z1175 88)⟩,(R u12 Z2255 12),(R u64 Z3278 64),(R Z5366 u96 96)⟩,⟨(R u12 Z1427 12),Z2435,Z3651,(R Z5708 u96 96)⟩⟩,⟨⟨⟨Z478,Z6207,Z478,Z478⟩,Z1815,(R u113 Z2719 113),(R Z4427 u96 96)⟩,⟨⟨Z907,(R Z6812 u68 68),Z907,Z907⟩,Z2133,(R u60 Z3009 60),Z5153⟩,⟨⟨Z1322,Z7383,Z1322,Z1322⟩,(R u45 Z2299 45),Z3352,(R Z5457 u96 96)⟩,⟨(R u93 Z1484 93),(R u113 Z2513 113),Z3735,(R Z5736 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5800,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u93 Z1535 93),(R u113 Z2553 113),Z3825⟩,⟨⟨(R Z563 u76 76),Z6422,(R Z563 u76 76),(R Z563 u76 76)⟩,Z1838,Z2782,Z4574⟩,⟨⟨Z999,(R Z6866 u68 68),Z999,Z999⟩,Z2189,(R u60 Z3072 60),Z5233⟩,⟨⟨Z1368,Z7690,Z1368,Z1368⟩,(R u45 Z2331 45),Z3489,(R Z5536 u96 96)⟩⟩,⟨⟨⟨Z88,(R Z5868 u127 127),Z88,Z88⟩,(R u49 (R u1 Z1669 1) 49),(R u113 Z2602 113),(R Z4147 u96 96)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6634,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,Z1925,(R u64 Z2842 64),Z4696⟩,⟨⟨Z1095,(R (R Z7001 u70 70) u104 104),Z1095,Z1095⟩,Z2237,(R u64 Z3266 64),(R Z5306 u127 127)⟩,⟨⟨Z1411,(R Z7769 u104 104),Z1411,Z1411⟩,(R u45 Z2383 45),Z3613,(R Z5616 u127 127)⟩⟩,⟨⟨⟨Z256,(R Z6012 u68 68),Z256,Z256⟩,Z1761,Z2660,Z4294⟩,⟨⟨(R u80 Z807 80),(R Z6758 u68 68),(R u80 Z807 80),(R u80 Z807 80)⟩,(R u103 Z2015 103),(R u60 Z2958 60),(R Z5101 u127 127)⟩,⟨⟨(R u88 (R u72 Z1233 72) 88),Z7251,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,(R u60 (R u12 Z2261 12) 60),(R u64 (R u60 Z3282 60) 64),(R Z5371 u96 96)⟩,⟨(R u60 (R u12 Z1432 12) 60),(R u49 Z2490 49),Z3675,(R Z5713 u96 96)⟩⟩,⟨⟨⟨(R Z506 u76 76),(R Z6262 u104 104),(R Z506 u76 76),(R Z506 u76 76)⟩,Z1822,Z2748,(R Z4513 u96 96)⟩,⟨⟨Z934,(R Z6833 u68 68),Z934,Z934⟩,Z2152,(R Z3049 u124 124),Z5176⟩,⟨⟨Z1330,Z7495,Z1330,Z1330⟩,(R u45 Z2306 45),Z3390,(R Z5462 u96 96)⟩,⟨(R u93 Z1489 93),(R u113 Z2517 113),Z3758,(R Z5741 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5813 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u29 Z1555 29),(R u113 Z2557 113),Z3858⟩,⟨⟨(R u12 Z569 12),(R Z6503 u104 104),(R u12 Z569 12),(R u12 Z569 12)⟩,Z1852,Z2786,Z4602⟩,⟨⟨Z1009,(R Z6911 u70 70),Z1009,Z1009⟩,Z2210,(R u109 (R u93 Z3141 93) 109),(R Z5258 u96 96)⟩,⟨⟨Z1383,(R Z7697 u104 104),Z1383,Z1383⟩,(R u45 Z2336 45),Z3505,(R (R Z5541 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5958 u68 68) u71 71),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u113 (R u65 Z1695 65) 113),(R u113 Z2612 113),Z4174⟩,⟨⟨(R Z692 u16 16),Z6674,(R Z692 u16 16),(R Z692 u16 16)⟩,Z1937,(R u64 Z2854 64),(R Z4708 u127 127)⟩,⟨⟨(R Z1117 u24 24),(R Z7017 u70 70),(R Z1117 u24 24),(R Z1117 u24 24)⟩,Z2244,(R u64 (R u60 Z3270 60) 64),(R Z5329 u96 96)⟩,⟨⟨(R u60 Z1417 60),Z7784,(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u45 Z2395 45),Z3620,(R Z5646 u127 127)⟩⟩,⟨⟨⟨(R u1 Z408 1),(R Z6062 u70 70),(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1788 u39 39),Z2677,(R Z4327 u96 96)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6795 u68 68),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R (R u103 (R Z2027 u71 71) 103) u104 104),Z2989,(R Z5138 u96 96)⟩,⟨⟨(R u88 (R u72 Z1243 72) 88),Z7272,(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,Z2273,Z3319,Z5401⟩,⟨(R (R Z1463 u76 76) u124 124),(R u49 Z2497 49),Z3710,(R Z5719 u96 96)⟩⟩,⟨⟨⟨Z510,Z6270,Z510,Z510⟩,Z1826,Z2755,(R Z4527 u96 96)⟩,⟨⟨Z962,(R Z6841 u68 68),Z962,Z962⟩,Z2159,(R u60 Z3055 60),Z5188⟩,⟨⟨Z1346,(R Z7531 u104 104),Z1346,Z1346⟩,(R u109 Z2315 109),Z3451,Z5490⟩,⟨(R u93 Z1499 93),(R u49 Z2524 49),Z3769,(R (R Z5746 u96 96) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5773 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u29 Z1506 29),(R u49 Z2530 49),Z3795⟩,⟨⟨(R u12 Z519 12),(R Z6370 u104 104),(R u12 Z519 12),(R u12 Z519 12)⟩,Z1831,Z2771,(R Z4538 u96 96)⟩,⟨⟨Z988,(R Z6851 u68 68),Z988,Z988⟩,Z2177,(R u60 Z3060 60),Z5204⟩,⟨⟨Z1354,(R Z7543 u104 104),Z1354,Z1354⟩,(R u109 Z2321 109),Z3458,(R Z5510 u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5848,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u29 Z1566 29),(R u49 Z2579 49),Z3880⟩,⟨⟨(R u12 Z580 12),(R Z6538 u104 104),(R u12 Z580 12),(R u12 Z580 12)⟩,(R (R Z1870 u68 68) u104 104),(R u103 Z2816 103),Z4667⟩,⟨⟨(R u88 Z1026 88),(R Z6966 u70 70),(R u88 Z1026 88),(R u88 Z1026 88)⟩,Z2220,(R Z3206 u128 128),(R Z5266 u96 96)⟩,⟨⟨Z1394,(R Z7733 u104 104),Z1394,Z1394⟩,(R u109 Z2358 109),Z3564,(R Z5598 u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5986 u68 68),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1730,(R u113 Z2617 113),(R Z4211 u96 96)⟩,⟨⟨(R u80 Z709 80),(R (R Z6722 u68 68) u70 70),(R u80 Z709 80),(R u80 Z709 80)⟩,Z1948,(R u88 Z2873 88),Z5071⟩,⟨⟨(R Z1146 u70 70),Z7204,(R Z1146 u70 70),(R Z1146 u70 70)⟩,(R u12 Z2251 12),(R u64 (R u60 Z3275 60) 64),Z5354⟩,⟨⟨Z1424,Z7818,Z1424,Z1424⟩,(R u109 (R u103 Z2419 103) 109),Z3642,(R (R Z5662 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u12 Z471 12),Z6190,(R u12 Z471 12),(R u12 Z471 12)⟩,(R u103 Z1808 103),(R u113 Z2708 113),(R Z4418 u127 127)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6807 u68 68),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u45 Z2084 45),Z2999,(R Z5144 u96 96)⟩,⟨⟨Z1307,(R Z7370 u104 104),Z1307,Z1307⟩,(R (R Z2294 u76 76) u124 124),Z3337,(R Z5443 u96 96)⟩,⟨(R u29 Z1476 29),(R u113 Z2510 113),Z3719,(R Z5732 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5788 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u93 Z1531 93),(R u113 Z2550 113),Z3820⟩,⟨⟨(R Z559 u76 76),Z6382,(R Z559 u76 76),(R Z559 u76 76)⟩,Z1835,Z2778,(R (R Z4550 u96 96) u127 127)⟩,⟨⟨Z993,(R (R Z6860 u68 68) u104 104),Z993,Z993⟩,Z2183,(R u64 (R u60 Z3069 60) 64),Z5226⟩,⟨⟨Z1358,Z7590,Z1358,Z1358⟩,(R u109 Z2328 109),Z3465,(R Z5532 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5859 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u93 Z1591 93),(R u49 Z2589 49),Z4126⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z6582,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,(R u109 (R u103 Z1911 103) 109),(R u103 Z2832 103),Z4687⟩,⟨⟨(R Z1039 u68 68),(R Z6987 u70 70),(R Z1039 u68 68),(R Z1039 u68 68)⟩,Z2230,(R u64 Z3216 64),(R Z5297 u127 127)⟩,⟨⟨Z1407,Z7748,Z1407,Z1407⟩,(R u109 Z2363 109),Z3591,(R Z5603 u96 96)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z6002 u68 68),(R u12 Z161 12),(R u12 Z161 12)⟩,Z1756,Z2647,(R Z4270 u96 96)⟩,⟨⟨(R Z748 u16 16),(R (R Z6726 u68 68) u70 70),(R Z748 u16 16),(R Z748 u16 16)⟩,(R (R Z1973 u70 70) u104 104),(R u49 Z2895 49),Z5084⟩,⟨⟨(R u88 Z1179 88),Z7241,(R u88 Z1179 88),(R u88 Z1179 88)⟩,(R u60 Z2256 60),(R u64 Z3279 64),(R Z5367 u96 96)⟩,⟨(R u60 Z1428 60),(R Z2457 u16 16),Z3653,(R Z5710 u96 96)⟩⟩,⟨⟨⟨Z492,Z6208,Z492,Z492⟩,Z1818,(R u113 Z2720 113),Z4450⟩,⟨⟨Z931,(R Z6829 u68 68),Z931,Z931⟩,Z2136,Z3018,(R Z5156 u127 127)⟩,⟨⟨Z1327,Z7490,Z1327,Z1327⟩,(R u45 Z2300 45),Z3357,(R Z5458 u96 96)⟩,⟨(R u93 Z1485 93),(R u113 Z2514 113),Z3737,(R (R Z5737 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5805,(R u65 Z34 65),(R u65 Z34 65)⟩,(R u93 Z1536 93),(R u113 Z2554 113),Z3829⟩,⟨⟨Z564,Z6426,Z564,Z564⟩,Z1839,Z2783,Z4576⟩,⟨⟨Z1003,(R Z6869 u68 68),Z1003,Z1003⟩,Z2197,(R u60 Z3076 60),(R Z5234 u127 127)⟩,⟨⟨Z1369,Z7691,Z1369,Z1369⟩,(R u45 Z2333 45),Z3498,(R Z5537 u96 96)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5871 u127 127),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u49 (R u1 Z1675 1) 49),(R u113 Z2603 113),Z4163⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6645,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,Z1928,Z2846,Z4702⟩,⟨⟨Z1101,(R (R Z7009 u70 70) u104 104),Z1101,Z1101⟩,Z2238,(R u64 Z3267 64),(R Z5309 u127 127)⟩,⟨⟨Z1412,(R Z7770 u104 104),Z1412,Z1412⟩,(R u45 Z2385 45),Z3614,Z5634⟩⟩,⟨⟨⟨Z267,(R Z6014 u68 68),Z267,Z267⟩,Z1762,Z2661,Z4298⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z6759 u68 68),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,(R (R u103 Z2024 103) u104 104),(R u60 Z2962 60),(R Z5116 u96 96)⟩,⟨⟨(R u88 Z1234 88),(R Z7265 u104 104),(R u88 Z1234 88),(R u88 Z1234 88)⟩,(R u60 (R u12 Z2262 12) 60),(R u64 (R u60 Z3283 60) 64),(R (R Z5372 u96 96) u127 127)⟩,⟨(R u60 (R u12 Z1433 12) 60),(R u49 Z2491 49),Z3691,(R Z5715 u96 96)⟩⟩,⟨⟨⟨(R Z507 u76 76),Z6266,(R Z507 u76 76),(R Z507 u76 76)⟩,Z1823,Z2749,(R Z4515 u96 96)⟩,⟨⟨Z941,(R Z6834 u68 68),Z941,Z941⟩,Z2156,(R (R Z3050 u124 124) u127 127),Z5179⟩,⟨⟨Z1333,(R Z7514 u104 104),Z1333,Z1333⟩,(R u45 Z2312 45),Z3432,(R (R Z5463 u96 96) u127 127)⟩,⟨(R u93 Z1491 93),(R u113 Z2519 113),Z3759,(R (R Z5742 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5816 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u29 Z1556 29),(R u113 Z2558 113),Z3861⟩,⟨⟨(R u12 Z573 12),Z6506,(R u12 Z573 12),(R u12 Z573 12)⟩,Z1858,Z2787,Z4606⟩,⟨⟨(R u88 Z1016 88),(R (R Z6924 u70 70) u104 104),(R u88 Z1016 88),(R u88 Z1016 88)⟩,Z2211,(R u109 (R u93 Z3151 93) 109),(R Z5259 u96 96)⟩,⟨⟨Z1384,(R Z7706 u104 104),Z1384,Z1384⟩,(R u45 Z2338 45),Z3506,(R Z5550 u127 127)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5962 u68 68),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u113 (R u65 Z1701 65) 113),(R u113 Z2613 113),Z4183⟩,⟨⟨(R Z693 u16 16),Z6678,(R Z693 u16 16),(R Z693 u16 16)⟩,Z1940,(R u64 Z2857 64),Z4714⟩,⟨⟨(R Z1119 u24 24),(R Z7046 u71 71),(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R u60 Z2245 60),(R u64 (R u60 Z3271 60) 64),Z5333⟩,⟨⟨(R u12 Z1419 12),Z7785,(R u12 Z1419 12),(R u12 Z1419 12)⟩,(R u45 Z2398 45),Z3632,(R Z5649 u127 127)⟩⟩,⟨⟨⟨(R u65 Z434 65),(R (R Z6070 u70 70) u104 104),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1789,(R Z2678 u124 124),Z4350⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6796 u68 68),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R (R u103 (R Z2028 u71 71) 103) u104 104),Z2990,(R Z5139 u96 96)⟩,⟨⟨(R u88 (R u72 Z1246 72) 88),Z7278,(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,Z2279,Z3320,Z5404⟩,⟨(R (R (R Z1464 u76 76) u96 96) u124 124),(R u49 Z2505 49),Z3712,(R Z5720 u96 96)⟩⟩,⟨⟨⟨(R Z511 u76 76),Z6274,(R Z511 u76 76),(R Z511 u76 76)⟩,Z1827,Z2762,(R Z4531 u96 96)⟩,⟨⟨Z971,(R Z6842 u68 68),Z971,Z971⟩,Z2160,(R u60 Z3056 60),(R Z5189 u127 127)⟩,⟨⟨Z1347,(R Z7539 u104 104),Z1347,Z1347⟩,(R u109 Z2316 109),Z3452,Z5492⟩,⟨Z1500,(R u49 Z2525 49),Z3773,(R Z5748 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5778 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u29 Z1508 29),(R u49 Z2531 49),Z3799⟩,⟨⟨(R u12 Z522 12),(R Z6372 u104 104),(R u12 Z522 12),(R u12 Z522 12)⟩,Z1832,Z2773,(R Z4539 u96 96)⟩,⟨⟨Z989,(R (R Z6856 u68 68) u104 104),Z989,Z989⟩,Z2178,(R u64 (R u60 Z3063 60) 64),(R Z5211 u96 96)⟩,⟨⟨Z1355,(R Z7544 u104 104),Z1355,Z1355⟩,(R u109 Z2322 109),Z3460,Z5516⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5849 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u29 Z1567 29),(R u49 Z2586 49),Z3881⟩,⟨⟨(R u12 Z585 12),Z6546,(R u12 Z585 12),(R u12 Z585 12)⟩,Z1871,(R u103 Z2819 103),(R Z4670 u127 127)⟩,⟨⟨(R u88 Z1028 88),(R Z6982 u70 70),(R u88 Z1028 88),(R u88 Z1028 88)⟩,Z2223,(R Z3207 u128 128),(R (R Z5267 u96 96) u127 127)⟩,⟨⟨Z1395,Z7735,Z1395,Z1395⟩,(R u109 Z2359 109),Z3566,(R Z5599 u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5990 u68 68),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1735,Z2628,(R Z4251 u127 127)⟩,⟨⟨(R Z722 u70 70),(R (R (R Z6723 u68 68) u70 70) u104 104),(R Z722 u70 70),(R Z722 u70 70)⟩,Z1949,(R u88 Z2879 88),(R Z5072 u127 127)⟩,⟨⟨Z1148,(R Z7207 u104 104),Z1148,Z1148⟩,(R u60 (R u12 Z2252 12) 60),(R u64 (R u60 Z3276 60) 64),(R Z5363 u96 96)⟩,⟨(R u12 Z1425 12),(R u109 Z2421 109),Z3644,Z5689⟩⟩,⟨⟨⟨(R u12 Z472 12),(R Z6202 u104 104),(R u12 Z472 12),(R u12 Z472 12)⟩,(R u103 Z1809 103),(R u113 Z2713 113),Z4422⟩,⟨⟨Z894,(R Z6808 u68 68),Z894,Z894⟩,(R u109 Z2110 109),(R u60 Z3005 60),(R Z5146 u96 96)⟩,⟨⟨Z1316,(R Z7371 u104 104),Z1316,Z1316⟩,(R u45 Z2297 45),Z3341,(R Z5454 u96 96)⟩,⟨(R u29 Z1477 29),(R u113 Z2511 113),Z3724,(R Z5733 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5796,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u93 Z1532 93),(R u113 Z2551 113),Z3821⟩,⟨⟨(R Z560 u76 76),Z6394,(R Z560 u76 76),(R Z560 u76 76)⟩,Z1836,Z2780,(R (R Z4551 u96 96) u127 127)⟩,⟨⟨Z997,(R Z6863 u68 68),Z997,Z997⟩,Z2184,(R u64 (R u60 Z3070 60) 64),Z5229⟩,⟨⟨Z1359,Z7612,Z1359,Z1359⟩,Z2329,Z3467,(R Z5533 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5864,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u93 Z1593 93),(R u49 Z2590 49),Z4130⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z6610 u104 104),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u109 (R u103 Z1912 103) 109),(R Z2835 u127 127),(R Z4691 u127 127)⟩,⟨⟨(R u29 Z1044 29),(R Z6990 u70 70),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2235,Z3237,Z5299⟩,⟨⟨Z1408,Z7749,Z1408,Z1408⟩,(R u109 Z2365 109),Z3593,(R Z5604 u96 96)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z6006 u68 68),(R Z164 u8 8),(R Z164 u8 8)⟩,Z1759,(R u60 Z2648 60),(R Z4271 u96 96)⟩,⟨⟨(R Z776 u71 71),(R (R Z6756 u68 68) u104 104),(R Z776 u71 71),(R Z776 u71 71)⟩,(R (R Z1974 u70 70) u104 104),(R u113 Z2921 113),Z5086⟩,⟨⟨(R u88 Z1181 88),Z7242,(R u88 Z1181 88),(R u88 Z1181 88)⟩,(R u12 Z2257 12),(R u64 Z3280 64),(R Z5368 u96 96)⟩,⟨(R u60 (R u12 Z1429 12) 60),(R u80 Z2474 80),Z3656,(R Z5711 u96 96)⟩⟩,⟨⟨⟨Z503,Z6210,Z503,Z503⟩,Z1819,Z2731,Z4454⟩,⟨⟨Z932,(R Z6830 u68 68),Z932,Z932⟩,Z2150,(R (R Z3046 u124 124) u127 127),Z5163⟩,⟨⟨Z1328,(R Z7493 u104 104),Z1328,Z1328⟩,(R u45 Z2302 45),Z3359,(R Z5459 u96 96)⟩,⟨(R u93 Z1486 93),(R u113 Z2515 113),Z3741,(R Z5738 u96 96)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5806 u127 127),Z35,Z35⟩,Z1553,(R u113 Z2555 113),Z3830⟩,⟨⟨(R u12 Z567 12),Z6430,(R u12 Z567 12),(R u12 Z567 12)⟩,Z1846,Z2784,(R Z4587 u127 127)⟩,⟨⟨Z1004,(R Z6870 u68 68),Z1004,Z1004⟩,Z2198,(R u45 (R u29 Z3115 29) 45),(R Z5236 u96 96)⟩,⟨⟨Z1374,Z7692,Z1374,Z1374⟩,(R u45 Z2334 45),Z3500,(R Z5538 u96 96)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5954 u68 68) u70 70),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u49 (R u1 Z1678 1) 49),(R u113 Z2604 113),Z4167⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6654,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z1930,(R u64 Z2848 64),(R Z4706 u127 127)⟩,⟨⟨Z1114,(R (R Z7010 u70 70) u104 104),Z1114,Z1114⟩,Z2241,(R u64 Z3268 64),(R Z5316 u96 96)⟩,⟨⟨Z1413,(R Z7771 u104 104),Z1413,Z1413⟩,(R u45 Z2386 45),Z3615,Z5636⟩⟩,⟨⟨⟨Z314,(R Z6018 u68 68),Z314,Z314⟩,Z1763,(R Z2675 u124 124),(R Z4310 u127 127)⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R (R Z6771 u68 68) u104 104),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,(R (R u103 (R Z2025 u71 71) 103) u104 104),Z2978,(R Z5127 u96 96)⟩,⟨⟨(R u88 (R u72 Z1237 72) 88),(R Z7266 u104 104),(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,Z2269,(R u64 Z3284 64),Z5383⟩,⟨Z1441,(R u49 Z2493 49),Z3707,(R (R Z5716 u96 96) u127 127)⟩⟩,⟨⟨⟨(R Z508 u76 76),Z6267,(R Z508 u76 76),(R Z508 u76 76)⟩,Z1824,Z2750,(R Z4518 u96 96)⟩,⟨⟨Z959,(R Z6839 u68 68),Z959,Z959⟩,Z2157,(R u64 (R u60 Z3053 60) 64),(R Z5182 u127 127)⟩,⟨⟨Z1343,Z7516,Z1343,Z1343⟩,(R u109 Z2313 109),Z3433,(R Z5472 u127 127)⟩,⟨(R u93 Z1492 93),(R u113 Z2521 113),Z3763,(R Z5743 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5839,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u29 Z1557 29),Z2575,Z3866⟩,⟨⟨(R u12 Z574 12),Z6507,(R u12 Z574 12),(R u12 Z574 12)⟩,(R (R Z1866 u68 68) u104 104),Z2791,Z4615⟩,⟨⟨(R u88 Z1020 88),(R Z6926 u70 70),(R u88 Z1020 88),(R u88 Z1020 88)⟩,Z2212,(R u64 Z3169 64),(R Z5261 u96 96)⟩,⟨⟨Z1385,(R Z7707 u104 104),Z1385,Z1385⟩,(R u45 Z2339 45),Z3528,(R Z5580 u127 127)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5966 u68 68),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u113 (R u65 Z1704 65) 113),(R u113 Z2614 113),(R Z4186 u127 127)⟩,⟨⟨(R Z694 u16 16),Z6682,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1943,(R Z2863 u24 24),(R Z4718 u127 127)⟩,⟨⟨(R u88 Z1125 88),(R (R Z7087 u71 71) u104 104),(R u88 Z1125 88),(R u88 Z1125 88)⟩,(R u12 Z2246 12),(R u64 Z3272 64),(R Z5341 u96 96)⟩,⟨⟨(R u60 Z1420 60),(R Z7797 u104 104),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u109 Z2409 109),Z3633,(R Z5654 u96 96)⟩⟩,⟨⟨⟨(R u65 Z447 65),(R Z6082 u70 70),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u103 Z1796 103),(R Z2679 u124 124),Z4354⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z6798 u68 68) u104 104),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2041,Z2991,(R Z5141 u96 96)⟩,⟨⟨(R (R u88 Z1249 88) u96 96),(R Z7312 u104 104),(R (R u88 Z1249 88) u96 96),(R (R u88 Z1249 88) u96 96)⟩,(R Z2290 u76 76),Z3321,(R Z5411 u127 127)⟩,⟨(R (R (R Z1465 u76 76) u96 96) u124 124),(R u113 Z2506 113),Z3715,(R Z5721 u96 96)⟩⟩,⟨⟨⟨Z512,Z6286,Z512,Z512⟩,Z1828,Z2764,(R Z4534 u96 96)⟩,⟨⟨Z984,(R (R Z6848 u68 68) u104 104),Z984,Z984⟩,Z2162,(R u64 (R u60 Z3057 60) 64),(R Z5192 u127 127)⟩,⟨⟨Z1348,(R Z7540 u104 104),Z1348,Z1348⟩,(R u109 Z2317 109),Z3454,Z5497⟩,⟨(R u29 Z1502 29),(R u49 Z2526 49),Z3774,(R (R Z5749 u96 96) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5782 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u29 Z1509 29),(R u49 Z2532 49),Z3800⟩,⟨⟨Z557,Z6374,Z557,Z557⟩,Z1833,Z2774,(R Z4546 u96 96)⟩,⟨⟨Z991,(R (R Z6857 u68 68) u104 104),Z991,Z991⟩,Z2180,(R u64 (R u60 Z3065 60) 64),(R Z5221 u127 127)⟩,⟨⟨Z1356,Z7546,Z1356,Z1356⟩,(R u109 Z2324 109),Z3462,(R Z5521 u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5852 u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u29 Z1568 29),(R u49 Z2587 49),Z3883⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z6550,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,(R u109 (R u103 Z1899 103) 109),(R u103 Z2823 103),(R Z4671 u127 127)⟩,⟨⟨Z1030,(R (R Z6984 u70 70) u104 104),Z1030,Z1030⟩,Z2224,(R Z3208 u128 128),(R Z5276 u127 127)⟩,⟨⟨Z1396,(R Z7741 u104 104),Z1396,Z1396⟩,(R u109 Z2361 109),Z3575,(R Z5601 u96 96)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),(R Z5994 u68 68),(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,Z1736,(R u60 Z2645 60),Z4254⟩,⟨⟨Z724,(R (R Z6724 u68 68) u70 70),Z724,Z724⟩,Z1967,(R (R Z2887 u104 104) u128 128),(R Z5077 u96 96)⟩,⟨⟨Z1167,Z7220,Z1167,Z1167⟩,(R u60 Z2254 60),(R u64 (R u60 Z3277 60) 64),(R Z5364 u96 96)⟩,⟨(R u60 Z1426 60),(R u109 (R u103 Z2423 103) 109),Z3649,(R Z5701 u127 127)⟩⟩,⟨⟨⟨(R u12 Z475 12),Z6206,(R u12 Z475 12),(R u12 Z475 12)⟩,(R u103 Z1810 103),(R u113 Z2714 113),(R Z4426 u96 96)⟩,⟨⟨Z906,(R Z6811 u68 68),Z906,Z906⟩,(R u109 Z2121 109),(R u60 Z3006 60),(R (R Z5147 u96 96) u127 127)⟩,⟨⟨Z1321,(R Z7372 u104 104),Z1321,Z1321⟩,(R u45 Z2298 45),Z3351,(R Z5455 u96 96)⟩,⟨(R u29 Z1483 29),(R u113 Z2512 113),Z3733,(R Z5734 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5798,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u93 Z1533 93),(R u113 Z2552 113),Z3824⟩,⟨⟨(R Z561 u76 76),Z6406,(R Z561 u76 76),(R Z561 u76 76)⟩,Z1837,Z2781,(R (R Z4552 u96 96) u127 127)⟩,⟨⟨Z998,(R Z6864 u68 68),Z998,Z998⟩,Z2185,(R u64 (R u60 Z3071 60) 64),Z5231⟩,⟨⟨Z1360,(R Z7689 u104 104),Z1360,Z1360⟩,(R u45 Z2330 45),Z3488,(R Z5535 u96 96)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),(R Z5865 u127 127),(R (R Z87 u68 68) u70 70),(R (R Z87 u68 68) u70 70)⟩,(R (R Z1627 u16 16) u24 24),(R u49 Z2591 49),(R Z4146 u96 96)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6630,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,Z1924,Z2840,Z4694⟩,⟨⟨(R u93 Z1077 93),(R Z6994 u70 70),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2236,(R u64 (R u60 Z3265 60) 64),(R Z5302 u127 127)⟩,⟨⟨Z1410,Z7760,Z1410,Z1410⟩,Z2382,Z3595,(R (R Z5607 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z6010 u68 68),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1760,Z2651,Z4278⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z6757 u68 68),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,(R (R Z1976 u70 70) u104 104),Z2946,(R Z5091 u96 96)⟩,⟨⟨(R u88 (R u72 Z1230 72) 88),Z7245,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,(R u60 (R u12 Z2258 12) 60),(R u64 (R u60 Z3281 60) 64),(R Z5369 u96 96)⟩,⟨(R u12 Z1430 12),(R (R Z2482 u104 104) u128 128),Z3672,(R Z5712 u96 96)⟩⟩,⟨⟨⟨Z504,Z6214,Z504,Z504⟩,Z1821,Z2734,(R Z4466 u127 127)⟩,⟨⟨Z933,(R (R Z6831 u68 68) u104 104),Z933,Z933⟩,Z2151,(R (R Z3048 u124 124) u127 127),Z5174⟩,⟨⟨Z1329,Z7494,Z1329,Z1329⟩,(R u45 Z2303 45),Z3385,(R Z5460 u96 96)⟩,⟨(R u93 Z1487 93),(R u113 Z2516 113),Z3756,(R Z5739 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5810 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u29 Z1554 29),(R u113 Z2556 113),Z3854⟩,⟨⟨(R u12 Z568 12),Z6442,(R u12 Z568 12),(R u12 Z568 12)⟩,Z1847,Z2785,Z4599⟩,⟨⟨Z1005,(R Z6910 u70 70),Z1005,Z1005⟩,Z2209,(R u45 (R u29 Z3121 29) 45),Z5242⟩,⟨⟨Z1380,Z7695,Z1380,Z1380⟩,(R u45 Z2335 45),Z3501,(R Z5540 u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5956 u68 68) u70 70),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u49 (R u1 Z1679 1) 49),(R u113 Z2605 113),Z4170⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6666,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1936,(R u64 Z2851 64),(R Z4707 u127 127)⟩,⟨⟨(R Z1116 u24 24),(R Z7016 u70 70),(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z2242,(R u64 (R u60 Z3269 60) 64),Z5320⟩,⟨⟨(R u12 Z1416 12),Z7776,(R u12 Z1416 12),(R u12 Z1416 12)⟩,(R u45 Z2394 45),Z3616,(R Z5637 u127 127)⟩⟩,⟨⟨⟨(R (R Z323 u8 8) u39 39),(R Z6022 u68 68),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,Z1765,(R Z2676 u124 124),(R Z4326 u96 96)⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u96 96),(R Z6793 u68 68),(R (R u80 (R Z826 u76 76) 80) u96 96),(R (R u80 (R Z826 u76 76) 80) u96 96)⟩,(R (R u103 (R Z2026 u71 71) 103) u104 104),Z2979,Z5134⟩,⟨⟨(R u88 (R u72 Z1239 72) 88),(R Z7269 u104 104),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,Z2270,Z3317,Z5399⟩,⟨(R (R (R Z1462 u76 76) u96 96) u124 124),(R u49 Z2494 49),Z3708,(R Z5718 u96 96)⟩⟩,⟨⟨⟨(R Z509 u76 76),Z6268,(R Z509 u76 76),(R Z509 u76 76)⟩,Z1825,Z2754,(R Z4519 u96 96)⟩,⟨⟨Z960,(R (R Z6840 u68 68) u104 104),Z960,Z960⟩,Z2158,(R u60 Z3054 60),(R Z5186 u127 127)⟩,⟨⟨Z1345,(R Z7523 u104 104),Z1345,Z1345⟩,(R u109 Z2314 109),Z3434,Z5488⟩,⟨(R u93 Z1494 93),Z2522,Z3767,(R Z5745 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z5842 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u29 Z1564 29),(R u49 Z2576 49),Z3868⟩,⟨⟨(R u12 Z575 12),Z6510,(R u12 Z575 12),(R u12 Z575 12)⟩,(R (R Z1867 u68 68) u104 104),(R Z2808 u39 39),(R Z4618 u127 127)⟩,⟨⟨(R u88 Z1022 88),(R (R Z6951 u70 70) u104 104),(R u88 Z1022 88),(R u88 Z1022 88)⟩,Z2214,Z3202,(R Z5263 u96 96)⟩,⟨⟨Z1388,(R Z7710 u104 104),Z1388,Z1388⟩,(R u109 Z2356 109),Z3531,(R Z5587 u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5974 u68 68),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1712,(R u113 Z2615 113),(R Z4187 u127 127)⟩,⟨⟨(R Z695 u16 16),(R (R Z6714 u68 68) u70 70),(R Z695 u16 16),(R Z695 u16 16)⟩,Z1945,Z2867,(R Z4730 u127 127)⟩,⟨⟨(R u88 Z1132 88),(R Z7180 u104 104),(R u88 Z1132 88),(R u88 Z1132 88)⟩,(R u12 Z2249 12),(R u64 Z3273 64),Z5343⟩,⟨⟨(R u12 Z1421 12),(R Z7798 u104 104),(R u12 Z1421 12),(R u12 Z1421 12)⟩,(R u109 (R u103 Z2410 103) 109),Z3635,(R Z5658 u96 96)⟩⟩,⟨⟨⟨Z459,(R Z6150 u71 71),Z459,Z459⟩,(R u103 Z1797 103),(R Z2680 u124 124),(R Z4366 u127 127)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6799 u68 68),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2042,(R Z2993 u124 124),(R Z5142 u96 96)⟩,⟨⟨(R u29 Z1255 29),(R Z7345 u104 104),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R (R Z2291 u76 76) u124 124),Z3333,(R Z5417 u127 127)⟩,⟨(R u29 Z1473 29),(R u113 Z2507 113),Z3716,(R Z5723 u96 96)⟩⟩,⟨⟨⟨(R u12 Z513 12),Z6350,(R u12 Z513 12),(R u12 Z513 12)⟩,Z1829,Z2768,(R Z4535 u96 96)⟩,⟨⟨Z985,(R Z6849 u68 68),Z985,Z985⟩,Z2171,(R u64 (R u60 Z3058 60) 64),Z5194⟩,⟨⟨Z1349,(R Z7541 u104 104),Z1349,Z1349⟩,(R u109 Z2318 109),Z3455,(R Z5498 u127 127)⟩,⟨(R u29 Z1503 29),(R u49 Z2527 49),Z3793,(R (R Z5752 u96 96) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15130 ok15130)
