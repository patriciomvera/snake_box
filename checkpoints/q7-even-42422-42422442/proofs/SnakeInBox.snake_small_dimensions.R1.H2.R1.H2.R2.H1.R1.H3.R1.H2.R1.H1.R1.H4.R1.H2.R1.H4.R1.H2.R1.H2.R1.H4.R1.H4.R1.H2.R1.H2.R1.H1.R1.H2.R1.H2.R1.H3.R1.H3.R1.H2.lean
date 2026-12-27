import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s35295 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1153051262549885104) (lf 96768163708966) (lf 57349)) (node (lf 52228882882575) (lf 15033172003) (lf 52228882882575) (lf 52228882882575)) (node (lf 93696104703966975552176150) (lf 6420241640352802766872) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1513262256791076936) (lf 882795697320525860) (lf 1513262256791076936) (lf 1513262256791076936))) (node (node (lf 1122313) (lf 3350935) (lf 8781397866791225835556) (lf 1122313)) (node (lf 31338833174565) (lf 774711505823563816) (lf 31338833174565) (lf 31338833174565)) (node (lf 1564851) (lf 7527055295275178770462) (lf 1564851) (lf 1564851)) (node (lf 696345) (lf 140753327317100) (lf 696345) (lf 696345))) (node (node (lf 9961593105863866925062) (lf 3375413) (lf 1153049059767681072) (lf 9961593105863866925062)) (node (lf 90671650296583557193433100) (lf 963882483530252364) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 680003) (lf 7822239238048180518958) (lf 680003) (lf 680003)) (node (lf 827459) (lf 1153030365385375752) (lf 827459) (lf 827459))) (node (node (lf 47832447049751) (lf 3285391) (lf 47832447049751) (lf 47832447049751)) (node (lf 106114751766697) (lf 109962706092076) (lf 106114751766697) (lf 106114751766697)) (node (lf 128107132035271) (lf 1098963530625744908) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282128667113555558440) (lf 9076536752677232869390) (lf 13282128667113555558440) (lf 13282128667113555558440)))) (node (node (node (lf 1335435) (lf 134705544077493) (lf 135251742343216) (lf 1335435)) (node (lf 417827) (lf 864774695835664408) (lf 417827) (lf 417827)) (node (lf 9076626847213796245654) (lf 7527136356769936703512) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 64327135158293) (lf 1098969578946330662) (lf 64327135158293) (lf 64327135158293))) (node (node (lf 756688309476966532) (lf 3293453) (lf 9002839860469435924516) (lf 756688309476966532)) (node (lf 57728186064937) (lf 954857689941966892) (lf 57728186064937) (lf 57728186064937)) (node (lf 499757) (lf 7896125284738862252062) (lf 499757) (lf 499757)) (node (lf 1826971) (lf 7231763262812585050120) (lf 1826971) (lf 1826971))) (node (node (lf 10134659219) (lf 3440961) (lf 9076897063737167347768) (lf 10134659219)) (node (lf 8707709976289488486564) (lf 100065759117336) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 125908377215173) (lf 7896125296833490157620) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925283) (lf 96766418878476) (lf 1925283) (lf 1925283))) (node (node (lf 118209782210711) (lf 3539325) (lf 118209782210711) (lf 118209782210711)) (node (lf 8929043885775664726162) (lf 105565196386356) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5302214667) (lf 1098963530759962638) (lf 5302214667) (lf 5302214667)) (node (lf 7315742797) (lf 108861583835156) (lf 7315742797) (lf 7315742797)))) (node (node (node (lf 9463472261) (lf 974965) (lf 135253084520516) (lf 9463472261)) (node (lf 125905692598437) (lf 878297595318222876) (lf 125905692598437) (lf 125905692598437)) (node (lf 31339638497305) (lf 7526983236581629083676) (lf 31339638497305) (lf 31339638497305)) (node (lf 1098999269653250196) (lf 1062950677531951160) (lf 1098999269653250196) (lf 1098999269653250196))) (node (node (lf 7453250302387237781643) (lf 3490077) (lf 9076870031144286797860) (lf 7453250302387237781643)) (node (lf 128105521160357) (lf 954870335063883822) (lf 128105521160357) (lf 128105521160357)) (node (lf 12953575607) (lf 7379517376979811090472) (lf 12953575607) (lf 12953575607)) (node (lf 15101305037) (lf 135249057988616) (lf 15101305037) (lf 15101305037))) (node (node (lf 83418980732527781374738436) (lf 3539277) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 91276186993368266130636814) (lf 112160655638556) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 98531217821735768159698950) (lf 8265105231896812109908) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443580645) (lf 9002803818478277361676) (lf 16443580645) (lf 16443580645))) (node (node (lf 84122774184073) (lf 11275624488) (lf 84122774184073) (lf 84122774184073)) (node (lf 101716973740181) (lf 12885540928) (lf 101716973740181) (lf 101716973740181)) (node (lf 114912724082885) (lf 738675561106538518) (lf 114912724082885) (lf 114912724082885)) (node (lf 1648378493358686254) (lf 1153055654958497812) (lf 1648378493358686254) (lf 1648378493358686254)))) (node (node (node (lf 1543626759) (lf 140753999085790) (lf 135255500439656) (lf 1543626759)) (node (lf 88859811084653856798556166) (lf 810737553727979550) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 106115288604825) (lf 6346436652957855711262) (lf 106115288604825) (lf 106115288604825)) (node (lf 9076798001593970114710) (lf 1098987171132375110) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 112711552835717) (lf 3260711) (lf 8560118009296671146032) (lf 112711552835717)) (node (lf 11611234443) (lf 954863182198366262) (lf 11611234443) (lf 11611234443)) (node (lf 1441187618913452080) (lf 7527082324569524437036) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 14967038111) (lf 7674638242969750470664) (lf 14967038111) (lf 14967038111))) (node (node (lf 117110136348821) (lf 3408225) (lf 117110136348821) (lf 117110136348821)) (node (lf 8781442908838841073806) (lf 123155906297886) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 7047028807) (lf 1107970729612066824) (lf 7047028807) (lf 7047028807)) (node (lf 7449927751) (lf 107761669537806) (lf 7449927751) (lf 7449927751))) (node (node (lf 1302683) (lf 13423108168) (lf 1302683) (lf 1302683)) (node (lf 9002857885867424759956) (lf 117661971955796) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 44535523106831) (lf 12349300792) (lf 44535523106831) (lf 44535523106831)) (node (lf 17248936113) (lf 9076536757075279380502) (lf 17248936113) (lf 17248936113))))) (node (node (node (node (lf 548883) (lf 16577896691) (lf 127554489745446) (lf 548883)) (node (lf 86441664369572064459407374) (lf 734172511369134104) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 105015777091751) (lf 774702704026288152) (lf 105015777091751) (lf 105015777091751)) (node (lf 123159329734856) (lf 1071946881670430756) (lf 123159329734856) (lf 123159329734856))) (node (node (lf 9740205143286557491204) (lf 3547567) (lf 6789194542823244169252) (lf 9740205143286557491204)) (node (lf 26940786663433) (lf 819747494782369827) (lf 26940786663433) (lf 26940786663433)) (node (lf 1466523) (lf 8264925058224903012382) (lf 1466523) (lf 1466523)) (node (lf 12691792315561036808216) (lf 140753864188020) (lf 12691792315561036808216) (lf 12691792315561036808216))) (node (node (lf 783713206178758790) (lf 3408183) (lf 1153055656837546032) (lf 783713206178758790)) (node (lf 97318390292645) (lf 117660831105102) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728707) (lf 7822338317239982850094) (lf 1728707) (lf 1728707)) (node (lf 106994141370981130044981282) (lf 1153049057083326472) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 100615582834835) (lf 3539315) (lf 100615582834835) (lf 100615582834835)) (node (lf 864788446912544936) (lf 117659287601196) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 114912455598217) (lf 698140415144149006) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241449) (lf 1153018271159943182) (lf 15638241449) (lf 15638241449)))) (node (node (node (lf 7158066364012550996100) (lf 1103514964915290292) (lf 114361557975096) (lf 7158066364012550996100)) (node (lf 1466531) (lf 918841536568459288) (lf 1466531) (lf 1466531)) (node (lf 35737953558581) (lf 7822320290746845429784) (lf 35737953558581) (lf 35737953558581)) (node (lf 51132995510293) (lf 882802294390292528) (lf 51132995510293) (lf 51132995510293))) (node (node (lf 900812294652502150) (lf 3490067) (lf 8560172045895129923620) (lf 900812294652502150)) (node (lf 92919941079177) (lf 963877534184423468) (lf 92919941079177) (lf 92919941079177)) (node (lf 12953559197) (lf 6420241649148895789096) (lf 12953559197) (lf 12953559197)) (node (lf 999920077649821850) (lf 8707529810309797806088) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 14161207443) (lf 3178821) (lf 8560226106682844512324) (lf 14161207443)) (node (lf 8707709976289488437388) (lf 10201186328) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8412670172896167502018) (lf 7822284278442500816950) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876069) (lf 130851279847436) (lf 1876069) (lf 1876069))) (node (node (lf 7896026202252887867526) (lf 98966985793588) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 29140480991253) (lf 116560312827956) (lf 29140480991253) (lf 29140480991253)) (node (lf 1053954476615417994) (lf 698140415546802196) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 13429720636300764741676) (lf 6125057704176870785044) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 10000375941) (lf 958569) (lf 129755660517446) (lf 10000375941)) (node (lf 125906229502117) (lf 864780749122306076) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362543145) (lf 7527028272577902870556) (lf 4362543145) (lf 4362543145)) (node (lf 5839052823) (lf 891820488761327684) (lf 5839052823) (lf 5839052823))) (node (node (lf 42334217674763) (lf 3440927) (lf 8560081975002093977638) (lf 42334217674763)) (node (lf 128104984289417) (lf 864790095440904244) (lf 128104984289417) (lf 128104984289417)) (node (lf 12819292335) (lf 7527172394363048755240) (lf 12819292335) (lf 12819292335)) (node (lf 14832738461) (lf 8560027915313891016712) (lf 14832738461) (lf 14832738461))) (node (node (lf 117108257235091) (lf 3178833) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015240155303) (lf 123155772080156) (lf 105015240155303) (lf 105015240155303)) (node (lf 963880284776317062) (lf 10402988040) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906676933) (lf 1153029266142167052) (lf 15906676933) (lf 15906676933))) (node (node (lf 828746454143238280) (lf 13087637548) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 134702322573461) (lf 112163608428616) (lf 134702322573461) (lf 134702322573461)) (node (lf 130306155323589) (lf 882790749182656534) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040911023) (lf 114359276273686) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 4764917767) (lf 135255903944894) (lf 17181802604) (lf 4764917767)) (node (lf 96218610196615) (lf 864780749256523806) (lf 96218610196615) (lf 96218610196615)) (node (lf 864792845495894168) (lf 7822176178857304195102) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 5839167513) (lf 1062963871671484496) (lf 5839167513) (lf 5839167513))) (node (node (lf 918828891447050372) (lf 3391789) (lf 7674728336952530599984) (lf 918828891447050372)) (node (lf 8633859947400709554314) (lf 918839882200670272) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 106115557171377) (lf 864785691690139692) (lf 106115557171377) (lf 106115557171377)) (node (lf 1585320401457348688) (lf 9002803816279254106120) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 7822230220957885309074) (lf 3162467) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 26941189365801) (lf 100066832859176) (lf 26941189365801) (lf 26941189365801)) (node (lf 57729796874309) (lf 698140415009931276) (lf 57729796874309) (lf 57729796874309)) (node (lf 6912794663) (lf 129751902421006) (lf 6912794663) (lf 6912794663))) (node (node (lf 33537050976269) (lf 13691543628) (lf 33537050976269) (lf 33537050976269)) (node (lf 1499191) (lf 7084252369413516525592) (lf 1499191) (lf 1499191)) (node (lf 61028197523471) (lf 13959913552) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906709681) (lf 91270471270436) (lf 15906709681) (lf 15906709681))))) (node (node (node (node (lf 1204357) (lf 2007157) (lf 17181229094) (lf 1204357)) (node (lf 999886538786652302) (lf 774708756306296856) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 135802102669479) (lf 6715398552731947221016) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430150867) (lf 792724804284579878) (lf 14430150867) (lf 14430150867))) (node (node (lf 9740205152083657170948) (lf 3260681) (lf 8781442902787499622436) (lf 9740205152083657170948)) (node (lf 57727112241161) (lf 810742501865848876) (lf 57727112241161) (lf 57727112241161)) (node (lf 4362575925) (lf 7527091324072197799966) (lf 4362575925) (lf 4362575925)) (node (lf 778315) (lf 7231754255613330292744) (lf 778315) (lf 778315))) (node (node (lf 95668115988614) (lf 3391803) (lf 9076680890955053170744) (lf 95668115988614)) (node (lf 103915728511141) (lf 1008922875703066708) (lf 103915728511141) (lf 103915728511141)) (node (lf 97926681115943860034904130) (lf 7084369478396991160372) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876163) (lf 7305550241306580729868) (lf 1876163) (lf 1876163))) (node (node (lf 118208171548823) (lf 3187075) (lf 118208171548823) (lf 118208171548823)) (node (lf 7717953587) (lf 105564793733166) (lf 7717953587) (lf 7717953587)) (node (lf 936859236700815496) (lf 792718756098211854) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7449976939) (lf 1153049057485979662) (lf 7449976939) (lf 7449976939)))) (node (node (node (lf 2483101701) (lf 7986798647) (lf 134152767569976) (lf 2483101701)) (node (lf 55528894341157) (lf 954846689523949592) (lf 55528894341157) (lf 55528894341157)) (node (lf 35737953558569) (lf 954846689524039704) (lf 35737953558569) (lf 35737953558569)) (node (lf 134705007206597) (lf 1062946279485440048) (lf 134705007206597) (lf 134705007206597))) (node (node (lf 2885787659) (lf 3277077) (lf 8781541981979301953572) (lf 2885787659)) (node (lf 128104984289447) (lf 864786796906020910) (lf 128104984289447) (lf 128104984289447)) (node (lf 864795044384964764) (lf 7379472340983537303592) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 6510321693) (lf 91268592222216) (lf 6510321693) (lf 6510321693))) (node (node (lf 29139004465171) (lf 3342661) (lf 8560226107782356140102) (lf 29139004465171)) (node (lf 61026184060971) (lf 86871887822876) (lf 61026184060971) (lf 61026184060971)) (node (lf 8412670172895966150788) (lf 918839882334961728) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258149) (lf 8560027917512914272268) (lf 7047258149) (lf 7047258149))) (node (node (lf 13745439023113) (lf 13087473688) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339638464533) (lf 109963377180726) (lf 31339638464533) (lf 31339638464533)) (node (lf 59928820162629) (lf 828747553519894548) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906676941) (lf 1153018271562596372) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 13221666949) (lf 1693418338862825528) (lf 127557308317776) (lf 13221666949)) (node (lf 8412490009117514285188) (lf 954870333855924252) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 101717107974313) (lf 7527055294175667142684) (lf 101717107974313) (lf 101717107974313)) (node (lf 118211661586583) (lf 1071964473856475204) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 9887797112474035109892) (lf 3178789) (lf 8560118003799113007142) (lf 9887797112474035109892)) (node (lf 8560081976655523119240) (lf 954862082686738484) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1564847) (lf 7896125290236420390952) (lf 1564847) (lf 1564847)) (node (lf 6510338079) (lf 6494001586253917896712) (lf 6510338079) (lf 6510338079))) (node (node (lf 86321931657349) (lf 3277145) (lf 86321931657349) (lf 86321931657349)) (node (lf 96218744414351) (lf 98966650126366) (lf 96218744414351) (lf 96218744414351)) (node (lf 1646665) (lf 828747552714588168) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 1153049057351761932) (lf 15369543845) (lf 15369543845))) (node (node (lf 101165338640520) (lf 12080021539) (lf 101165338640520) (lf 101165338640520)) (node (lf 101716973625493) (lf 123158724870216) (lf 101716973625493) (lf 101716973625493)) (node (lf 130305886822541) (lf 1062934734277804054) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040960233) (lf 6125057705276382412822) (lf 16040960233) (lf 16040960233)))) (node (node (node (lf 11208302727) (lf 17248821441) (lf 17181868148) (lf 11208302727)) (node (lf 127005875364007) (lf 918821190502998046) (lf 127005875364007) (lf 127005875364007)) (node (lf 516147) (lf 7379472335485979164702) (lf 516147) (lf 516147)) (node (lf 712777) (lf 140751448268880) (lf 712777) (lf 712777))) (node (node (lf 1171471) (lf 3506479) (lf 7674737344151785357360) (lf 1171471)) (node (lf 59926403964965) (lf 963875879145463872) (lf 59926403964965) (lf 59926403964965)) (node (lf 9445602264933595545776) (lf 918828887218683948) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 123709958095056) (lf 9002839845076273135624) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 1237015) (lf 3211625) (lf 1237015) (lf 1237015)) (node (lf 11215908654132681343016) (lf 11274928168) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 57729259970569) (lf 792718755963994124) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257831) (lf 6125057700878335901710) (lf 15638257831) (lf 15638257831))) (node (node (lf 103914386137229) (lf 639043) (lf 103914386137229) (lf 103914386137229)) (node (lf 31339772698647) (lf 6420178589958019465240) (lf 31339772698647) (lf 31339772698647)) (node (lf 100949364644900102929465358) (lf 16375513115) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17248886993) (lf 108862657576996) (lf 17248886993) (lf 17248886993))))) (node (node (node (node (lf 1204359) (lf 958517) (lf 114361021104176) (lf 1204359)) (node (lf 1335331) (lf 810731500307120152) (lf 1335331) (lf 1335331)) (node (lf 135801968320663) (lf 7895990173451506008088) (lf 135801968320663) (lf 135801968320663)) (node (lf 1744981) (lf 936839992360697894) (lf 1744981) (lf 1744981))) (node (node (lf 92919001325701) (lf 3457291) (lf 7305739405685070168100) (lf 92919001325701)) (node (lf 31338833158153) (lf 918841537910636588) (lf 31338833158153) (lf 31338833158153)) (node (lf 4094074925) (lf 7527136360068471586846) (lf 4094074925) (lf 4094074925)) (node (lf 1810635) (lf 9002641686692668473352) (lf 1810635) (lf 1810635))) (node (node (lf 3422724115) (lf 3522875) (lf 8707908139066776682552) (lf 3422724115)) (node (lf 130304007577741) (lf 92369177608216) (lf 130304007577741) (lf 130304007577741)) (node (lf 97926681115943859833552900) (lf 7527172400960118521908) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892547) (lf 1153002877862707212) (lf 1892547) (lf 1892547))) (node (node (lf 100615985488019) (lf 3416479) (lf 100615985488019) (lf 100615985488019)) (node (lf 12148170899) (lf 116559910174766) (lf 12148170899) (lf 12148170899)) (node (lf 1044949476249731208) (lf 936833944174329870) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040943787) (lf 91269397528596) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 4630618117) (lf 16577781975) (lf 114362363281476) (lf 4630618117)) (node (lf 88255274414891845003001860) (lf 756694358065217564) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 3825655833) (lf 6420178592157042720796) (lf 3825655833) (lf 3825655833)) (node (lf 990909030104334484) (lf 882806692436803640) (lf 990909030104334484) (lf 990909030104334484))) (node (node (lf 13624254603) (lf 3277079) (lf 8707908128071660404772) (lf 13624254603)) (node (lf 101716705222821) (lf 918841538044854318) (lf 101716705222821) (lf 101716705222821)) (node (lf 4362592287) (lf 7527055300772736909352) (lf 4362592287) (lf 4362592287)) (node (lf 761933) (lf 108860778528776) (lf 761933) (lf 761933))) (node (node (lf 46732801155093) (lf 3260743) (lf 9076897090125446414440) (lf 46732801155093)) (node (lf 61026184060943) (lf 98966515908636) (lf 61026184060943) (lf 61026184060943)) (node (lf 47834057990151) (lf 918844280381472840) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852564549) (lf 1153011673955860492) (lf 7852564549) (lf 7852564549))) (node (node (lf 31337759285257) (lf 13087506460) (lf 31337759285257) (lf 31337759285257)) (node (lf 93091568025198314593337380) (lf 117659958689846) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 100344827939109294114947140) (lf 1044920335634071572) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1957999) (lf 7305793440084505690132) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1006706695) (lf 1711431637323710524) (lf 17181573200) (lf 1006706695)) (node (lf 30239724216359) (lf 774706001822973982) (lf 30239724216359) (lf 30239724216359)) (node (lf 101717107875993) (lf 7822284264148849655836) (lf 101717107875993) (lf 101717107875993)) (node (lf 999917328870719638) (lf 936857584546742342) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 112710479093899) (lf 3326245) (lf 8707908129171172032550) (lf 112710479093899)) (node (lf 1400875) (lf 864791194952532022) (lf 1400875) (lf 1400875)) (node (lf 11806208975238779568176) (lf 7379481350381815316524) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15101321431) (lf 9002758780282980319240) (lf 15101321431) (lf 15101321431))) (node (node (lf 117108257235077) (lf 3490139) (lf 117108257235077) (lf 117108257235077)) (node (lf 131404458746023) (lf 112160789856286) (lf 131404458746023) (lf 131404458746023)) (node (lf 40136939708425) (lf 1044920334828765192) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986815079) (lf 90169483231246) (lf 7986815079) (lf 7986815079))) (node (node (lf 253979) (lf 12886237248) (lf 253979) (lf 253979)) (node (lf 134702859460757) (lf 123158993305676) (lf 134702859460757) (lf 134702859460757)) (node (lf 8707854109071898132620) (lf 11007123492) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17248936169) (lf 7305649325995941199894) (lf 17248936169) (lf 17248936169)))) (node (node (node (lf 13355835527) (lf 3219847) (lf 7231871364596804927524) (lf 13355835527)) (node (lf 8486322021408760414342) (lf 954852741804097566) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1564861) (lf 7895981169550786134046) (lf 1564861) (lf 1564861)) (node (lf 794709) (lf 1108013062084804712) (lf 794709) (lf 794709))) (node (node (lf 43432789794823) (lf 3309873) (lf 8781587024572645507120) (lf 43432789794823)) (node (lf 59926672416805) (lf 954875282128011340) (lf 59926672416805) (lf 59926672416805)) (node (lf 1153027620096901296) (lf 1008900880974069804) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 140752589652176) (lf 8707745983091911983112) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 30238650327059) (lf 3244397) (lf 30238650327059) (lf 30238650327059)) (node (lf 97318524526761) (lf 95669054717996) (lf 97318524526761) (lf 97318524526761)) (node (lf 7047028745) (lf 936833944040112140) (lf 7047028745) (lf 7047028745)) (node (lf 16577781959) (lf 7305649321597894688782) (lf 16577781959) (lf 16577781959))) (node (node (lf 990895282651873420) (lf 14228676692) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 65424633159703) (lf 6420223625954293252120) (lf 65424633159703) (lf 65424633159703)) (node (lf 53331750412365) (lf 2097307) (lf 53331750412365) (lf 53331750412365)) (node (lf 1153052362330144976) (lf 130852890460196) (lf 1153052362330144976) (lf 1153052362330144976)))))) (node (node (node (node (node (lf 90117) (lf 1990771) (lf 101166210285606) (lf 90117)) (node (lf 10551816850382935736334) (lf 15033720928) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 93696104730989123407757334) (lf 6715389545532692463640) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14027432137) (lf 891802896575283236) (lf 14027432137) (lf 14027432137))) (node (node (lf 40134925950981) (lf 3449251) (lf 9002758795676143108132) (lf 40134925950981)) (node (lf 22542605918217) (lf 774711499381112872) (lf 22542605918217) (lf 22542605918217)) (node (lf 1564843) (lf 783713201815928862) (lf 1564843) (lf 1564843)) (node (lf 794697) (lf 1099009161364930670) (lf 794697) (lf 794697))) (node (node (lf 9961593105864873598982) (lf 3391797) (lf 8781713125362212110384) (lf 9961593105864873598982)) (node (lf 90673421238059478307651620) (lf 116553870327843) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1614019) (lf 7527136368864564609070) (lf 1614019) (lf 1614019)) (node (lf 827427) (lf 8560226073697495678984) (lf 827427) (lf 827427))) (node (node (lf 84022336846697872777953286) (lf 3309935) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11879686313) (lf 112161729380396) (lf 11879686313) (lf 11879686313)) (node (lf 114912455614601) (lf 1107970729880502284) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257865) (lf 1153011674090078222) (lf 15638257865) (lf 15638257865)))) (node (node (node (lf 1597579) (lf 134706416615636) (lf 17181311024) (lf 1597579)) (node (lf 1351843) (lf 878307490654584856) (lf 1351843) (lf 1351843)) (node (lf 9076653869361651826838) (lf 864774696573861912) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7852433477) (lf 1107976778201088038) (lf 7852433477) (lf 7852433477))) (node (node (lf 900803497552822404) (lf 3162383) (lf 9076626836764408348708) (lf 900803497552822404)) (node (lf 57727649128457) (lf 954857684640227372) (lf 57727649128457) (lf 57727649128457)) (node (lf 499741) (lf 954849988058923038) (lf 499741) (lf 499741)) (node (lf 1728715) (lf 8559928836122088685576) (lf 1728715) (lf 1728715))) (node (node (lf 12013707411) (lf 3506497) (lf 1153055657374416952) (lf 12013707411)) (node (lf 8707655931444491223180) (lf 105563317338136) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 117111478853765) (lf 7896161325630509187124) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990851) (lf 101164465455116) (lf 1990851) (lf 1990851))) (node (node (lf 6715326495144419672198) (lf 3383707) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1482805) (lf 109963242962996) (lf 1482805) (lf 1482805)) (node (lf 15772262603) (lf 1107970730014720014) (lf 15772262603) (lf 15772262603)) (node (lf 7315742765) (lf 134150351650836) (lf 7315742765) (lf 7315742765)))) (node (node (node (lf 10000343173) (lf 974953) (lf 17181474884) (lf 10000343173)) (node (lf 99517145063557) (lf 810737553593761820) (lf 99517145063557) (lf 99517145063557)) (node (lf 3825639465) (lf 711654508266242076) (lf 3825639465) (lf 3825639465)) (node (lf 1761367) (lf 1071957876786708536) (lf 1761367) (lf 1761367))) (node (node (lf 1155085) (lf 3522845) (lf 1153055656032239652) (lf 1155085)) (node (lf 128104447385737) (lf 963865988708352046) (lf 128104447385737) (lf 128104447385737)) (node (lf 12953575599) (lf 7896026211044618059816) (lf 12953575599) (lf 12953575599)) (node (lf 15101304989) (lf 17180983304) (lf 15101304989) (lf 15101304989))) (node (node (lf 83418980840614172431630340) (lf 3359055) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 91277957943850287122169894) (lf 10469621788) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 127008023060679) (lf 698134917183275016) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241477) (lf 1153018271025725452) (lf 15638241477) (lf 15638241477))) (node (node (lf 101715094462613) (lf 13087604776) (lf 101715094462613) (lf 101715094462613)) (node (lf 134702591025331) (lf 116561118134336) (lf 134702591025331) (lf 134702591025331)) (node (lf 114912724082829) (lf 747682760361295894) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958123) (lf 90170020102166) (lf 1958123) (lf 1958123)))) (node (node (node (lf 2617368583) (lf 140753999085758) (lf 17181769832) (lf 2617368583)) (node (lf 88859811120682653817520134) (lf 878300893987373086) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 864792845495992488) (lf 6715371534432717832222) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6510272597) (lf 1107994370387132486) (lf 6510272597) (lf 6510272597))) (node (node (lf 112711552966797) (lf 3309863) (lf 9002839867066505691184) (lf 112711552966797)) (node (lf 15772000427) (lf 954870335600754742) (lf 15772000427) (lf 15772000427)) (node (lf 106115691389105) (lf 7527091331768779194412) (lf 106115691389105) (lf 106115691389105)) (node (lf 1826975) (lf 8560081958509419560968) (lf 1826975) (lf 1826975))) (node (node (lf 117110136283269) (lf 3490145) (lf 117110136283269) (lf 117110136283269)) (node (lf 8781505959783715651726) (lf 94569274638376) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 4899528713) (lf 140747891343368) (lf 4899528713) (lf 4899528713)) (node (lf 7449927719) (lf 108861181181966) (lf 7449927719) (lf 7449927719))) (node (node (lf 1269907) (lf 13422362691) (lf 1269907) (lf 1269907)) (node (lf 9002839869819446395028) (lf 123159530176596) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 61028331806735) (lf 13153894427) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040730801) (lf 1153011674626949142) (lf 16040730801) (lf 16040730801))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16577880275) (lf 129753513033766) (lf 77978150488493595035746308)) (node (lf 105014031999119) (lf 878287699444989976) (lf 105014031999119) (lf 105014031999119)) (node (lf 105015777091735) (lf 7822194189957278826520) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728595) (lf 1098968479434702884) (lf 1728595) (lf 1728595))) (node (node (lf 9740205152082650513412) (lf 3178761) (lf 7231916400593078714404) (lf 9740205152082650513412)) (node (lf 57727649128487) (lf 918841537642201128) (lf 57727649128487) (lf 57727649128487)) (node (lf 1400987) (lf 7379508364282998194206) (lf 1400987) (lf 1400987)) (node (lf 778333) (lf 140753998405750) (lf 778333) (lf 778333))) (node (node (lf 86871016292486) (lf 3424567) (lf 1153056756349190192) (lf 86871016292486)) (node (lf 97318390292621) (lf 963886879429279828) (lf 97318390292621) (lf 97318390292621)) (node (lf 1613893) (lf 954858784151945262) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 8781713103371979554824) (lf 1892581) (lf 1892581))) (node (node (lf 118207768879251) (lf 3252619) (lf 118207768879251) (lf 118207768879251)) (node (lf 1466419) (lf 123156845821996) (lf 1466419) (lf 1466419)) (node (lf 128106595131529) (lf 10403037198) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108474212521) (lf 9002839848374808018958) (lf 128108474212521) (lf 128108474212521)))) (node (node (node (lf 1089541) (lf 1103514964915290292) (lf 127555697705016) (lf 1089541)) (node (lf 1351717) (lf 83568118751256) (lf 1351717) (lf 1351717)) (node (lf 31339772813353) (lf 7896107267041817853976) (lf 31339772813353) (lf 31339772813353)) (node (lf 64327135043605) (lf 891809493645049904) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 900812294652502148) (lf 3522835) (lf 9002893903664964468772) (lf 900812294652502148)) (node (lf 128104447402149) (lf 1008900885470511148) (lf 128104447402149) (lf 128104447402149)) (node (lf 12685058221) (lf 6641602578033813061672) (lf 12685058221) (lf 12685058221)) (node (lf 1810525) (lf 82472499068936) (lf 1810525) (lf 1810525))) (node (node (lf 7748434236364146507923) (lf 3195205) (lf 8707908145663846449220) (lf 7748434236364146507923)) (node (lf 1433647) (lf 116558433779736) (lf 1433647) (lf 1433647)) (node (lf 7822338331541218279556) (lf 8265006136212335362102) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315726437) (lf 135249326424076) (lf 7315726437) (lf 7315726437))) (node (node (lf 7896026205551489900678) (lf 10200834072) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 64324987412517) (lf 117659824472116) (lf 64324987412517) (lf 64324987412517)) (node (lf 1679437) (lf 738675560972320788) (lf 1679437) (lf 1679437)) (node (lf 15906726093) (lf 6493992585651732906004) (lf 15906726093) (lf 15906726093)))) (node (node (node (lf 11074117765) (lf 7852597305) (lf 130855172161606) (lf 11074117765)) (node (lf 125906229436549) (lf 878307490923020316) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362543129) (lf 7379472334386467536924) (lf 4362543129) (lf 4362543129)) (node (lf 7986667543) (lf 936856485035114564) (lf 7986667543) (lf 7986667543))) (node (node (lf 24740957888517) (lf 3473695) (lf 9002803832771928522790) (lf 24740957888517)) (node (lf 128105521160329) (lf 878307492533633076) (lf 128105521160329) (lf 128105521160329)) (node (lf 12819292319) (lf 7822320299542938452008) (lf 12819292319) (lf 12819292319)) (node (lf 1826911) (lf 8707601867903835865096) (lf 1826911) (lf 1826911))) (node (node (lf 99516339626131) (lf 3211601) (lf 99516339626131) (lf 99516339626131)) (node (lf 97318524477583) (lf 92369580261406) (lf 97318524477583) (lf 97318524477583)) (node (lf 1035937878814244998) (lf 738675560167014408) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906676901) (lf 1153030365653811212) (lf 15906676901) (lf 15906676901))) (node (node (lf 84122707067016) (lf 11678277678) (lf 84122707067016) (lf 84122707067016)) (node (lf 103916265447589) (lf 13422411848) (lf 103916265447589) (lf 103916265447589)) (node (lf 114912724033677) (lf 891797948437413910) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958063) (lf 127553416003606) (lf 1958063) (lf 1958063)))) (node (node (node (lf 4765048839) (lf 2105569) (lf 135255903092846) (lf 4765048839)) (node (lf 127005338443943) (lf 864777994370547742) (lf 127005338443943) (lf 127005338443943)) (node (lf 864792845361676440) (lf 6641602572536254922782) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 6510272585) (lf 1071971070926241872) (lf 6510272585) (lf 6510272585))) (node (node (lf 918828892453707914) (lf 3457325) (lf 8560172052492199690288) (lf 918828892453707914)) (node (lf 1417261) (lf 105564055650368) (lf 1417261) (lf 1417261)) (node (lf 141300197728441) (lf 7822284272944942678060) (lf 141300197728441) (lf 141300197728441)) (node (lf 141302345490641) (lf 1153018270757289992) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 7822230218758660702340) (lf 3195235) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737416622125) (lf 105564391079976) (lf 35737416622125) (lf 35737416622125)) (node (lf 44535120437257) (lf 10403020812) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040927463) (lf 134149948997646) (lf 16040927463) (lf 16040927463))) (node (node (lf 10478164998020038606868) (lf 13690830915) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 31339772796967) (lf 702645109988229144) (lf 31339772796967) (lf 31339772796967)) (node (lf 100949364644900102929465414) (lf 15570526312) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17248919761) (lf 96768029491236) (lf 17248919761) (lf 17248919761))))) (node (node (node (node (lf 1335429) (lf 958579) (lf 101166881374256) (lf 1335429)) (node (lf 999903581552459926) (lf 774702703288090648) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 135802102669463) (lf 7379481339386699038744) (lf 135802102669463) (lf 135802102669463)) (node (lf 16309199059) (lf 828753601303609382) (lf 16309199059) (lf 16309199059))) (node (node (lf 92919001325703) (lf 3293449) (lf 9002803831672416895012) (lf 92919001325703)) (node (lf 31339370061861) (lf 810742495423397932) (lf 31339370061861) (lf 31339370061861)) (node (lf 4362575917) (lf 819741998834958366) (lf 4362575917) (lf 4362575917)) (node (lf 12765570287955020955674) (lf 7305541231908302716936) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 783713206178758790) (lf 3440955) (lf 8560181064089500958776) (lf 783713206178758790)) (node (lf 97318390243469) (lf 1008923975214694486) (lf 97318390243469) (lf 97318390243469)) (node (lf 97926090784102505085681668) (lf 8264961099116549947444) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876131) (lf 8707502790911056789516) (lf 1876131) (lf 1876131))) (node (node (lf 100615582834823) (lf 3219847) (lf 100615582834823) (lf 100615582834823)) (node (lf 3691405331) (lf 109962840309806) (lf 3691405331) (lf 3691405331)) (node (lf 8560226109437932765320) (lf 828747553117241358) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040960235) (lf 1153052356020912142) (lf 16040960235) (lf 16040960235)))) (node (node (node (lf 4630585349) (lf 7986667575) (lf 135252279214136) (lf 4630585349)) (node (lf 88253503491431971867082756) (lf 954870333587488792) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 35737953558553) (lf 963853888912998424) (lf 35737953558553) (lf 35737953558553)) (node (lf 121510330671253) (lf 1071953478740197424) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 5033271307) (lf 3293461) (lf 9002902910864219226148) (lf 5033271307)) (node (lf 101716168335497) (lf 900827139535339566) (lf 101716168335497) (lf 101716168335497)) (node (lf 1564735) (lf 7527046293573482151976) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 96766150443016) (lf 6241820749) (lf 6241820749))) (node (node (lf 46731190509587) (lf 3162439) (lf 8707908152260916215888) (lf 46731190509587)) (node (lf 34637904994343) (lf 92369446043676) (lf 34637904994343) (lf 34637904994343)) (node (lf 1630279) (lf 7896125303430559924288) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 8707601870102859120652) (lf 7852630117) (lf 7852630117))) (node (node (lf 1677910037) (lf 10469269532) (lf 1677910037) (lf 1677910037)) (node (lf 64325255864357) (lf 112162400469046) (lf 64325255864357) (lf 64325255864357)) (node (lf 44535388872717) (lf 882790749048438804) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676909) (lf 7231952420594004721684) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 13221798021) (lf 208914994790460) (lf 129756331606096) (lf 13221798021)) (node (lf 8412526037914533249156) (lf 963877533110681628) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 101717107974297) (lf 7822203199355556839452) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804653068487) (lf 1098986071620747332) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 9887797121270128132100) (lf 3195173) (lf 8707691956389057855526) (lf 9887797121270128132100)) (node (lf 8560118005452542083208) (lf 954870335466537012) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1564831) (lf 7896161319033439420456) (lf 1564831) (lf 1564831)) (node (lf 6376054863) (lf 6789149491433807593480) (lf 6376054863) (lf 6376054863))) (node (node (lf 99516339658901) (lf 3359067) (lf 99516339658901) (lf 99516339658901)) (node (lf 131403384971431) (lf 100066161770526) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535120453701) (lf 882790748243132424) (lf 44535120453701) (lf 44535120453701)) (node (lf 9003074085041038983332) (lf 1153051256375050252) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 101165338624136) (lf 12080930868) (lf 101165338624136) (lf 101165338624136)) (node (lf 134702591025317) (lf 13690847308) (lf 134702591025317) (lf 134702591025317)) (node (lf 8707854109071898132676) (lf 1071941933532561430) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17248936173) (lf 6493992586751244533782) (lf 17248936173) (lf 17248936173)))) (node (node (node (lf 13355786375) (lf 3162371) (lf 17181884534) (lf 13355786375)) (node (lf 6715398561535624495238) (lf 918841536971112478) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 516139) (lf 7527046288075924013086) (lf 516139) (lf 516139)) (node (lf 5839069209) (lf 1062977065811017832) (lf 5839069209) (lf 5839069209))) (node (node (lf 43432789794827) (lf 3178801) (lf 8560181059691454447664) (lf 43432789794827)) (node (lf 59926403964941) (lf 918844280247222307) (lf 59926403964941) (lf 59926403964941)) (node (lf 1153027620231151800) (lf 7822338316140471222316) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140752589668572) (lf 7305793433487435923464) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 30238650343447) (lf 3309929) (lf 30238650343447) (lf 30238650343447)) (node (lf 1369121227842879528) (lf 116559507521576) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 7047094345) (lf 828747552983023628) (lf 7047094345) (lf 7047094345)) (node (lf 16577847527) (lf 6493992582353198022670) (lf 16577847527) (lf 16577847527))) (node (node (lf 846763051944411276) (lf 1597518) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 65424767508519) (lf 7379409281792660979736) (lf 65424767508519) (lf 65424767508519)) (node (lf 100949364644900102929432590) (lf 16375832692) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17248886961) (lf 114360215797796) (lf 17248886961) (lf 17248886961))))) (node (node (node (node (lf 1335431) (lf 7852433461) (lf 127555160834096) (lf 1335431)) (node (lf 303139) (lf 819744752580083736) (lf 303139) (lf 303139)) (node (lf 7010591510958326464662) (lf 6715425574329711493144) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5704933445) (lf 1044926383417786406) (lf 5704933445) (lf 5704933445))) (node (node (lf 110511187370117) (lf 3178765) (lf 8560118002699601379364) (lf 110511187370117)) (node (lf 57728185999397) (lf 94568939372588) (lf 57728185999397) (lf 57728185999397)) (node (lf 4094074909) (lf 864777995108745246) (lf 4094074909) (lf 4094074909)) (node (lf 1810587) (lf 1152998479547695112) (lf 1810587) (lf 1810587))) (node (node (lf 3422740499) (lf 3350935) (lf 9003056044246666379320) (lf 3422740499)) (node (lf 130304812884133) (lf 94568200896536) (lf 130304812884133) (lf 130304812884133)) (node (lf 117111747322053) (lf 900818886755680308) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892515) (lf 1153003977374351372) (lf 1892515) (lf 1892515))) (node (node (lf 118208171532435) (lf 3441021) (lf 118208171532435) (lf 118208171532435)) (node (lf 16308936883) (lf 117659421818926) (lf 16308936883) (lf 16308936883)) (node (lf 1663051) (lf 1044920335231418382) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 96766955749396) (lf 15772246187) (lf 15772246187)))) (node (node (node (lf 2483200005) (lf 16577781943) (lf 127556503011396) (lf 2483200005)) (node (lf 88255274414894044026257412) (lf 756690503801831452) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 35737953542185) (lf 6641539521041959993372) (lf 35737953542185) (lf 35737953542185)) (node (lf 1098999269653364884) (lf 891813891691561016) (lf 1098999269653364884) (lf 1098999269653364884))) (node (node (lf 11476787339) (lf 3375389) (lf 8781695104366632828964) (lf 11476787339)) (node (lf 97318121808009) (lf 107214061289518) (lf 97318121808009) (lf 97318121808009)) (node (lf 4228309039) (lf 783718699374067752) (lf 4228309039) (lf 4228309039)) (node (lf 6241755165) (lf 114358336749576) (lf 6241755165) (lf 6241755165))) (node (node (lf 29139004465157) (lf 3293511) (lf 1153055660595642472) (lf 29139004465157)) (node (lf 34637770711055) (lf 100066027552796) (lf 34637770711055) (lf 34637770711055)) (node (lf 98530627489893313900199942) (lf 7822338331533634011208) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7852564517) (lf 7305658327697637818380) (lf 7852564517) (lf 7852564517))) (node (node (lf 1677893641) (lf 10940039198) (lf 1677893641) (lf 1677893641)) (node (lf 93091568025198314593337364) (lf 123157516910646) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 100344237589254090412032012) (lf 1071941933398343700) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 61029808201775) (lf 8560172037099036901396) (lf 61029808201775) (lf 61029808201775)))) (node (node (node (lf 1543577607) (lf 17249001711) (lf 129757942218856) (lf 1543577607)) (node (lf 30239724199943) (lf 878296495940796446) (lf 30239724199943) (lf 30239724199943)) (node (lf 106115288703145) (lf 7527172387765978988572) (lf 106115288703145) (lf 106115288703145)) (node (lf 1108007568553951382) (lf 1044943975603830854) (lf 1108007568553951382) (lf 1108007568553951382))) (node (node (lf 112711552835723) (lf 3162407) (lf 1153049059096592422) (lf 112711552835723)) (node (lf 3154485291) (lf 918834390481076278) (lf 3154485291) (lf 3154485291)) (node (lf 1441187619047702584) (lf 7527055302971760164908) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843423) (lf 6789194527430081380360) (lf 1843423) (lf 1843423))) (node (node (lf 117110136316053) (lf 3539291) (lf 117110136316053) (lf 117110136316053)) (node (lf 131403384938639) (lf 10603839518) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436416071) (lf 1062934733338279944) (lf 5436416071) (lf 5436416071)) (node (lf 7047274567) (lf 91268994875406) (lf 7047274567) (lf 7047274567))) (node (node (lf 221203) (lf 12885450816) (lf 221203) (lf 221203)) (node (lf 134702322458773) (lf 14227767374) (lf 134702322458773) (lf 134702322458773)) (node (lf 8707854107422429315212) (lf 11141341222) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040927441) (lf 8560027923010472411158) (lf 16040927441) (lf 16040927441)))) (node (node (node (lf 11208417415) (lf 3260675) (lf 7305658340891777351716) (lf 11208417415)) (node (lf 8486322024707295297670) (lf 954849988058832926) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1548467) (lf 6715398556030482104350) (lf 1548467) (lf 1548467)) (node (lf 6510256153) (lf 140753058881640) (lf 6510256153) (lf 6510256153))) (node (node (lf 43433863667727) (lf 3162419) (lf 9002947953457562779696) (lf 43433863667727)) (node (lf 59926672416781) (lf 954875276826345539) (lf 59926672416781) (lf 59926672416781)) (node (lf 565315) (lf 7379508373079091216430) (lf 565315) (lf 565315)) (node (lf 843877) (lf 1153029265873731592) (lf 843877) (lf 843877))) (node (node (lf 47830836371475) (lf 3309933) (lf 47830836371475) (lf 47830836371475)) (node (lf 11879702701) (lf 98967589650476) (lf 11879702701) (lf 11879702701)) (node (lf 114912455614661) (lf 1044920335097200652) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781927) (lf 8560027918612425900046) (lf 16577781927) (lf 16577781927))) (node (node (lf 8117414155484147122316) (lf 14362001443) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 93694038668630720082395158) (lf 7379454317788934766616) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53331750412361) (lf 747687708499165220) (lf 53331750412361) (lf 53331750412361)) (node (lf 1153052362330144944) (lf 134151425392676) (lf 1153052362330144944) (lf 1153052362330144944)))))) (node (node (node (node (node (lf 548869) (lf 7852679219) (lf 108862791794726) (lf 548869)) (node (lf 10551960982613777399830) (lf 15033172035) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 101717107957927) (lf 7084324427007554584600) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101206733) (lf 1044925283906158628) (lf 15101206733) (lf 15101206733))) (node (node (lf 40134926082057) (lf 3482023) (lf 9076545771971115532324) (lf 40134926082057)) (node (lf 57727112241189) (lf 878296496611885096) (lf 57727112241189) (lf 57727112241189)) (node (lf 1564827) (lf 7822203200455068467230) (lf 1564827) (lf 1564827)) (node (lf 794649) (lf 1108016360619688046) (lf 794649) (lf 794649))) (node (node (lf 96217938911371) (lf 3424565) (lf 1153051258790969392) (lf 96217938911371)) (node (lf 90673421238059478307651596) (lf 116553870327875) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1630403) (lf 7527172397661583638574) (lf 1630403) (lf 1630403)) (node (lf 843843) (lf 8707800026287440527368) (lf 843843) (lf 843843))) (node (node (lf 84023517546404981246148614) (lf 3342703) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12953460909) (lf 11543363628) (lf 12953460909) (lf 12953460909)) (node (lf 128106595147913) (lf 140747891376140) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257833) (lf 1153012773601722382) (lf 15638257833) (lf 15638257833)))) (node (node (node (lf 1335443) (lf 134706416615604) (lf 107764488110136) (lf 1335443)) (node (lf 1368227) (lf 900803493190197272) (lf 1368227) (lf 1368227)) (node (lf 9076653868811560468630) (lf 7822284261949826400280) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5704818709) (lf 140748629696550) (lf 5704818709) (lf 5704818709))) (node (node (lf 900812293645844612) (lf 3211535) (lf 1153022670682914852) (lf 900812293645844612)) (node (lf 57728185999369) (lf 954870334929666092) (lf 57728185999369) (lf 57728185999369)) (node (lf 12953559221) (lf 963857187447881758) (lf 12953559221) (lf 12953559221)) (node (lf 1728667) (lf 8707502788712033533960) (lf 1728667) (lf 1728667))) (node (node (lf 14161191059) (lf 3522881) (lf 8560181070686570725444) (lf 14161191059)) (node (lf 8707709976289488486540) (lf 109961363914776) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 125908377247941) (lf 8265096207105371308084) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990819) (lf 108861046964236) (lf 1990819) (lf 1990819))) (node (node (lf 7895918115861830975622) (lf 89620398759960) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339638579237) (lf 112162266251316) (lf 31339638579237) (lf 31339638579237)) (node (lf 13758980235) (lf 140747018035214) (lf 13758980235) (lf 13758980235)) (node (lf 59930564993069) (lf 135249863294996) (lf 59930564993069) (lf 59930564993069)))) (node (node (node (lf 11074084997) (lf 7986815033) (lf 114362497499206) (lf 11074084997)) (node (lf 125906229469349) (lf 878300893853155356) (lf 125906229469349) (lf 125906229469349)) (node (lf 3825639449) (lf 7822131141761518780444) (lf 3825639449) (lf 3825639449)) (node (lf 5839151175) (lf 1098979474550980664) (lf 5839151175) (lf 5839151175))) (node (node (lf 24740957888523) (lf 3359007) (lf 6789194543922755797030) (lf 24740957888523)) (node (lf 101716705222793) (lf 1008901984982138926) (lf 101716705222793) (lf 101716705222793)) (node (lf 12953575583) (lf 7379562412976084877352) (lf 12953575583) (lf 12953575583)) (node (lf 14832804045) (lf 6125057697579801018376) (lf 14832804045) (lf 14832804045))) (node (node (lf 86321931657363) (lf 3408207) (lf 86321931657363) (lf 86321931657363)) (node (lf 91277957943850287122169870) (lf 116558702215196) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 118210990497927) (lf 698136016694919176) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241445) (lf 8560172032700990390284) (lf 15638241445) (lf 15638241445))) (node (node (lf 101715094462601) (lf 11544059948) (lf 101715094462601) (lf 101715094462601)) (node (lf 99517816152213) (lf 117660629778496) (lf 99517816152213) (lf 99517816152213)) (node (lf 112713566560397) (lf 792718756635082774) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943791) (lf 96767089967126) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 4764852231) (lf 140753998954686) (lf 134156257230956) (lf 4764852231)) (node (lf 88859811120685952352403462) (lf 819744752982736926) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 864792845495992472) (lf 7084306415907579953182) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 5839167561) (lf 140750777180230) (lf 5839167561) (lf 5839167561))) (node (node (lf 774704907278172292) (lf 3326247) (lf 1153022671488221232) (lf 774704907278172292)) (node (lf 11745452171) (lf 900825489529700416) (lf 11745452171) (lf 11745452171)) (node (lf 141300197744825) (lf 819749695416352812) (lf 141300197744825) (lf 141300197744825)) (node (lf 1843297) (lf 8707655911099364409352) (lf 1843297) (lf 1843297))) (node (node (lf 6641530511650192507012) (lf 3514795) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8781505959783715618958) (lf 95668786282536) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 57729259986953) (lf 698136016963354636) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798663) (lf 114358739402766) (lf 7986798663) (lf 7986798663))) (node (node (lf 1269899) (lf 13423370312) (lf 1269899) (lf 1269899)) (node (lf 9002857884217955877012) (lf 123159664394326) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 43435743043599) (lf 13154607172) (lf 43435743043599) (lf 43435743043599)) (node (lf 17248919785) (lf 1153018271696814102) (lf 17248919785) (lf 17248919785))))) (node (node (node (node (lf 1106053) (lf 16577880243) (lf 134151559610406) (lf 1106053)) (node (lf 122606218043535) (lf 734173610880778264) (lf 122606218043535) (lf 122606218043535)) (node (lf 135802505339063) (lf 7895981166252251250712) (lf 135802505339063) (lf 135802505339063)) (node (lf 5839167571) (lf 1107975678689460260) (lf 5839167571) (lf 5839167571))) (node (node (lf 79791760605869319544422404) (lf 3211529) (lf 7305703376888051138596) (lf 79791760605869319544422404)) (node (lf 31338833174537) (lf 783720904101576748) (lf 31338833174537) (lf 31338833174537)) (node (lf 855787295240175770) (lf 810734799580200990) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 761931) (lf 5460866824533992112136) (lf 761931) (lf 761931))) (node (node (lf 95667109314694) (lf 3522871) (lf 7305793459875714990136) (lf 95667109314694)) (node (lf 95119232770189) (lf 963886874261880899) (lf 95119232770189) (lf 95119232770189)) (node (lf 46734412161093) (lf 963865983540903982) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925349) (lf 9003074032256896827400) (lf 1925349) (lf 1925349))) (node (node (lf 87421443301511) (lf 3424633) (lf 87421443301511) (lf 87421443301511)) (node (lf 3691421747) (lf 98967723868206) (lf 3691421747) (lf 3691421747)) (node (lf 128107132035209) (lf 738675560569667598) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638012073) (lf 1153035863346249742) (lf 15638012073) (lf 15638012073)))) (node (node (node (lf 872488965) (lf 134705476960436) (lf 129754720993336) (lf 872488965)) (node (lf 29140078370853) (lf 107212584894488) (lf 29140078370853) (lf 29140078370853)) (node (lf 31339772813337) (lf 918817892102406168) (lf 31339772813337) (lf 31339772813337)) (node (lf 134704470319301) (lf 936845489918836784) (lf 134704470319301) (lf 134704470319301))) (node (node (lf 1138699) (lf 3178773) (lf 9076680879959936892964) (lf 1138699)) (node (lf 101716705222823) (lf 810743601377476654) (lf 101716705222823) (lf 101716705222823)) (node (lf 12685058205) (lf 6715389554328785485864) (lf 12685058205) (lf 12685058205)) (node (lf 6510321741) (lf 8707538817509052563464) (lf 6510321741) (lf 6510321741))) (node (node (lf 1220629) (lf 3227973) (lf 1153049061109858372) (lf 1220629)) (node (lf 26941189349415) (lf 117657945423896) (lf 26941189349415) (lf 26941189349415)) (node (lf 8412634141899923931268) (lf 900825483825446976) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852597349) (lf 17181016076) (lf 7852597349) (lf 7852597349))) (node (node (lf 7896026205551422750854) (lf 10939990040) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 64324987412501) (lf 123157382692916) (lf 64324987412501) (lf 64324987412501)) (node (lf 44535388921925) (lf 747682760227078164) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906726061) (lf 7305649324896429572116) (lf 15906726061) (lf 15906726061)))) (node (node (node (lf 13221601413) (lf 958521) (lf 135253218738246) (lf 13221601413)) (node (lf 6641602578041397330052) (lf 900827138327379996) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 3825541145) (lf 7527046286976412385308) (lf 3825541145) (lf 3825541145)) (node (lf 65426780905495) (lf 1044942876092203076) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 42334217805837) (lf 3490079) (lf 1153018272770555942) (lf 42334217805837)) (node (lf 6789194545579406164104) (lf 918833285130903604) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1564855) (lf 7896107275837910876200) (lf 1564855) (lf 1564855)) (node (lf 6510338135) (lf 9002749773083725561864) (lf 6510338135) (lf 6510338135))) (node (node (lf 117108525670547) (lf 3244369) (lf 117108525670547) (lf 117108525670547)) (node (lf 131403519221927) (lf 94568603549726) (lf 131403519221927) (lf 131403519221927)) (node (lf 8486466154191170060422) (lf 747682759421771784) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443547845) (lf 8707908114877520871436) (lf 16443547845) (lf 16443547845))) (node (node (lf 101165338640532) (lf 11677491246) (lf 101165338640532) (lf 101165338640532)) (node (lf 103916265447573) (lf 116561655005256) (lf 103916265447573) (lf 103916265447573)) (node (lf 130306155323533) (lf 936833944711200790) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943791) (lf 135249997512726) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 9597689991) (lf 2105537) (lf 17181818990) (lf 9597689991)) (node (lf 127004935774343) (lf 900806791725080606) (lf 127004935774343) (lf 127004935774343)) (node (lf 516157) (lf 6715389548831227346974) (lf 516157) (lf 516157)) (node (lf 794711) (lf 1098992668690514000) (lf 794711) (lf 794711))) (node (node (lf 7527046286980775231620) (lf 3359023) (lf 9002893910262034235440) (lf 7527046286980775231620)) (node (lf 26941055131685) (lf 954868679756505152) (lf 26941055131685) (lf 26941055131685)) (node (lf 141300197695665) (lf 7527172396562072010796) (lf 141300197695665) (lf 141300197695665)) (node (lf 141302345474257) (lf 8560117987306438590472) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 7822230220957683957892) (lf 3309923) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737416622121) (lf 109962437656616) (lf 35737416622121) (lf 35737416622121)) (node (lf 7047028805) (lf 738675560435449868) (lf 7047028805) (lf 7047028805)) (node (lf 16577798375) (lf 135249460641806) (lf 16577798375) (lf 16577798375))) (node (node (lf 10478164998020038606860) (lf 13691805772) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 31339772796951) (lf 7895909108658213191704) (lf 31339772796951) (lf 31339772796951)) (node (lf 100948774286038799349235726) (lf 15838961772) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 17248919729) (lf 101166076067876) (lf 17248919729) (lf 17248919729))))) (node (node (node (node (lf 1597573) (lf 958565) (lf 107763951239216) (lf 1597573)) (node (lf 999903581552459918) (lf 783715955561054232) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 135801968418983) (lf 7527055291976643887128) (lf 135801968418983) (lf 135801968418983)) (node (lf 14295916691) (lf 882796796832153638) (lf 14295916691) (lf 14295916691))) (node (node (lf 110511187370119) (lf 3326217) (lf 9076590807967389319204) (lf 110511187370119)) (node (lf 26940786647049) (lf 819749701120606252) (lf 26940786647049) (lf 26940786647049)) (node (lf 4362575901) (lf 8264961087021922041886) (lf 4362575901) (lf 4362575901)) (node (lf 1827037) (lf 8559919828922833928200) (lf 1827037) (lf 1827037))) (node (node (lf 1204243) (lf 3473723) (lf 9002902921859335503928) (lf 1204243)) (node (lf 130304007577765) (lf 85772107743256) (lf 130304007577765) (lf 130304007577765)) (node (lf 97926681079912863791333380) (lf 7527136372163099492404) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925351) (lf 1152999579327774732) (lf 1925351) (lf 1925351))) (node (node (lf 118207768879239) (lf 3375485) (lf 118207768879239) (lf 118207768879239)) (node (lf 92487031301390908245950482) (lf 112161863598126) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1044945627757707400) (lf 882790748645785614) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906726091) (lf 82473304375316) (lf 15906726091) (lf 15906726091)))) (node (node (node (lf 1409392645) (lf 16577880279) (lf 17181376568) (lf 1409392645)) (node (lf 88255274414894044227608610) (lf 963859940656201752) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4362543159) (lf 7896161310237346398232) (lf 4362543159) (lf 4362543159)) (node (lf 134704470204565) (lf 1107982275759226928) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 80396297311661228071944203) (lf 3162391) (lf 9076689887159191650340) (lf 80396297311661228071944203)) (node (lf 128105521160359) (lf 918829986595848227) (lf 128105521160359) (lf 128105521160359)) (node (lf 4362592311) (lf 774711500119310376) (lf 4362592311) (lf 4362592311)) (node (lf 761941) (lf 101164197019656) (lf 761941) (lf 761941))) (node (node (lf 29139004497941) (lf 3211591) (lf 8781713156148537688168) (lf 29139004497941)) (node (lf 26941189316623) (lf 94568469331996) (lf 26941189316623) (lf 26941189316623)) (node (lf 47834058006599) (lf 954868679756595264) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315693637) (lf 9002749775282748817420) (lf 7315693637) (lf 7315693637))) (node (node (lf 31337759301641) (lf 10940022812) (lf 31337759301641) (lf 31337759301641)) (node (lf 64325255864341) (lf 12214452278) (lf 64325255864341) (lf 64325255864341)) (node (lf 59928820162573) (lf 891797948303196180) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906480301) (lf 7305739396888977145876) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 7231862348606289805445) (lf 208914994659388) (lf 130855843250256) (lf 7231862348606289805445)) (node (lf 8412526040113556504708) (lf 1008895937198424092) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115288719529) (lf 7379562406379015110684) (lf 106115288719529) (lf 106115288719529)) (node (lf 135804116066455) (lf 1107993270875504708) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 9887797121271134789636) (lf 3227941) (lf 1153022670817132582) (lf 9887797121271134789636)) (node (lf 8560118009301034123400) (lf 963869287243235380) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1581121) (lf 6715398563727063498796) (lf 1581121) (lf 1581121)) (node (lf 6376054815) (lf 8560036922513145774088) (lf 6376054815) (lf 6376054815))) (node (node (lf 117108525703317) (lf 3391835) (lf 117108525703317) (lf 117108525703317)) (node (lf 131403384971407) (lf 105563719991326) (lf 131403384971407) (lf 131403384971407)) (node (lf 4899528773) (lf 891797947497889800) (lf 4899528773) (lf 4899528773)) (node (lf 1892455) (lf 6051198666989325418510) (lf 1892455) (lf 1892455))) (node (node (lf 1269787) (lf 13087703092) (lf 1269787) (lf 1269787)) (node (lf 134702591025301) (lf 116561923440716) (lf 134702591025301) (lf 134702591025301)) (node (lf 8117504253868195217548) (lf 1098963531296833558) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040960209) (lf 6789140491931134230550) (lf 16040960209) (lf 16040960209)))) (node (node (node (lf 10134610055) (lf 3187075) (lf 6494001601647080685604) (lf 10134610055)) (node (lf 8486322024707362447522) (lf 86866653634590) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 417835) (lf 774706002561171486) (lf 417835) (lf 417835)) (node (lf 712729) (lf 1071984265065775208) (lf 712729) (lf 712729))) (node (node (lf 43433863536651) (lf 3211569) (lf 1153030368069730352) (lf 43433863536651)) (node (lf 33538393350181) (lf 918844288233209928) (lf 33538393350181) (lf 33538393350181)) (node (lf 1153027620231151792) (lf 7896125292435443646508) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1153045214564942032) (lf 7674728314962298044424) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 47830836387863) (lf 3342697) (lf 47830836387863) (lf 47830836387863)) (node (lf 1369129474381430828) (lf 117659019165736) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 5436416009) (lf 882790748511567884) (lf 5436416009) (lf 5436416009)) (node (lf 16040911047) (lf 6789140487533087719438) (lf 16040911047) (lf 16040911047))) (node (node (lf 990878240020267148) (lf 14228414548) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 30239992635415) (lf 7526983234382605828120) (lf 30239992635415) (lf 30239992635415)) (node (lf 1712209) (lf 16509747227) (lf 1712209) (lf 1712209)) (node (lf 15638077617) (lf 127554355527716) (lf 15638077617) (lf 15638077617))))) (node (node (node (node (lf 1597575) (lf 7852433461) (lf 129754184122416) (lf 1597575)) (node (lf 319523) (lf 819738699561877528) (lf 319523) (lf 319523)) (node (lf 9076653869361651925158) (lf 7084360455804573614104) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5704933397) (lf 1062940781927301158) (lf 5704933397) (lf 5704933397))) (node (node (lf 110512261111941) (lf 3195149) (lf 8707691955289546227748) (lf 110512261111941)) (node (lf 57727112224777) (lf 94563235029036) (lf 57727112224777) (lf 57727112224777)) (node (lf 499765) (lf 7822320294045380313118) (lf 499765) (lf 499765)) (node (lf 1827027) (lf 78074452492296) (lf 1827027) (lf 1827027))) (node (node (lf 5570224147) (lf 3375425) (lf 9076843020541638803512) (lf 5570224147)) (node (lf 130303739076749) (lf 95667712540696) (lf 130303739076749) (lf 130303739076749)) (node (lf 125907840344261) (lf 7822320306140008218676) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990891) (lf 90169349013516) (lf 1990891) (lf 1990891))) (node (node (lf 100615985488007) (lf 3473789) (lf 100615985488007) (lf 100615985488007)) (node (lf 12282388627) (lf 123156980039726) (lf 12282388627) (lf 12282388627)) (node (lf 5302231115) (lf 1062934733740933134) (lf 5302231115) (lf 5302231115)) (node (lf 1071986469458493610) (lf 101165002326036) (lf 1071986469458493610) (lf 1071986469458493610)))) (node (node (node (lf 4630683653) (lf 16577650871) (lf 129755526299716) (lf 4630683653)) (node (lf 99517413531813) (lf 774708756574732316) (lf 99517413531813) (lf 99517413531813)) (node (lf 35737953542169) (lf 6715326497336932417564) (lf 35737953542169) (lf 35737953542169)) (node (lf 1098995421161226388) (lf 936849887965347896) (lf 1098995421161226388) (lf 1098995421161226388))) (node (node (lf 13624270987) (lf 3391773) (lf 9076843009546522525732) (lf 13624270987)) (node (lf 128104984289445) (lf 954858784151683107) (lf 128104984289445) (lf 128104984289445)) (node (lf 4228309023) (lf 7527082322370501181480) (lf 4228309023) (lf 4228309023)) (node (lf 761885) (lf 127552476479496) (lf 761885) (lf 761885))) (node (node (lf 46732801187861) (lf 3342663) (lf 1153056760107286632) (lf 46732801187861)) (node (lf 61027123585063) (lf 105563585773596) (lf 61027123585063) (lf 61027123585063)) (node (lf 98531217785703672605851654) (lf 963880277192065096) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6778560549) (lf 8707610877302113878028) (lf 6778560549) (lf 6778560549))) (node (node (lf 3825410069) (lf 10603749406) (lf 3825410069) (lf 3825410069)) (node (lf 93091568025198314593222676) (lf 109964048269376) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 100344827939109294114947084) (lf 140747891441684) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1648378493627318318) (lf 8560181044298291658772) (lf 1648378493627318318) (lf 1648378493627318318)))) (node (node (node (lf 2617319431) (lf 17249001663) (lf 130857453863016) (lf 2617319431)) (node (lf 56628540203047) (lf 783715955963707422) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115288703129) (lf 918820091125661724) (lf 106115288703129) (lf 106115288703129)) (node (lf 1108003719927611542) (lf 1062958374113345606) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 95118293049477) (lf 3211559) (lf 1153052357631524902) (lf 95118293049477)) (node (lf 90068884478223274941366282) (lf 918834384642531382) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1441187619047702576) (lf 783720898397323308) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101321375) (lf 7231916385199915925512) (lf 15101321375) (lf 15101321375))) (node (node (lf 99516339626117) (lf 3318163) (lf 99516339626117) (lf 99516339626117)) (node (lf 7010555477762724118670) (lf 116558836432926) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 57729796874311) (lf 1071941932593037320) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274535) (lf 96766553096206) (lf 7047274535) (lf 7047274535))) (node (node (lf 221195) (lf 13087801408) (lf 221195) (lf 221195)) (node (lf 6936804533563976614036) (lf 14362001486) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8707854109071898083468) (lf 11812429872) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040927409) (lf 8781388851895389683734) (lf 16040927409) (lf 16040927409)))) (node (node (node (lf 13355901063) (lf 3293443) (lf 8560036937906308562980) (lf 13355901063)) (node (lf 1384489) (lf 954870333990141982) (lf 1384489) (lf 1384489)) (node (lf 1548459) (lf 7084333437505344225310) (lf 1548459) (lf 1548459)) (node (lf 696393) (lf 1071986464089030764) (lf 696393) (lf 696393))) (node (node (lf 9961448981879698046982) (lf 3195187) (lf 1153035865627951152) (lf 9961448981879698046982)) (node (lf 59927477723173) (lf 954875284275494988) (lf 59927477723173) (lf 59927477723173)) (node (lf 581699) (lf 7379517380278345973806) (lf 581699) (lf 581699)) (node (lf 876645) (lf 7674737322161552801800) (lf 876645) (lf 876645))) (node (node (lf 47832446984211) (lf 3162479) (lf 47832446984211) (lf 47832446984211)) (node (lf 11879702697) (lf 100067101294636) (lf 11879702697) (lf 11879702697)) (node (lf 128106595147973) (lf 1062934733606715404) (lf 128106595147973) (lf 128106595147973)) (node (lf 15503777959) (lf 8781388847497343172622) (lf 15503777959) (lf 15503777959))) (node (node (lf 1302559) (lf 14362001475) (lf 1302559) (lf 1302559)) (node (lf 93696104730989123407855654) (lf 7895963151853741735960) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53331750395977) (lf 792723704772952100) (lf 53331750395977) (lf 53331750395977)) (node (lf 1071986469257216176) (lf 135250937036836) (lf 1071986469257216176) (lf 1071986469257216176)))))) (node (node (node (node (node (lf 90119) (lf 13651122103080490516530) (lf 114360350015526) (lf 90119)) (node (lf 10551960982613777399822) (lf 15033983072) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 135802102669491) (lf 7527046284777389129752) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101206729) (lf 1062939682415673380) (lf 15101206729) (lf 15101206729))) (node (node (lf 9740061028098481635332) (lf 3514795) (lf 1153012775078117412) (lf 9740061028098481635332)) (node (lf 31339370061863) (lf 810740302842593320) (lf 31339370061863) (lf 31339370061863)) (node (lf 1466539) (lf 7895990176750040891422) (lf 1466539) (lf 1466539)) (node (lf 598041) (lf 140753461534830) (lf 598041) (lf 598041))) (node (node (lf 96217938911367) (lf 3359031) (lf 1153052358302613552) (lf 96217938911367)) (node (lf 90673421238057828838834188) (lf 117658683621454) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1663171) (lf 918829986730311726) (lf 1663171) (lf 1663171)) (node (lf 843811) (lf 8707908112678497615880) (lf 843811) (lf 843811))) (node (node (lf 87421443301523) (lf 3482023) (lf 87421443301523) (lf 87421443301523)) (node (lf 12953460905) (lf 116559775957036) (lf 12953460905) (lf 12953460905)) (node (lf 128107132035269) (lf 698139315632504846) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241481) (lf 7674638246268285353998) (lf 15638241481) (lf 15638241481)))) (node (node (node (lf 1597587) (lf 134706416484532) (lf 108863999754296) (lf 1597587)) (node (lf 1400995) (lf 918817891968114712) (lf 1400995) (lf 1400995)) (node (lf 1515577) (lf 900803493592891416) (lf 1515577) (lf 1515577)) (node (lf 7852433429) (lf 828759098861748272) (lf 7852433429) (lf 7852433429))) (node (node (lf 7379454317793297612932) (lf 3244303) (lf 7305793448880598712356) (lf 7379454317793297612932)) (node (lf 101716168335525) (lf 963864884029186092) (lf 101716168335525) (lf 101716168335525)) (node (lf 12953559213) (lf 7896161313535881281566) (lf 12953559213) (lf 12953559213)) (node (lf 1663131) (lf 81372987424776) (lf 1663131) (lf 1663131))) (node (node (lf 12013723795) (lf 3547567) (lf 1153030369411907652) (lf 12013723795)) (node (lf 8707709974640019669132) (lf 112160387203096) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 117111747289221) (lf 7527136373262611120182) (lf 117111747289221) (lf 117111747289221)) (node (lf 8929278100447367282850) (lf 129751768203276) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7896026205551489900690) (lf 89620801413150) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 31339638579221) (lf 12080234548) (lf 31339638579221) (lf 31339638579221)) (node (lf 15772246155) (lf 140747891392526) (lf 15772246155) (lf 15772246155)) (node (lf 7315497005) (lf 17181081620) (lf 7315497005) (lf 7315497005)))) (node (node (node (lf 13221568645) (lf 974905) (lf 127556637229126) (lf 13221568645)) (node (lf 99517413499013) (lf 878301993364799516) (lf 99517413499013) (lf 99517413499013)) (node (lf 35737953443865) (lf 7895918118056491204636) (lf 35737953443865) (lf 35737953443865)) (node (lf 7986667591) (lf 140749837656120) (lf 7986667591) (lf 7986667591))) (node (node (lf 42333143932939) (lf 3408159) (lf 7674638259462424887334) (lf 42333143932939)) (node (lf 128105521225897) (lf 819754099167117364) (lf 128105521225897) (lf 128105521225897)) (node (lf 1581247) (lf 8265006128515753967656) (lf 1581247) (lf 1581247)) (node (lf 14832803997) (lf 6789140484234552836104) (lf 14832803997) (lf 14832803997))) (node (node (lf 99516071190675) (lf 3457359) (lf 99516071190675) (lf 99516071190675)) (node (lf 97318524510375) (lf 117658213859356) (lf 97318524510375) (lf 97318524510375)) (node (lf 1035945575462789314) (lf 698139315229851656) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443613413) (lf 8707745985290935238668) (lf 16443613413) (lf 16443613413))) (node (node (lf 101715094446217) (lf 11543273516) (lf 101715094446217) (lf 101715094446217)) (node (lf 134702322573477) (lf 123158187999296) (lf 134702322573477) (lf 134702322573477)) (node (lf 130305886871693) (lf 828747553654112278) (lf 130305886871693) (lf 130305886871693)) (node (lf 1958119) (lf 108861718052886) (lf 1958119) (lf 1958119)))) (node (node (node (lf 2617434119) (lf 140753462083774) (lf 135255768875116) (lf 2617434119)) (node (lf 100617059377319) (lf 819741998096760862) (lf 100617059377319) (lf 100617059377319)) (node (lf 833265998702641304) (lf 7379454321087469649950) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 712789) (lf 1044949473161969744) (lf 712789) (lf 712789))) (node (node (lf 918820095354028164) (lf 3195179) (lf 7305793455477668479024) (lf 918820095354028164)) (node (lf 15772016811) (lf 900825483422752832) (lf 15772016811) (lf 15772016811)) (node (lf 141300197744817) (lf 7527136367765052981292) (lf 141300197744817) (lf 141300197744817)) (node (lf 6510338129) (lf 8781442887394336833544) (lf 6510338129) (lf 6510338129))) (node (node (lf 7822122132367603810436) (lf 3539297) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1450033) (lf 98967321215016) (lf 1450033) (lf 1450033)) (node (lf 5436416069) (lf 698139315498287116) (lf 5436416069) (lf 5436416069)) (node (lf 7986798631) (lf 127552879132686) (lf 7986798631) (lf 7986798631))) (node (node (lf 1286173) (lf 13690830883) (lf 1286173) (lf 1286173)) (node (lf 9002857885867424645268) (lf 6346382606463792283672) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52232104501263) (lf 13288824902) (lf 52232104501263) (lf 52232104501263)) (node (lf 15906709713) (lf 8707908120375079010326) (lf 15906709713) (lf 15906709713))))) (node (node (node (node (lf 1138821) (lf 1108019665060905138) (lf 135251071254566) (lf 1138821)) (node (lf 855771350710796430) (lf 711652308504789016) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 101717107859607) (lf 6641611576436974796824) (lf 101717107859607) (lf 101717107859607)) (node (lf 5704933395) (lf 140748495478820) (lf 5704933395) (lf 5704933395))) (node (node (lf 9740205152083657170950) (lf 3227913) (lf 8560081973902582349860) (lf 9740205152083657170950)) (node (lf 57728185999399) (lf 878297596391964716) (lf 57728185999399) (lf 57728185999399)) (node (lf 1548349) (lf 7084369466302363254814) (lf 1548349) (lf 1548349)) (node (lf 761883) (lf 6493884492663606050824) (lf 761883) (lf 761883))) (node (node (lf 95668115988618) (lf 3359035) (lf 9002893914660080746552) (lf 95668115988618)) (node (lf 130303739125925) (lf 963886881576763476) (lf 130303739125925) (lf 130303739125925)) (node (lf 55531042086981) (lf 7896161322331974303790) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990885) (lf 78074720927756) (lf 1990885) (lf 1990885))) (node (node (lf 100615985504407) (lf 3449251) (lf 100615985504407) (lf 100615985504407)) (node (lf 3557187603) (lf 100067235512366) (lf 3557187603) (lf 3557187603)) (node (lf 1044949476249747652) (lf 747682759824424974) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1049465172316979368) (lf 8707908115977032499214) (lf 1049465172316979368) (lf 1049465172316979368)))) (node (node (node (lf 1409359877) (lf 2023543) (lf 130854232637496) (lf 1409359877)) (node (lf 29140078338053) (lf 954852741401444376) (lf 29140078338053) (lf 29140078338053)) (node (lf 3825655861) (lf 7896125281440327368728) (lf 3825655861) (lf 3825655861)) (node (lf 117112149942421) (lf 1044931880975925296) (lf 117112149942421) (lf 117112149942421))) (node (node (lf 1006739467) (lf 3195157) (lf 8560181053094384680996) (lf 1006739467)) (node (lf 97318121824393) (lf 819750800632234030) (lf 97318121824393) (lf 97318121824393)) (node (lf 12684992669) (lf 7084324435803647606824) (lf 12684992669) (lf 12684992669)) (node (lf 794717) (lf 90169080578056) (lf 794717) (lf 794717))) (node (node (lf 15944596496403) (lf 3293509) (lf 1153055658179723332) (lf 15944596496403)) (node (lf 26941189349391) (lf 123155503644696) (lf 26941189349391) (lf 26941189349391)) (node (lf 8412670170696942895236) (lf 8265042170506912530496) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258181) (lf 6789140486433576091660) (lf 7047258181) (lf 7047258181))) (node (node (lf 1253401) (lf 10201096216) (lf 1253401) (lf 1253401)) (node (lf 33538930286629) (lf 105565330604086) (lf 33538930286629) (lf 33538930286629)) (node (lf 42336231399437) (lf 792718756500865044) (lf 42336231399437) (lf 42336231399437)) (node (lf 130307900154029) (lf 8560027921910960783380) (lf 130307900154029) (lf 130307900154029)))) (node (node (node (lf 11074183301) (lf 860217) (lf 17181491270) (lf 11074183301)) (node (lf 8412526040113757855906) (lf 954852741669879836) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115288719541) (lf 774704903049543708) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804116164807) (lf 1062957274601717828) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 9887652997285959254020) (lf 3522847) (lf 7674674288259443916838) (lf 9887652997285959254020)) (node (lf 8560118009301034123428) (lf 954862087988478004) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12819226783) (lf 8265042157312772997160) (lf 12819226783) (lf 12819226783)) (node (lf 6510338127) (lf 1153011673687425032) (lf 6510338127) (lf 6510338127))) (node (node (lf 117110136283283) (lf 3211609) (lf 117110136283283) (lf 117110136283283)) (node (lf 131403519221903) (lf 95668115193886) (lf 131403519221903) (lf 131403519221903)) (node (lf 1035945575395639430) (lf 792718755695558664) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443547813) (lf 9003056020057410568204) (lf 16443547813) (lf 16443547813))) (node (node (lf 828746454143238280) (lf 13087653934) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 134702859493557) (lf 117661166649416) (lf 134702859493557) (lf 134702859493557)) (node (lf 121509793800333) (lf 1044920335768289302) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911023) (lf 17181098006) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 10134560903) (lf 17248821441) (lf 135256305746036) (lf 10134560903)) (node (lf 100617059360903) (lf 918821190502735902) (lf 100617059360903) (lf 100617059360903)) (node (lf 499763) (lf 7084324430306089467934) (lf 499763) (lf 499763)) (node (lf 6510272537) (lf 1107999867945271376) (lf 6510272537) (lf 6510272537))) (node (node (lf 918828892453707908) (lf 3457327) (lf 1153029268558086192) (lf 918828892453707908)) (node (lf 59926672416811) (lf 963875884313002048) (lf 59926672416811) (lf 59926672416811)) (node (lf 869299194305118384) (lf 900814488709169196) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1153045214564942032) (lf 8707691939896383438856) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 7822230220957885309060) (lf 3178857) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35737416605737) (lf 112161460944936) (lf 35737416605737) (lf 35737416605737)) (node (lf 4899512329) (lf 747682759690207244) (lf 4899512329) (lf 4899512329)) (node (lf 15638257863) (lf 17181032462) (lf 15638257863) (lf 15638257863))) (node (node (lf 85837127663780156267462668) (lf 1335374) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 34638441930791) (lf 6346391613663047041048) (lf 34638441930791) (lf 34638441930791)) (node (lf 100949364581849158054887438) (lf 15973179502) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 15906513073) (lf 107763145932836) (lf 15906513073) (lf 15906513073))))) (node (node (node (node (lf 1138823) (lf 958549) (lf 108863462883376) (lf 1138823)) (node (lf 8191210140077751713934) (lf 810737553325326360) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 135802505322663) (lf 783709903281045528) (lf 135802505322663) (lf 135802505322663)) (node (lf 14430134419) (lf 891803996086911014) (lf 14430134419) (lf 14430134419))) (node (node (lf 110512261111943) (lf 3391755) (lf 1153018272636338212) (lf 110512261111943)) (node (lf 57727649128485) (lf 918828892922937388) (lf 57727649128485) (lf 57727649128485)) (node (lf 532541) (lf 7379562407478526738462) (lf 532541) (lf 532541)) (node (lf 1810643) (lf 8707493781512778776584) (lf 1810643) (lf 1810643))) (node (node (lf 1543675923) (lf 3506491) (lf 8560226100085774745656) (lf 1543675923)) (node (lf 103915728511117) (lf 86871619387416) (lf 103915728511117) (lf 103915728511117)) (node (lf 97926681115941660810297348) (lf 8265006135112823734324) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990887) (lf 6051198665889813790732) (lf 1990887) (lf 1990887))) (node (node (lf 118209782161559) (lf 3391869) (lf 118209782161559) (lf 118209782161559)) (node (lf 12282405043) (lf 11677581358) (lf 12282405043) (lf 12282405043)) (node (lf 1044949476249747592) (lf 891797947900542990) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040943819) (lf 90169885884436) (lf 16040943819) (lf 16040943819)))) (node (node (node (lf 2483134469) (lf 16577880247) (lf 108864805060676) (lf 2483134469)) (node (lf 88255274378863047984037892) (lf 963853888912908312) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 3825655849) (lf 8265105198911463276568) (lf 3825655849) (lf 3825655849)) (node (lf 1098999269653364932) (lf 140749300785200) (lf 1098999269653364932) (lf 1098999269653364932))) (node (node (lf 9597722763) (lf 3211543) (lf 1153030367264423972) (lf 9597722763)) (node (lf 128104447402121) (lf 918829992434565166) (lf 128104447402121) (lf 128104447402121)) (node (lf 4362592303) (lf 7895981175048344272936) (lf 4362592303) (lf 4362592303)) (node (lf 6241820701) (lf 107761266884616) (lf 6241820701) (lf 6241820701))) (node (node (lf 46731190542357) (lf 3227975) (lf 9003074085033454960744) (lf 46731190542357)) (node (lf 61026184060967) (lf 95667980976156) (lf 61026184060967) (lf 61026184060967)) (node (lf 56630687948871) (lf 8265096213702441074752) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315693605) (lf 9076536751577721241612) (lf 7315693605) (lf 7315693605))) (node (node (lf 1677910025) (lf 10469531676) (lf 1677910025) (lf 1677910025)) (node (lf 64324987297813) (lf 116560447045686) (lf 64324987297813) (lf 64324987297813)) (node (lf 59928551661581) (lf 936833944576983060) (lf 59928551661581) (lf 59928551661581)) (node (lf 1067481769849749676) (lf 8560117993903508357140) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 1105927) (lf 208914457788476) (lf 135253889826896) (lf 1105927)) (node (lf 1368103) (lf 774708756708950046) (lf 1368103) (lf 1368103)) (node (lf 106115288719513) (lf 864776895597117468) (lf 106115288719513) (lf 106115288719513)) (node (lf 1108007568553951430) (lf 140750642962500) (lf 1108007568553951430) (lf 1108007568553951430))) (node (node (lf 95118293049483) (lf 3309861) (lf 8560226090190170095654) (lf 95118293049483)) (node (lf 8560118009301034107016) (lf 1008905283517022260) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 11806208975238779568176) (lf 7084333445201925619756) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6375989279) (lf 8707610875103090622472) (lf 6375989279) (lf 6375989279))) (node (node (lf 99516071190661) (lf 3473755) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015105872015) (lf 109961766567966) (lf 105015105872015) (lf 105015105872015)) (node (lf 57729259987013) (lf 936833943771676680) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449944167) (lf 6051207674188580175886) (lf 7449944167) (lf 7449944167))) (node (node (lf 237595) (lf 12215148598) (lf 237595) (lf 237595)) (node (lf 134702859460773) (lf 117661435084876) (lf 134702859460773) (lf 134702859460773)) (node (lf 8707800064226900869260) (lf 140747891458070) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040960177) (lf 7231862349700968775702) (lf 16040960177) (lf 16040960177)))) (node (node (node (lf 11208351879) (lf 3195139) (lf 6789149506826970382372) (lf 11208351879)) (node (lf 8486285992611741450374) (lf 107212987547678) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11584834534455200006170) (lf 7822194193255813709854) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6510256201) (lf 1099005862830047336) (lf 6510256201) (lf 6510256201))) (node (node (lf 25840603750407) (lf 3244337) (lf 8707800048277673082928) (lf 25840603750407)) (node (lf 26941055082509) (lf 112155421147171) (lf 26941055082509) (lf 26941055082509)) (node (lf 1153027620231119024) (lf 954857684640317484) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 140752589668560) (lf 8560172030501967134728) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 47832447000599) (lf 3195245) (lf 47832447000599) (lf 47832447000599)) (node (lf 1369129474381430824) (lf 123156577386536) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 57729796874249) (lf 891797947766325260) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911015) (lf 7231862345302922264590) (lf 16040911015) (lf 16040911015))) (node (node (lf 990895282651873428) (lf 14227767363) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 34638307581975) (lf 7895918115857467949080) (lf 34638307581975) (lf 34638307581975)) (node (lf 44535523156041) (lf 16510050422) (lf 44535523156041) (lf 44535523156041)) (node (lf 17248690353) (lf 129753378816036) (lf 17248690353) (lf 17248690353))))) (node (node (node (node (lf 1204363) (lf 134706483601589) (lf 134152230699056) (lf 1204363)) (node (lf 352291) (lf 864780748853870616) (lf 352291) (lf 352291)) (node (lf 9076653869361651925142) (lf 7084369463003828371480) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 46734814781461) (lf 1071947981182058534) (lf 46734814781461) (lf 46734814781461))) (node (node (lf 110512261243017) (lf 3244301) (lf 8781478931584518651940) (lf 110512261243017)) (node (lf 31339370061833) (lf 107213927071788) (lf 31339370061833) (lf 31339370061833)) (node (lf 4094009373) (lf 7822338308443889827870) (lf 4094009373) (lf 4094009373)) (node (lf 1827019) (lf 6493893499862860808200) (lf 1827019) (lf 1827019))) (node (node (lf 82814444134824463330082835) (lf 3408193) (lf 9003083065844430651448) (lf 82814444134824463330082835)) (node (lf 6936768500368374268044) (lf 98966247473176) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 112713432342661) (lf 8265042163909842763828) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925315) (lf 91268860657676) (lf 1925315) (lf 1925315))) (node (node (lf 118208171532423) (lf 3506557) (lf 118208171532423) (lf 118208171532423)) (node (lf 16308953267) (lf 100067638165556) (lf 16308953267) (lf 16308953267)) (node (lf 7181295691) (lf 1071941932995690510) (lf 7181295691) (lf 7181295691)) (node (lf 1941613) (lf 107762072190996) (lf 1941613) (lf 1941613)))) (node (node (node (lf 4630814725) (lf 1112522164304265398) (lf 134153572876356) (lf 4630814725)) (node (lf 95119098552453) (lf 783715955829489692) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362543157) (lf 7084261378811794538524) (lf 4362543157) (lf 4362543157)) (node (lf 9003002017000365523092) (lf 1044936279022436408) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 13624500363) (lf 3473693) (lf 1153049058962374692) (lf 13624500363)) (node (lf 101716168319113) (lf 954858784151855150) (lf 101716168319113) (lf 101716168319113)) (node (lf 4228243487) (lf 8264952085320225423400) (lf 4228243487) (lf 4228243487)) (node (lf 15101305045) (lf 129751499767816) (lf 15101305045) (lf 15101305045))) (node (node (lf 83417800140907063963435012) (lf 3457357) (lf 1153056760912593012) (lf 83417800140907063963435012)) (node (lf 61026049777679) (lf 109961632350236) (lf 61026049777679) (lf 61026049777679)) (node (lf 98531217821732469624815622) (lf 8265096220299510841420) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906709733) (lf 1153012773467504652) (lf 15906709733) (lf 15906709733))) (node (node (lf 3825410057) (lf 13087522846) (lf 3825410057) (lf 3825410057)) (node (lf 101716973740197) (lf 112163071557696) (lf 101716973740197) (lf 101716973740197)) (node (lf 100344827939107644646129676) (lf 10403102742) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13503516619794991923246) (lf 8707908119275567382548) (lf 13503516619794991923246) (lf 13503516619794991923246)))) (node (node (node (lf 4764803079) (lf 16577847487) (lf 134155988795496) (lf 4764803079)) (node (lf 88858040197222780681601030) (lf 783713201077731358) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 101716973658265) (lf 954848888547295260) (lf 101716973658265) (lf 101716973658265)) (node (lf 1108007568553853078) (lf 1071965573368102982) (lf 1108007568553853078) (lf 1108007568553853078))) (node (node (lf 112710479093893) (lf 3227943) (lf 1153055656166457382) (lf 112710479093893)) (node (lf 11745468587) (lf 954863187500105782) (lf 11745468587) (lf 11745468587)) (node (lf 1441187619047669808) (lf 7084360466799689891884) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1827031) (lf 7305703361494888349704) (lf 1827031) (lf 1827031))) (node (node (lf 117108525670533) (lf 3375457) (lf 117108525670533) (lf 117108525670533)) (node (lf 8781505959783715651750) (lf 117658348077086) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535120453641) (lf 1098963530357309448) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986864231) (lf 101164599672846) (lf 7986864231) (lf 7986864231))) (node (node (lf 1286299) (lf 13422362659) (lf 1286299) (lf 1286299)) (node (lf 9002857885867424759972) (lf 15033172046) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 61028331806791) (lf 12348489755) (lf 61028331806791) (lf 61028331806791)) (node (lf 17248936145) (lf 9002749780780306956310) (lf 17248936145) (lf 17248936145)))) (node (node (node (lf 13356032135) (lf 3318163) (lf 8707610890496253411364) (lf 13356032135)) (node (lf 26940786663461) (lf 963857187447791646) (lf 26940786663461) (lf 26940786663461)) (node (lf 1548443) (lf 7379481342685233922078) (lf 1548443) (lf 1548443)) (node (lf 5704851481) (lf 1108015261108060268) (lf 5704851481) (lf 5704851481))) (node (node (lf 9961593097067773902854) (lf 3309875) (lf 8707908134668730171440) (lf 9961593097067773902854)) (node (lf 59926403915789) (lf 963882476215304259) (lf 59926403915789) (lf 59926403915789)) (node (lf 614467) (lf 7527091332868290822190) (lf 614467) (lf 614467)) (node (lf 942181) (lf 8560181037701221892104) (lf 942181) (lf 942181))) (node (node (lf 47830836371463) (lf 3244399) (lf 47830836371463) (lf 47830836371463)) (node (lf 12953460911) (lf 105564659515436) (lf 12953460911) (lf 12953460911)) (node (lf 110514274869385) (lf 1071941932861472780) (lf 110514274869385) (lf 110514274869385)) (node (lf 1908841) (lf 9002749776382260445198) (lf 1908841) (lf 1908841))) (node (node (lf 34636696838159) (lf 14362894422) (lf 34636696838159) (lf 34636696838159)) (node (lf 93696104730989123407855638) (lf 8264898033328603856920) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1513254010252525640) (lf 828752501791981604) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 1153052362329948336) (lf 17181212708) (lf 1153052362329948336) (lf 1153052362329948336)))))))
set_option maxRecDepth 524288 in
private def p35295 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ad295ec7650c9a14fa95dc08d0847257444944218842120421152b980824a2295bc7410f1d48b610d922ca56b087495652b391be229e4c588a6a563004400681a2a55f0874146826124c20232956c75d00ce098a2a3c5050a8d260647088b9930222e2955c0790a950f9e121816307c70f9c23d83e2a5531afc378c6d90de146b603f91aca54f0644370865aa54b0554363863a9f3b133443241ab837e06ec7ce41a7835600640d34fa7a0e23ffc1db8fa6a547088c025824ca54304840b2482d8d7e1bc2413c82d0e1e209a475c98711d54a7e16d8344a53b1d4412a529b8832104c167462f8c5e1aa294cc0b701c94a5e4048824881b20243a68824842b11fc23c86dd0429101e2068407091909ee26584cf04f54a56264841aa52704840d2529190d61bda947c91b12e908de10d803705fe08da946c7930f6d4a2e05b810ca51302dc074528790da13d2923c477248e26528bec1e122fa1aa293cc14d24f14a1611292838ef609ea940c86f0ded49fe08682e1016e0c9a93ec4a7098e13d237cc38109e91bde37c86950ded246623b89271231242e4c7890aa4f7140c3a685310d8e18d426f52798d8e137a93bc32106520b8407341f983be07e293ac0b701cd49ce0f281df01cd49c605b810aa4df089c1708028a49f017c9275151a2a211840b2526d8ed214f627e853ca24321244279120a4d713f4035853ea4d30e5c246526788fe122c18f5265844a1ddc393526384c64986088888aa4bf0acc3bb807104ed497640c88171751496e04588d391a649664c9888c91ef262c47b52578f02098492ac11112dd494e4c888f2a4a348fc4a4524f89fa14f4926c08b126724cc4c8888aa497006400f810aa493011c297480b8e4e202c35452479346243a922c21b234e08ea921c4b709b1263624a84da9107220c4c6451589f61452920c8d1247f2644499523da47a48fc804827f1fe948fe14b828b1fd148f67f5901b050a400291dc69b0d4e175291cc21b046d48de58c844b16d548d624e8852a46737dc4218deaa46313ec39785690a2948be44f88d4a45b0ec4398803b047148ae0908166a453167435685baa44f0644370821681df1b8c269886681d703ac00780eea2bf132c8af52258d8a146c2ea52238dbe20f4432522183b212f40b98204a43f076425f80fb040d47f625b91fca43b12843d38856a4371ba426e896312ca248a109c1e10425486636d886f242f131c43344f983ae189c0f5416f86fe1fea0b4c169002205ba27bc223008a1d3c1e982bf04a502ae27c847909ed02a6055800d0151485603780a8a427014429540278c2e009c00c865b0cb21de42a54879911a21de005887910ed48463cb85a8a41f02e42e180e88a9f01f428286550ef2153a906c4d110d1482e3a185289167089420782b504f121fe39882368c6321fc459462d8c5a18c43545209844a1dc41588276a40f02ec1a88108a40b1de4901c809082620fa900c39f091947fe36285d8a3fb125c26e51fb824206a28fcc57b23bd47de281822300a600a28fac6110d5147ce2be91e2915f264c45751f192de25f64c8897ca3df367c35451ed8ea2014c296492f92ba24ba8f5c99311a547a6404883ea3cf0e8c23251e58b02478e3b791de91b3013c1ed816a9103220446c51e1805203060f280c0868f0d241a3848c92a326044a845498a0a15228efc5050a9547563ba877d06bd472628291d4918b472446251dd8bda476e44288caa3b309ec3bb91d78ef621a28eac77d0a95474e3bd8278a3a3089413d51cf824e068a8e6c1210345230636188c0a39712bc0fb49438d9e1ac42f686e9128647264d1895ea38f057c0a68028829305240ac8028a38b0b7c1b141f78d8e07da8e1c6c50c7147063bc91bf8a0a153a8dec5050efa153a8ddc2250efa09ea8dcc4a909e946de308863ea36b24b444fc98b113d46a60ef91a8a367268c4a148b1930222c24bcc98b12f146c64048822a35f264c49551ad8efa09e24a3c8bd12c12216442894691d3266447451ab932e25828d4c4a903f1469e497895d11ad253e4958993129d452e364914aa34b24ac4c98970a34707840f2810aa343206424e8854a33f24144c7899aa33b0b7c1af519b909221348155199a062213c82f5197910e267a8cac0c30f3e46328c9c9972317126c8c5519188ba453a8c7c227045212328c6c2df0649462e35e881910a9462625a9164a30f45ac26d5185923e22f64cc88bca30745ac26c5181847a12ac18f517f820e08528bec1290425240e4cc8902a2f7141c28486a8a2f30e341dd51778b861aa28bac12d102218ea8b9c39722e30b7c255848ca2df075c35e81eaa2db10fc40c84d910a645ae4cb891ea2d312b40a984dea2cf2f2c07d8b56a2cb0e341ff51638d7a21528b0c15b03a5457e0f0818f042525a63a6852e924b2344088c99111b5043e087801702212226444892490eb21d44b4870891df261c47748ed934623b28aec1210051456e0f08214a2b3184431d49979332265a8abc91d22ab268c46248cd92ca23328a9c0c30649454622d914f894a13ba8a6c4ab0641452e0ef80e3118312bc0fc4887910e23020fbc1df02aa07da270c71d0e2a07841098191031e20fa26fc1df03ed11b6270846d09bd45260eb86b1092a07aa8a3c1d90da212e41025145813e074a8a1c5a30ba545063ce848b0d51) (ReplayFast.packedGroup 6 0x144e27d85128a3313ec28c494d88524622104c1d9041108160ec820484cb0874132425f843a097a29fc4fd0a7d098610e8260927f133c8bf453b89fa14ea2a0c4fd0a81249e2b69386823f249c08f490d924e2432467c927119d230e49388c291ff259447f487b92ca21ea48dc96512c5225648d889490fb257443e493b92ba24ea450c95d114102d64c380b4922f261c49f4905931e241247ec99911f922ae4cc88aa912f266444b491193462442483c9a3120d24564c5894c9153264c45442dd93260b7244ec993113922664c8889890e7264443948079312201a384c96d0e111a4e4ad86929227255c349491192a61a4a47fc9590d2523f64aa869288ef245c23b48fb922611da473c91508ed22ae4888476872b23fc1ca48a991fa0e5244cc8fb07290b7647382dc823f22ac08f487b9152047a05ac8990169002e43d800a90e721cc005487d90fa002a9cac76900d6178429e531f83be4c7a9c9c7750a8d4cc60329330a5d301ac97444178ac6105a955c50525554a76111929c846f1cdc11b526d80d649b2913c1e1244d48462839210a43f1b5c90f522d853648b2909c5032425482e281920aa40f01dc90348c183be2302095c1e302550ba611382e884ef089413b4275844a09d22d4c5070b5107ce0ef81f283eb077c0fa41fb83be07ea12ac22304a9094e1118252849f088c127425184460942139c22504e514ae281852a8a63140c298454d8a0a15321d0c22907410936111824c84230784108421783c2085a107c1e1041d458e25191628a5b140c29645298a0614a28e9c07b23a54d2e3bc934a916701ec459520980ee4822911c4cd244546ee03f91baa3db140c8f6539180ca01ac7b845cb8b9614b29c7c48709061072233c467094a11a290ac2af24294e360c38028a7170acc8d643c987921232969c12125a50ca60388225055e0d2c13b4323864611f419453898afe477a956c2c501410d4e349847706a625624c0c067043a4d3c4c092aca58315b49605387807a4b0292bc28b24ad4bee039925f8eea477a8e4c073239145ce3a492fa86b313248b9435392ca245a13cc2b300e2089492f877706a60d6413c530d89d64c329c2c3a302d54e0e03882b325dd239648d88e4a7030a843c0530f851e4c3a9bfc6970cad09e613c8405880a12323dec21d0eb60a2c19b925704c21bf43de5257843a0cdc92b537da4aa1e029bdc00f0219474e112841923a509ee112827b041d4de69668780a6ef21dc49a5375844a10443bd8274a6e7089413c8277080a0d1a977c22525dd4dc63958780a6df1d348d88619081a4db61d18142a58313ec39792c0a6d70ab48d6535b89fa4d6a9b4c07f237918ce09286a88c5f18cc3175367843a0cfc130451789f6145a131c21d04c54c3e10e875d261d4d963978780a6c70ab42078468a5c30874998833f25c14a0e03d822508324a0a9b0c74723614d7e37e8780a35b08948d6535d805e06ec046535b8c9214fa965c21d259546b620791aca6b31d74972535781721aa29aac079237d4d4e39792b58eae1e0246dc99111b64ad2414c8090e9a20a2977c77b25dd4a3e9478894a6a324ac046534f822e06cc0c25339838e4ce2329d261010d193e329864e9127224c1b9895d11f14d363b7855123bd4d2e282807d0caa15329a4c6c50c754d1e3b7854b8a0a01cc2a553458bd24d0e3c887be92ef264c4bb48a39322228a4bfc98b12fd4d0617d87350b6e4c2299fd25306e54cf6089832b06e54cee00f8112a673010c05349858f7e239448d8984a66f21ac36d86f4921f268c4878476a66b131c943533389560f92972c21d05124b923dec8e5123626143de53258c924c92998c7610bd214f2992c4fd051a1da4992932f87e24ba2996c5050ede16142a5532b844a46b2994d2b3020119060e080a68c7b18f434b8640a64f1db48f4452f8a0614ba992d2d10a7d4c8e29e93218202229c49b531f8d8e07d298ec6a30d3e195a98dc72705ce1f141b15253a4a6236a98cc86d01554c5e3b882b725e3162c9785315807a189408b8517030a24a445ac99111694c4e20981a8a6231c0c37d930f87e2098a97dc503009a4bea986c3cd08d54c2e1e683c109194c263c887a8a60f0f540b453058fe61f740775303822e0612904c34b24114c0638c871b00514bfe195810ca5fb13f41fc92bd25d24b46968893aa5f7174429645cf8b9e1714354464f8c9e1aa297cc6df10cd4bde0e18466882f017c96f4415882a105c246496b932625ac38452f5844a09e2979c76f0afa4bc63a1878e905318d41ea882881231344246408f811e000404852ef882209e2976c4fb0066145a8fdc1c323f5496645e88c69257496449552eb806649223b3c21d0ece0fe413152e9843a1da413148b38ee222ca44bc89701694b9e26986e310c9498e10e81b507e2498c04752e5866a0982971c32b02254b8649d92d104c148ae024922aa5bf13f43b286470a7d4b761a69208a5b70b1405452d992de1e0296bc4d312eb1b8c1094317912a246c4ba878086170c5c185848ca5ab46bc49a52d387aa05aa968c95d11c54b3e18c85d101d14b3691f896ea5330c5c0f89298a5970cdc13052c98e3a208a924c4fb0e72188c28b465f8a0a15fc924465d8cba1a7432f52c780fe4722962c6110cb54b0e404874d0e4d4b06312851692d3140c4b452bf87f2)) (q (ReplayFast.packedGroup 6 0x2124324858f1efe3e0c414885b1eaa4abc0d98c329e2f15442bf8f7710861cbc7c08f831332216c7be47c19fe6476407f82cf0f7a027c2a880610f823c5c83d85e10eb614f449b89150c0219243428b2c9e2f476404f827d0aa23fcc42188490b1e3dd47bd934511c624ec9ca90b3216e20a442d8fad274e06cc59447c1812e09f42a8857f1e5e41d478b907910864214843885b21021d5c19c87c123e24d92797c75d04fa210c42488db268a04444b793650f0242b485587290ef247a440484511049236e3ae908b212a424c9b2877923d225bc1f488da8f7b03fc16791d90aa23cbc7ab8f711ee63de44218f811f06216c3de8f7c9eaf3fcc8ec80ff059e3cbc04f827d0aa24c547ab907520f617849928fa98d0a19b45964f57813e15447f9875d04fa210c7ab81a703fa3dd47bd92b30bc617847d44f7b80c6423484b899110b642427bac063216a4b9484a4f5784fa0fa494d90b50bc24b42797c09704fa15442bf8f2f022a3d5c42188491f0248147bf4f2f9fa2210c4249085240a420a1f9d255268904563ae80631086212408a872f0f0225c44b791af0222249c9a282631f564dcc7e941159fae42b490290aa81ff476404b827d0aa23fcc16280ff022a3dec83e909b1e5e0fcc8574f2f8bc24efa08ac2c5022a03fc8ec8f2f058a213c83b4f31a6f214f2797c061058a09f42a8884f1e5e42644ac89912146427c42d90a49e5f025c1f9d1c1217903fe16280ff1ef604564278f7481ff0b1413e91d90aa23fcc07f8fdb1fa23f543ae81151fb217849688fdd07e6216c7f14115858a025c8e08fe081ff0b148ec809f04fa15447f98f2f01fe0454857907d2136178496884391651045613e8ff31e6241ec83c85e100ca1d6c08a853c9e634f047984115a47e0452798c06304fa3fcc798826307d2069c84ec4d31f5f1b8c8ad4fa9a16a4f3c8584f3191c6044449d896f272a4d9485340ff9e5e03fc8ec8ff5058a025c04f809d04fa15447f9884f213241dc2f0875b272a4b4491f83e912de06a400f92cf26e24272797c2c50a9e42f278bc5e3237e1dd4840411592de4d9207fc2c523b2027c13e85511fe6045407f855104fa027c4278f1681ff426483b80ff1e5d3c5e857907d01fe3cc24d5c79312b503fe03180af0bc24e54968893707d2229c0d381fd01fd045616291d9012e027c04e8ff30afe04520dec5e3237e1dd485d412987d206a208ac505022a04a409092930352132c8df854f22b61c6c9c7869f23c104a67cb81bd1fd9045628289ad022a06940d480290996153c8ad938f0d3e030208ac9ab135e045409081291fde4e047d48f171f5e018c057803927354e067f78625165618e43629381164d494692885fea7a3053c095532f80724cba9e7c85b216d4f3639c851682ef05dc29f53159fb2178498a53cb8e5e26629afc33504c13f767ed8fd11fba018c19f826111be04444bf896f26be1efa9e4c47908494f1e02393c58e8614b29e1c97d0f814f063ae8769215d4eae3b6878ea5fb12a426f51d99eb24e8c97e91d927554c567e880631fb23f6c7e9828b26294eae9d58ff2a77f0fc496853bd856e01c405253bb974e10fc5e052fda7464bf2847d08f213641dc1459088a7731b240fa539ba7364cba9dbc6fb0a294ed696a853ea76718e435185d4a7631b8c10853af855e01c492b53ad922a24b27f0cfdb1faa21147f053ab9fe2178469e93a99fe219247e153a78bc6178485853a58c6a25a29d1c0730a9142f685e90a31086426a9d0c0730a994e7e3b592f0a5fb4bf47f9539d8b4a03029ccce030d510fce1f883f31fc14ca62d98514a623145437d853ca3b3476403793290a9a4e647f951d980de4ca42a69311008e47647f9539b90e624a29c0c5b31e394ca69c08ff32622011c994939997963d642f08ff0a65301bc994539792e24d929c0c06f0a9146968d29364a4ab49549b253298a924ca48578569214d4c4603793112702028a9c3d3650e5e00f44b891af0a2d4e060e28feca6e70fa48fd4c2b8cda1a146155325a6e63de49928f70a6e718044a48111247e4dcc857926d20f94dce9a2907b27224d663ad853ca68b018c19a875d04c14c9693692510c014ace031833504c24acc08152d1a4da4b4497453119fe64c4403785491eb24bf47f885e1014a09f416482b726494cbe2d99230a65315742a990a8a64b3d647f88fe91fd6019498ac769066a498e931926ca17b211c85e5311909e3fd297ec55b1fe142f642790bca5cb4e543b4833524c54b8636e915aa58721bc05552bd8d8607d2957c5e10bbe3df2956c10125660982931c93d11ca0982847d263211e0a1c83e5263851e0a8483a5257869a48a63bb8276a3b3159c2ad90a6a3370cfc994826491630fa40d3400b9162002a4c2c791130915363b7854ca33306cc98a44f98d6213e23dec06b0f7946261569372a2ff017495749a3851a498a4ccc75d24ad264e395938084f7078413d49918ec24b824c7c7612689262e0359324931308948ec4987a33646622e5c5030b9525b603692ac92cb01649ac496380ba4b924aec0672621256e28192c292b301ac97e495789fa4af24aac06b265d21fe10d887e92a717e491441eb83ae07aa101c1d90405081e0ec8206846b086c11a423b843608ea119c21b046508e610d823883db075c0f641ef83ae07ba288c4fb0a21) (q (ReplayFast.packedGroup 6 0x2c5aa1dc7452873011412853a191ce16140cb80a691cf16149d045a180b2021a1fbc1b9253605f6469808e816b086c27e888d111647ac088923f24724ba429e853f05ea0bb41fb83f502fa239c43b85a10169457603a915ca86f1da41305435a4b64abaa19c423011d50c603b8faaa67701d499d81aca85f1cc4018888d111647ac088887f04723f5c24c82db285150b6018925b281550ae7d5835b0342044aa14c75d00ba3f5c131838d09760d1447788e6a84f1d74a12c7310f01508e03c925ea84300cc0df9351a6a24922a0fc02f26ba24ac96053cd8c564f327cbc0771f2d5076017856f2181139e273848ca8370ec411953f58ea24fd2a0cc8d304714f6e02793da9fb31cf47ec54178dc2456aa0ac75100a642b2a09c27706b24bd2a08c07b081e4bd2a07c04f0e9e0f6c129540d809a14aaa05c731255d50263a880530a61501e05c9210a80b1d6c2b2803128071cc49f8479986121e641745401806602329ffc7310eae41ec95752b58e624ad29fec02d27f7016404553f9854e46b29fbc2b907a6094a9fac0530a5d4fce016875727e30c5c04553ef8b5614529f6c1bf011d4fae2bd85ca9e631d5c2ef8f30a7d31cf428a92390b560bac94453e78e86161c2e553e580a642ba9d2c0512749172e02685caa7c7145c28a86b30c1a244e2de891712254f8617b8372a7bf012c857c2ab215d4c963a19324a5971d8c96553dd85ee034a9edc2c10e8a4f661e88252a7af01fc8f953d58ec6258a9e1c3b327854f4e03e91e2a79f1cf428a53778ede4dda9c1c763005a4e0a9e1c73b04714ca639e9328a7831d8401685df249d4efe2d1879ca7531dbc95553a78ec609829cdc07f23114e163b1805d27070cfc0459381a4c209829bcc7450f1d4dde2c092aaa6e71dc43c7537180f642ba9add32723121c2c1298251077e0c241a3848d081209ca993c31107960932992c57d0a594c563be8276a6230c24246530f805a4b92986c76100be00b42ef92d50a794b9602c92e4a5ff15443c752e5a6624b564998088a5a315743c05079a0f21452959c06d016e3f0a957c03705ee48e294dc03d24ab0ec411c525180ce0fc413152298e9e094a902c6950cb547c6255918ca3c3062c09551d980de071405351c18586011403890aea37b1d1412851b58efa4e228cdc03f0e7a43041d88931110208e2860c6250a2d41e68d79078a17b0a5c2b690b2a17717e459450b58eba3f6a859c73d2472469c28b50b1a0f621fa857c7710e8a42b697a827704a60d6412850ab8ea2094a854cbcf164a05d45ab50a786d62c6a851c0470b12029284ac75104a1424608b80af006a422a846c06f038a0282845c4fd26ee3d62842c73120f747ac83cc9710f013fe62f1876323353fc6039858501493f8e039932c9fc3011c2c580a49987109c21083f119853f760a984ad0d92137a7edc03f0e621e044b891af23d6145491c85ab05d64ae27ecc03f0a2e08e430c938487e71d741f94fd78eba0a4413043a9911a222c8f58111047248e4130826309320ea416d84bb11563f5648483fe8bbb0174148935c8baf175c34c85dc825304447e192e9003e04a27e8c76900d60cdc2ef92629eeb00f47ba4fc38ed201ac08892ff04c13eae1ad877723a13e5e1ad92289f0346949974f5980d24d6a07fc0ff1eb13dee01c85b3131f17fc4a58949235e48fc988476580ca4cc419c9320837b0e5c1ee411585ce1c9a07fc0ff00e247642a88ff3037a14cc2f080651ef60acc9c18dd91ffa1d9429e8937127225fc45c81150ee222cc13b92f527523f0c19583e9269e3ffc7cb81c7261a09e43f28ff9131e3fda7bdc1bd1fe6178429980ff00e208947f68f7b056e1dc413b92f5109a211c2648ffb1ffe3ff43a0880923a61fcc98d93a916113dfe928853c9efb4b549984f778c6a14c279bc3cf09d611aa08ac1151fe906f607f8ff100e246f208acf7b10864e0c7fe4103898a13d207fcf591fd23fcc79b811501fe47642a881bd0b163fac7f78065272a24f44728769066a09941f485e1126e229c0818101000624d48d792491f860fe47bf41bda3b2154408a8ff3037a1ef41458ff4837b3cdc7f54103837a040a46dd3ad265d22c639a80af00720bec06991b50a2904567f491d9022a16147f841159e6e47642a88f7b1eee163c039923d1fea1d744218849022a236c9a2811112de4d947f741bd83fa22c413240ff9fd247642a880ff0b0a3df47f840ffa3b215447be8ff31e6e476407f8f811eee42a4845858f051606f45b84f379eb23cdc3f98ffe9eff3ff49938ffa837b01cc0de4f798b6248c27abcf5524613cde07f8f7f1ef23e047fa8ff323b2142c2c780731e2e06f42a888431eae470479b4f819fe64764285858f00e606f47d58fe8837b178c0de91bf10861de47c04fab9fea1d744218f7b1ffa3ffc0e3885b1f2e3fe4493833f278624a27c0c77521813dfe7f491d90aa23df67f99395126e24542f08ff30c0219b45ee4f7b9fea213c7f64f79a3b23ddc2c790a900e6210c8e090ac9eef47642bf8ff09eeb18942894f73899a12327b8c067261d3d5e99785b31eab24b448a85fe9e5f0f5431b4f17808202824acc911117520a63ba91be81ff47643c680ff1fe91f0635f86388f7b018c97240ff81fe0b3c8ec809f04fa15443de87c11ee23dcc0338f171ef225647c08f791fe6) (ReplayFast.packedGroup 6 0x176c2818029044a1c6c52b8e111a9e09f44a282371c5623443b4806b022209841958113153603ec6c84d4f844a384454082850fb638ba54bcdfd05fe078c0f28a970b6a16dc7168e290a0600a411287131c2214b42c485871a9e0b441418a80aa8b35c471886a703c61a6c0f2822323ee00a42ed8e290b6e27b2aa0ce15066a3652a9ccd6f1aca35b419a82f92a5d39fe0f181e52a712a7e13e8d6f04fe0a2c6b691bd1af516be2d7847f09160c9473f81e303ca2a7c17c82fb1ada088caa08028aa871784a94554185f607940f182f91ada47dc34d86a70bb635bc245848523460d746b283350f4e2ae2a9fd261011554e612882230e2200a254fc47f09160c9473f85af2a721a6c35385db23462a7aa9ec7db05a12a6625c84da952f078c0f28a97153200a2a9dd53b0b6a16c46ba553b9af216dc7254a9f8916078c24281e503c20d74a978a5b00522a6c52b953b152d296e0f08a9f1532296ca9dc0fb1b2a16dc6b2553988fe122c19281e303ca140ca9bc9c5005154d6547858b216342c413f82951a9942c66fd82891a952a3e5478297051637ea547ce0504fe386a2d7c1e303ca35f42d780290446381c17b847f09160c944e24945a3be15fc2be82d08be30bdc4e245af88fe122c1928e7f1c3a35f43dc81e503c2140c2828e4f1cba00e43b4806b0b5e381c17b873d04fe48e42f888d08b5f38742828e5d00d61da42818e4f00721c440f281e104a209f42d78e730586356c2ac808b111617c6088935f216116be13e8e1d0a0a397403587690a06393c01c848b03aa077c24285570e5e54d4497893b0a2e1454997853d0a7e1acc2d7860d0da623f44a285f101e20cd41ae8a41019a2a3aa9ac06b0ed207940f088e3268a42c613092e31b3939fe0f181e5044a00a438890b11afa54d47038251054e0aac7208e73108a3a0442d8e7eaa6b0bdc4e450b18d361a9c28185db0a0a54cc17c8737153254d46ba8d77007e54dc6bd875b0aae0a5c85855378d361a9c28185db05f22a64a9a8d750b621f6c6bc55358a0616dc2da8e4b0a061f7c72b55338e221414281953305f62722a99c1e303be35d46bb8d6d0e6a094413e82a705520aac6b98d431af600cc2b8805f0eb61e044b88973235e108c28b808d0c3206bc0dc81671acd54c66bf8d7d0e5611fc24583251ae2078c24281e51ade0d7c19b952f05f235b411191f7005235d42828d7700d6155c4cc552f83c607945478a8d005154b617c8d6caa5707940f191f71aea00ac022804f1a86359c2b893870f0218ac4b98d8108461d3ca9581b91ae60a9ca93552b83ca07842d0810b1ac954a68d18d64a82b1df403f9414aa4f0f4c1275525819a07b2a91c26708b20b52a90c15b08be073aa8fc7c923bd54763d587b10e4d546e357918710ad1e5e3cb86a8aa33089c112835caa2f1b1c05e86a8aa2b1ac4a3255138c06147c2cc55118336067c014550f8c2218e21b2c3db06c916f635685bcaa1b132c37081a10425542e2cc85910ede46faa84c6e10322084a107c4cb033a083aa83c9470dd154163c185430b1d540e06f81faaa031a8c34f865aa1730df41338360a0ff054c1f1430589260dac1824ecb9d9642e4148907e86cb1d3c12a436186ca120c1b054ff82aa4c7a064c0690f7600e4064908aa9af12b4a6b430585b60c12a7ec86b29e71f2ca7954fb90d61bcaa6fc83d29bd53e64178864a9ef055431c49138d66244a9c7c267271e0d7aa7ac19503a1472621091c90cb953ce2688866a9e31b0c8b454efa1c6513484454ed898e21bca7054eb920e2402a74c8ed0681539e3bd8274a9cb1abc8d054e3870e4b0aa70c4a508ba13caa6fc197083d537636d86f2a9b724141dc54d9893208b422183bca9af054c0f954d58e960942a3bc12d28ed534e1ea8824a9a3103c03d91cca99f129427954cd8d8612a490c93350fc64cda1a2c8f10689532e3a5824e91e32334478519fa33e0ee2a64c6050d824cdaa63c86d10c9531643894c38d7e5152a60c475077152fe133835ea97b0e1c05554bb89860dfc27a54b98f4e1ae442c521d8d724872a5bc47505da0ee22dec59d0b7952d61379294a96721f438454b1906e20eca57c7b30f5a1c9aa56c81122c552ae4d0945aa953131c27754a78d3e1762a52c8ff133d528e419894ca943460c42a549f871a527640e9482a9371364a4cd16b10ad525e31d86a30bb116e62ce85b8a92b0e34a4143fd84ae0ff2a41c49d2905524e48588c8a9231d34296548f8eee09d2a46c6db28a5522e3e584d106be522603b8362825718540955487932e2152104c6d701f60822a42c74b04a5520e1dd890513362152a40c4a7070a13d2a3fc4a30d7a1e7c42b547d82a60f82a3dc23d07bd51e63088658a8ef20441f0547584b20ff2a39c59d0be151c603b8028a8df205c40c8d1ca8db129c1c29334a8d71ad48d051dba3b617c2a34c6dd22bd519e3bc8546a8cb04d40f55463a4b207aaa30c9972341517e1f284870641517635a881710a9516e40b9162a8b3058426f5457898e13ca1d5c4c309e90c1e1d58306a8ab1b6437954538d7e1bcaa28c1ef122e22faa27c7790a9551363a7824ea8971e9c90e80cd133a245c2de514f8982113c8a75449809e0932a23c745049d511636181f8a88701f42a4544180ba158c3b4808d126614faa1fc73d255d50f65948b1d01f6)))) (q (q (ReplayFast.packedGroup 6 0xac05783171162393402980511c0a36e410d8295046e234446a88d710e6227c21180cf025e021a458c55911610c5e39582a30aca1d6c18b93fc99c300ac67082fb1cb60a8caaa888d11ba23d41b9832b2aae01446da8a971b2e4d142d08e17036206e43bb91d11b96103c71d55578d4e1a6c2ed952b1c91555639586a703c61a8434d86a503ca46bc8f58237273247dc72485b70ae21452670c6a70d361dd48ef85510af6176c67091a32aa9338617d88b119c2393419582a306e64ff421188f8aaab0beca958d9499c301644588e4d19c20a8c19a8fd724c24ff2670c0591c9a385439582a304ee50d470082a7109e38e2063cc4d05f616bc015847f09160c94353869b0bb255542da953b1cce014c1518ff30436502c46888d511ae23dc211837306562a5c6cc8059018e1682626c75f0b5e338462640c78056077c5c18b35138e16d4a9d80c700a221cc0978db699c333843ed955585f611fc24583250d4e1a6c2ec8b82aaa7158c2ba8e5899c30a5439b802b0b6a55540288ce10aa2161c2be943500be3962670c5b5052a1cdc95788d708461f6c6db81bb011e16842b18d9928463962626c75f05f616bc23f848b064a1a9c0f1869b03ca3134aa991f704860b042ed955519c211fc24287d909e2339c21f8e46a637145497fc92b0115313697f875f2aa60bec3af85af08fe122c19286a703c61a6c35281e523ee013c3a285db26363134a93863f2aae0a2470a8dad1c4216dc3158cf2aaaf32ccaaac7db2a75313617d8e131c720a24626531b85f60a7caaa52ff85f61d7c23f848b064a1a9c0f1869b03ca4bfc14f931b2aa647dc2ed955599661f642db8e56aaa71f64707531b85564c6aaa8c1e503c2553e1ad8112a6371d7c17d954ea5ff4bfc15582b51bfd4bfe3af876b05f616bc009801508fe122c19284851f2e09dcaa7874525fe1c7498d48b18b6e22c2aa7c7db2a9b11fc24583250d4e1a6c2ec8ff32a8b16d45c152ff9f2e1dac00a81e303ca47dc3a292652a8a364c71c85b725fe22c2aa2c4890d4a4bbcaa2554b85f62e0aaa4c97b125e1452aa2d527101d54e60858362aa6747ac47a5531aa62014c0238d4aaa63354c0228e00aa5716dc5c1475f891612143af9303a3460d8a8a0c93b1305336e20792b0928b078c0f081af037206c46ff8dc1081e068a3afc9450ebe3762559c0511b552a4e6a5827d21620a8c13b87711c091d7e55989450ebe09f48588295052e09dc3b88d588ebf1d7c4a28def2a5a08dc46a88f723ae07940f081131b151d7e559847f09160c942d789451bde54b434d86a10d4e1a948a0802b1ada350c39b8295247223440888cdb0ebe35bc02e92ca8ebf1e446b6873700560a5491c88d512f21ea48f5897111ae108c468821b002600549818d7b0ee20ad48e88d730ebe35d4a9d84fb152621d440187890e4d2a4e3b08d7726ee35940df85a08ebf35cc6b6821b0026005423f848900a21d0c6b383dd0e4e0ec44018a9310ea1d7c41b8d82a6071d5c2bc8780a4a7016c0d8930299b711fc245832503ca0784aa48ca8956735ac34d86a70b5e011c2ed847f09160c944a28def2a5a07940f08ab319b608dc46a897911ee4d048eb81091b29475e19c837299b7011c0f281e11c0216dc66d833902123632559c04704fa475c70085b719b60cdc5598dfaa3af09f4023829704fe2e0c2db8e4d13923852626c5b71965290608991ee928b25146f749c98ee209da4a2c69b0d4e07940f191f70bb616bc027804508fe122c19289c9148235d46a18d670e6a25146b782770eaa1dc46bd82a32a5525161448944948307940f082fb148216dc66d8ab30226353a559c6a1090a475c13b4a4185f6354c5208e1504ee1dc472682a316c5290619b828919512726027804503ca078c8fb802b04fa090c4e482fb1482354c6d98ab31c2a0cdc3b1805d06e6494c1304ab384fa07940f191f7054e0aac71c8e4d03721d5c2bc899393264a3c0474a4185f6077c2db87352682336c6268ce112f60cdc49785150a3204f46d68d47055615c46dc49c984fa013c02281e503c647dc6ba8d431ace1cd44a28d6f055635ec3ab952a928b0cdc3b1805d04c223748d7941c8b5f11fc245832503c612140f285af128a088c11591f71cfe551401485051392290417d95331afe35d46bb8d6f2a620d7c19b8d7b05861e346a1855915652906282869b0d4e176c24581df090a35f473e8e4f1cba54e41af8e1d066e2ae40668a40aa731d8401c827d05520aac6ad8e730ab2017ca97c08b14b74a3c9b249c99bda11fc24583250d361a9c0f281e3128a47dc2ed82230052551411585af090a54cc1af8a5a928b16bc23f848b064a078c24281e5128a54e4a97835f044a00a4a9689c8aa5f54b40f281e12a5e296c73e83390212367252dd52f03ca078408981e303ca353c11280290a06296aaa4c33902263592a96d5472a5a35f2a9cc9450b5e11fc24583250d4e078c242869b03ca176c2818029044a0d7c54b8d4f2a5e551ca9c8d7caa8f0bdc17d8e069a9f353c19c83351c3d353e35386a10d361a946c7833723dd2a5e0f281e1022525162d7847f09160c9435381e3090a1a6c0f281e11c6235c47198dfd152e0bfc2ed8503005208941af8e112a5e0cfc0898d908b5f11fc24583250d4e078c34d81e503c216bc7188d712a8a37f417f8a970bb2) (ReplayFast.packedGroup 6 0x7a436a84b911320d4a65cc56b2b1650122a6ccb92ab61a8435291f31ac60ad48d692ef0cb6542c2a64d63a69a47cc0f281e30a0a32e411280292ab637740638cd90fca3614723829f037e023c446956d235e39c472b8e0f0b66013c7ba8dbc9a8f058c31c4cd999b2031a682c1bf1b6133663f28d62997349249a69249018e1f446a395851a9a556c6a192491bba122c0f1847f090a07941af8d5d066e32e48fb857d063e352c17b8cd89973355c6a186a70d3617546a985b319721e346824d47ab0a3534aad8d571a8649240638ddd0d4e122c0f184850d361a940f28287216235448fb93db0baa354c6a386390b6618943e8835f1aba0cdc6845585a492556c6ee86a703c61a6c35281e52b0a0a2414f90b11ade386470991f727b6175470a86391b5a16cc3128bd4ab0b377492480c72b0a35bc02e95972b2a55dc045888b02224b2caccc7d11afd5656acb95851ade01746ee81e303ca47dcaca940b1afe022c93092caab2f5614aad85751af15616924934d2b09565692495938fa2031aac8c1b11ba5563e0288db6a7c34f8470055899b6e06e471e465380ba194c96555859bba556c92480c72b0a1f44016850503c60794ac482230052013cac7805d0116223444591af02224b2c7358e511b7616cc7ba558fab1207940f18505044600a40278e191c2a36b42d9958d111a46bc7ba558d8376023aac4c02d2b12386470a8dfb287e562e8d39328ab1300b402e808b111a222c8f5811125963824a1f8e50ab0f386470a8dfb0b660bdc6765585a3e64926aad817d1bba122c0f1847f03ca35ec6ac8e671c360a249248e4d23ee0c7c70282d105ee2d8a924c05d051200b42d9856b0116223444591af0222145437d896304c249246cd555b82fa556c6f55583a5de21a2ac0c29f1c7d55fe66d8dceaafb1db4434557b9ade387c70b8d611b1d55e671d85591c712a5e1af8a96aaef00b40198d74aae71d84927556d911a47aca028e56aa5f1cf4a1a54d3852a0a7c6ff522fa45e034aa68c9252595502e018802d1ad9501614a943e9cf7013c1b2441780be493420b4d8390b639ea0bec0c71b061f540638d830f2605f42a88ddd0916078c23f81e528561d248fb831f280a350c6a58d5705ee00dc14b940b0aba23546aa889f284635142d785ab0f6d50162bc817c9b0705f40f181e51b0650148fb942ba85615c42bb8e4aa857355c2b48d52a80b05f46ee81e503c215e46a18d5d1a960bdc14b940b11aa23dc8eb837325c635126c1c17d0af2360c063536f819a2de29b0c11112c949261958a96a407468c6c64fab881e0b5a745ce491c8a3802744c0332a5d398e6b68d771c8b017ca024dd78116017c6f34d838fd6358a6c0c06b1331358605787658bd21d926afc297281505f66ee80c703c607946af817d1a86354c8fb8d4b052e4ffc6ae87d31ac505f66ee82a3018e078c0f2884f1092210c6b091f71b0605f46c08e451c1650b49ff805d00b23a0c7108da108223eaa6c1c2a31b063834a1693ff00ba01647428e232aa2368a0bed36103ca078c8fb82a30c6a375c7238d851c1e3a240be940a9baf18d440481e503c647dc3a482a308fe122441283dd0fa61fac6eb8e63011e3a260f181e1035e06dc0dd8da90826068a731c7570d4e1a8434d86a5111a108c45789730f021cc46b68ff31b5600b49e081bb26de4e6408b87791b8219549014dd7854635fc7048dbb281606ec0be4d618d361a9471c8e531cc639526afcddd018e142c42788491086357c1518dd69abf1a6c3528d511abe3584731c74726c22024a6986389baf031c6ee884f1d1249248d7897126ca3774063884f1d1249248d7897126a6210c3aa875b0eba375c72f8e6310b63992744c03310862124397888d084646bc4b9851726a61864a1587d31d164d84744542b9d0a4d847414da79b4e216c6d1530780be14fa6ebc6a10d4a07948df8dd71c46196c7428d8328564ff46d14dd78a9e375c42d956d1ba5375eab68dd6a4930a8c019872f0a16249c28b92490c323784047808b035e534402e81df1c424c1c6d654d18116017c04781b7035e078c0f282252aee0a9ca688db500aa55caa68c1df03c25342abbc1df03c2023c04581af036e017cabb94d1a9a205a41ea8dd4aaef36d48d68da8aaeb078c0ef804f02cd55ce2828028aae30a146fe4f2f83c6077c34d86a502ce3cbc0b2556f8e92559aab6c1b7011d4b564ab81b125a955ae02f805d00b638ac70891ad1b8955a613e82a5053a389c9ec8dfcaacf172429655658ad23e02ab0c05f05325582ab1c28d2ac306fc046555f8d4212143f287d110cd4c060f181e52601557639f869b0d4a34ec31f92b70e2a1edaaadc7e7018d55564698086aa5705f411b40c7818e3772960c5b31705031e0638dec99c30a54a1f88d70846023c2d085710ab215ac6704cf380b606c40434ce19b3a397473493771ce51d7ea9d8b828b5f02bc06940c788fe122c19285af0ebe031c6a48ce1008e379434d86a7008e176c17d952a99c300ac353869b1a86011c02280430bb635d4a968d6d1ace33846bd87db2a76359c6ba869b0d4a18e43128cf299c30a5c43f88d7125e4b02063c0c71ad531366b687372a5a48e46b640c78ebe16bc015847f09160c9462680c719c25554aab9559a346366aaabc05f0e560a8c2b2875b27e1555602f84fd05f6)) (q (ReplayFast.packedGroup 6 0x17c2ef85e11c1247bc14a82f70226022c195889283d307a46bb462983c60794a0591f72aed187e1ba80b30c3e35dc2af8ddd2ab6031c0be81830c521d84acc462980be493c29e8289052a0a7c49e8d6f1ada35cc44a93db116602246b381b11ad1187e1ba80b11bba05f4aad80b30306031c2d9861f1c92157c3e88e5127820a2414a829f1c2a380471c93db11662a4a30fc3751bba556c0be80b30306031c24581e308fe07948fb831f03ca078c8fb86a70d421a6c35287e50c524e6417b95530c3d18a63f281e503c647dc2af861f05ee383a30fc1e503c6140c350869b153633bc01485230dde33dc33c8cf88a9b154c01c85ff1ef6252c003889d01a502c605883748a3f117c16643759bba02cc0be955b19b2060a1adcddd018e05f4aad80b30fa2060a058d55b0166554c05840d583ca07848eb837325c6365a058cddd2ab6031c0be80b30306078c0f280b11aee017c06a82951ada47dcabb8d750fa2263c0f4c5df1afd035602f81e303ca03546b691f72aee35d4045888d235e145437d9543249d035602f80c70062022c447891515165662058cddd02fa556c0598183018e00b405882951972035472487d12782394206ac1e9016211fc245822b063e2e0c281847f091608ac18f81e303ca54dc23f848b04560c7c28f8b80816307a40168ddd2ab605f40598183018e1a9c24581e308fe1a8434d86a503ca02c418f939900be035413e829f2162534c314822511664bbc49e8dc10cc2383444a864d01122aa467a894500522acc91d40d5a7821532058c1e9005a3774aad80c702fa02cc0c186a703c61a6c0f291f70baa0354058827d0556385c02e808b111a222c44e81110b5e4b2c45a40b183ca078c8fb80b10b223322058c1e503c647dc724802d03aa0a2414f8e171c761dc413b92f511664f6c19583e91b9602c46da40d58d4e556c34d81e503c647dc2ea81e9005a37740be80b30306017c1ad8935127a46bc44e88950b5e0354045808904fa0a2414f81af0c3e177c44c85130c3204dcaba83749133394444c8d9486eb0dd46d68f971b0d187e0f281e323ee164469c435b80be1a9caad869b03ca078c8fb85d503d200b46ee817d0166060c063861f053e022c9e0888d113a16bc1ad88b5855629021adc6a72ab61a6c1ad48999f2e385230fc05f03ca078c8fb802d0c3e226445a8af315ea49b429e93b71c292bd62ef85e114831f44353848b0d42121434d86a503ca07841af8a4095e74f6c02f81e503c647dc01681d50ee209dc97a88b306560fa43e88a931ef6177c1ba80b11ba52a4e7288db31b9206c498648b5a7b6187c02f81e503c647dc498889501160224144894911664bbc45a8dc912ae39524a4c1bb1b5922d602f8931112a0224459898f0bbe1f44ac883749133017c0f281e323ee00b471c88990512384c45a888d129602244a4892d113e16bc6c98f971c862a2e2ef85fe929306bc0f281e323ee38e40f085150a261bec30c93072aea190c6d881a50362371a45ad1af113a14542d786fb1b2614f47cb85df1c8522660f281e323ee38e411181df011632cc6248a8b111a00a48d7804f048e144c6d8813d1979187e15582c11c264e548d18d9283d300b46ee955b018e05f405981830e7e0bac17b81e9111a222c44791af247e245430f86290fa222d413e82c1113238ea45ac1e503c647dc73f804f116a17fc2ef8e3b1c9236d4a9393cd1cc122d672883751c864f34a938e828c531a9c350869b0d4a4e646ff805f116a0ad445992ef1b82255c706461f83d2222c088888d1bba0bdc016955b018e05f40598183053e187c31493c11132153245acdfb272a480a44cd3c1235e00b435381e30d421a6c35281e523ee1f4472885150df6493c2f086ffa34647ba314d1af05ee0bac35381e303be1a6c0f28e0323ee175472487d109f6145472f87030e724b2c7308e171cf60aac6da8c49018a04ca30fcddd053e556c0be80b303061a9c0f1869b03ca017c02e8e171c0647dc155835b8baa2dba0f4cddd05ee0bacaad817d0166060c0f4805f00ba016c70b8e031b960aac73f88b3009e38ec6da829f0372023a0f4cddd05ee00b4aad817d0166060c045808905120a7c0f48e171c0638ec45993db1b9606c46da41e99bba0a7c13e82f72ab605f40598183018e078c0f2835b0bfe252491f853d0ec207a48fb854d8fa238221adcddd053e0a2413e82f703c607942ef85e103d247dc6fd8e0915260d6c6c641e99bba0bdc0be955b0166060c06386a70d3617543e881e906eb382472193db1b7507a61758591025a077c62d81372ab9060e35381e303be1a6c0f281e11af635647338e5b005a157c27e805f030607a417b8e05044647dc2ea85931c9a316c5798af5018a00a40278db902662234045808905120a7c0d781b11c3655fc71f4133a35e21dc099851283d335ec6ac8e671cb6060c02f855f005a1a9c0f181df0d3607940f48e05044647dc2ea85931c9a316c6768af50052013c1238db91a3204d409e80891256144a0f4c18300be157c01682950116223444e85af2ab1060e02f855f005a078c0f281e10b6639348fb8e05052a0bdc0459435111e1bec47b924f0bc24cf46cd40b382fa15346f540b180b6045c0d88089111a222c44791af113a22d447b85150a26034c06a818503060dd437f87030c52187c09e80b30162) (q (ReplayFast.packedGroup 6 0x894520825702fa392444c875b00ca02bc2f0932282fb07940f180cf044a17c40148d6b0d4e1a6c0038a410baa05f22f8c54d1bba07a406380cf0d4e1a6c00382251482175406a87d11f2e35ac245847f008a0c7c2f885b3265e24b44988915110217fc6af8d8d0bc2380a2a6cddd03d2031c06786a70d36001c1128a410baa03543bb87d104ee35ac24581e308fe07942828029008a0c7c2a685f1265e24c44408d5f1bb117c602281df06b62a2c3148cb08a9b1544a8f41e9818e033c353869b000e089452085d501aa1f447cb8ddd1ad6122c0f1847f03ca39342d981e90a0a00a4022831f1c0a0bdc5c141e99b36396c2f08bd281ab001c0678225148237740f181df01aa153413e82b30552187c0f48d6d1af635fc6ba8d73007e1cc42b4935312e246bc8f58517047248b430c83a31ace010c0b641e99bba001c0678225148203542a6827d0552187c23f848b063e1a9c34d85d511b62a4c0f4835b116a15a42f841e98d4e377400380cf0d36089452085d501aa153423f848b05520c7c13e861f11b607a45c24a939cb6381473a8e4d0bbe0bdc2d98cf091b708940f181e50a0a1df4014809d23bd187e6bc8e4b1cd6399c7f9856d27fd15366f48007019e122c24281e503c2153402293012a7209da2a6cddd000e033c06a854d0d4e1a6c1128a410baa031c245847f063e187c0218a93262a0cac46d92c11c9a380454593e12a66357a46dcd7b1aea15a446d4a938d4e1a6c2ea81e919e232d454585b31ada0a5c6bd4a8b9c9a0a5c70041e983d24b0438fce490bbe394230fc1e303ca00a4388871f0f6d15361758a3f0c3e153251fc0451cfd187e1128a4106b6187c2b488f99af60bdc702461f844a29041ad81e30d421a940f2861f116a14143be80290086236c17b8e051c121d5c7c082a11bfe46b4977865b237d236e6b68d7b1afe359c14b87570c4a4e1a30fca4106b617c46b68d7b1afe1cf414b8f3100ca54a22f8c2f70b66381470488db151515366bc82f71fe50d6e1ad8d7481ab122c24280cf0ee2001c15b80d486eb177c2d9854c846737641498de0819f187c1ba861f0466001c0678de7030715fca1140cf9bba001c6f4818308fe122c18f82332b261a9c34d85d5019e35ac6f28deb0ad217c245ac6a70d421a6c3528d7705ee4e6230fc47f0916060c18f8de9000e377406388f90c3e353c3e888b505ee263c6af88d7125e28fc9979540947f2714520498f9b360cd470d48b59bf60cd46c6461f9bba23e4242848b06ba08cc23f8183063e001c0ef861f0e362a3451f82f7019a380c55b93892475187e6f48ddd11f21214245835d046611fc0c1831f000e078c0f28a41116a033c2a880290c3e2de417b8e010ad2381230fc6a70d421a6c352861f23c6263a520c1e303ca140c0238028916b377447c848b046611fc0c1831f000e1a9c0f181df0d421a6c35281e50baa033c01488b5151e29042c2898f931e385a520ca8f0d4e1a8434d86a523c6561c4c7c27f273123e6242848b06ba08cc0c18de9000e37746bb8d6f1aca35b413f83350a0a078c0f2861f139600a230fc6a70d36011c2ea8b95172e2d942fb809d172508ce6f48ddd0916121430f835d046635bc6b285e1066a2e5a119c4850916187c1ae86a7046611fc0c1831f1bd2001c6ee869b0ab6263c2ea88f914822a1617b92c0948337ec9c88d8d0ed2178405783352645263e0f181e5008e00a44f785e11b15252e2f08d8c91f338046ca8e1505ee178419a8cdc8c3f08cc23f848b03060c7c6f480071bba1a9c34d8d6b06ea564c30f85d50be215742a98e4c8be32a3c0ef85f1116b18a4449cbc9167e03345c04629813a2ccc5b780cd16c517c60f181e50be1187e0f181e5008e17c601485f11bb10dd62458485152d08ce8d1823286b70bdc70042338916060c06386a70d36140c2ea8de91bba12141ae823306b6353c3e88a8f06ea386c70a875b0aba3e021bac769066a36542a98d9b05163e021adcab9157616cc2f08d94846735bc6b285e1066a2aea0c1cde903ca078c8fb86a70d3617540038d6b03ca078c1118045005247dc6f2817d8b6627b2067c5051bcd02ce3e98e70800f3774245848503ca0784aad80b3000e39641ad8e6b019e0d7c70c8113066e36642f48b96819f556c0038d570166396402f86291bba35e40be81830916078c23f81e5044a033c119831f1fe60bdc30f82b51c7a224c1ba80290a06392c2ac952e86eb017c1ba80510ab2392a449ce3d1b6e5624aaa941a8c3f3fcc17b8e59019e1dc411281e30d421a940f28a850052187c45992ef0cc23734737864d196d187e7f982f71cb2017c23f84891c7a0dd42a892b71cda0f7c1d98caa86eb0bdc0459435111a1cf48f58e4b2836563a119cddd2ab605f405981830ee20d6c2458485055603569818276819f017c0f181e504fa0a5414f8ff31c7a47dc9ed88b325de392c6db8dcd1cde156496a40b185121da4927400786ea18a40588ddd02fa556c0598183018e187c00380cf0b66550c6bb40cf9c92177c3e88e50800f02c41ba86290c3e17dc6ee955b02fa02cc0c180c70d4e122c0f186a1090a1a6c35281e503c2140c8fb87d103d2224c9cc8e5f052a0bdc06a85e311ea23e46cb889d23d6108c08982330116023c1af8007044a033c014813500a236d2449c6a70d421a6c35281e503c2) (ReplayFast.packedGroup 6 0x176424288db1bd20c5c038807306ba18a454f8a8b195a36742da954a995b178472e8e170b6a0cd45ca462983be35c43148d90862f001c006847f09160c940f08d49062e35c46c88e31005a32b42da8b9517062d6417f80fb1bfa32dc84a8e28995b364424581df090a0d7403f86299c56178455443179a92001c006847f09160c943148317237a54b2655c0cf091611fc6558007064a01b403b8d49195a236c70c82891c5932ae6f481e503c232ac03c810a99572bcc1a5834f0d4e1a6c06785d92346015c0368cab1aba350c6aa8d5b0b6a177c5e94cad800e003403c8cad1ae22a7c46d4cad8d4e1a6c2ec8d49000e00346568cb3196a551c17d91bd212a387472e8e730c52393c3b48f80996b32b471885b505fe37f48de90951316164c6644cb38d4e1a6c2ec8d49000e003465c8e311c2216d465a8cb31bfa46f44c54cb99a920c5c3148b62996f1cd42b585ff275a145265ac2ff050632ca658c72b05221e02656c5510aee15ac2af8e5b278a3922655cded1ad637bc6ed8de91bce1d8c2da85df0abe3dfa54dc1e503c201dc08940cf9536033c4798af498b71af42518856989b487c624d15709b52bd62458485000e01dc1af8af383c2043a2f8ce2f0aca38aa067c0cf0be12a4e5498abb8bc6178472f4ab980fe4c5255bc5770e620a749f94ab38d7a215a2f8c5f1153723cc54d4aa996862e140668bd295371fb454bc4850d42219a549c6a70d421a6c3528d9923de177c6cb45f191e61a84245848506c617c49ba886895172e5c1b68bc08be3122c479848506c6001c5458d4911aa17c46c88e2d1c6638442f1833f172d17c61448d4f1b1e387c2f88e189517001c35088f3090a235454287e510cd2a1603889939bba37ac1458dda9317262c70882a31c35262e14482911c5d23ce3e98df891b7077c5998007001a1a9c245847f0d360c942ec8b6316de03346b88d7d2a5a4254a9d48d583c22d2c353848b0d42121434d86a506c62dc45b280fb1b2236648f78d4f0bbe01fc6cb48b19cc635ea44ccd5f0ebf54cc1b94629800e003413e8289052a0a8c7028e1b1af639cc84a807700fe00b45458d9b1162396a18bcd49000e0034353848b0d42121434d86a5062e09f414a8629237a35b4703807700fe55346c693990fb638241b183390bd2337218bcb63062e001c02b800d0f1a1e2416082b50ebe1f6c3f8898b11323a1c30f87911bf61cdc11b88d512f21ea49a085ab0a5a385244cce1d0c3e39f23afcd49062e0b04a0587890f1a001c00686a70d361764296875f1afa381c7348cb91c9d1d7e3c68007001a1e24353869b0ebd0c5e6a48007001a1a9c34d88db062e264c542889900f62d8c3c6878905561d7ca05800700ae1fc44798087036a36fa479c88d23d6313411b8e0e9133001c0068d4911b62d8c5428993062e001c0068d4911b6226402b86a70d361e343c488f30ebf1764296875e91e71214245835d08fe1f6c3f88d4f09e20dcc66b88f3086a044412f8e24950b264c18b8007001a352446d8899091612146be8d9d16c61e343c48a8506ba387419a8b78950b00b402b800d00f60aac6e88e07036a021c670888d1c9e227429685ab0b5d264e003800d1a92236c44c89931afa3674739802d150a01fc72e85650eb635849278e7d0bc239a43ef8e80950b3674245848506ba2a1470e4993862e001c0068d4911b622642458485152635946bd899306ba2a146b74993800e01ec03f8d691aee06d42b2875b13252a4e18b8007001a352446d8899091612140168a9715260d741348b62952f003446d84850912366caab8d9700fe01f46c7841b05aa36241f88cac95272de40f08b4d01f62e12545ce492aae39324d1cc6101f632d218bc007001a352446d8899091612146b98d931c82268c71f83171c7601fc1ae8e13150b0b5419a8ca8934739046b988990d4e1a6c4d187db0bb2551471e49a39b26122c24283631c860ce45bc48db84fa0a8c14f94d3237a38fa44ccd49000e01dc44c8289053e384a44cc00700ee226416a8b629133001c03a807700f2352402b800d0c5222644c588db0fe2389430f8e8691b7236c70b8e1f1c32157c9e048db8c3e39ac7218e5f11b6374a4c5c00700ae35bc30f8d7e9133001c03a8489090a01dc20d807900ae0034353847f0d361f6c3ec85d909e2262c44c8d84931738746e88e5d1c8239a446dc7690abe268a44cc7db113232bc673878d0f1214b4a9d4899913232b465984350b6a38f244cc78d0f1214b4a9d8ce319da10d4abc462984fa46f4858461f866e4cfc965400b8016050a2f8c5e3172d15362b1898a82fb06dc324944081ab00fc39e85f1287d031e06a856d018d035672485611c99031e2aa8e5a800f031c00380cf8fd637e2059c749008e1624ab3409d8c3204dcaba8db6800f001c06a80b3018d001e353869b000e033c1128a410baa377424581e308fe077c24481e51ad605f413e82b705660aa418f854d0a0a00a4021809d01320f74449861f0ad20d6c6d98b35163604d45bd461f9c9a2a14702454d8a9a39347028e5b0b6600e417b873d2472154c2f8d1a70a29153635386a10d361a942f8854d265e3e04498875b1102357c9cc454d9c9238043ad81e9a10a357a0bec007019e089452081e90a9a05f42f8c55d0ad239220bec54d03d2033c06a877704ee0cac6b587b9000e))))) (q (q (q (ReplayFast.packedGroup 6 0x2a2c4b293d51ce92a2e70d8e1f26a63852542c57b0e0d262e6f685510e0e15e42b78e4c8e0b366c2b88d948ca7001c03f848500f2122c1ae898b0ca615e42ba8e668ca701e403e807f00ae02743298d7b1b9e366c70d898f19ad194e04e805700fe01f403c870503c22a146a78b4f17262e5c2a28b9b1516363c6c48d9f1aca05d40168652951728fc2f1888b26c2387a382cd991b9a35e470c8a3f005a02bc19a8704950b006c6f687930e9600743ba872700f201f403f8057013a2a146c78d891aca1d74016808b1116108c0888973257e1e046d1872d10123682542c07f013a28fc4458111268a376a51fd3fd1ad5262e003807900fe01f404e8e111b2238bc6b88dc51c5a00b42bb938527fa38cc4458111257e38d442d8e368e0f17248f6448991e637b2067ce19066a366204ecded04fa033caaf809d13161c1c07f800700fe09f4aaf809d0e0e03fc0038a85131601dc03d848b0d4212143528a8b0546396c6e78d9b1536122451f83631cea198473c833915252a6e72d85e90bc239d43ea8e669517557c04e898b04fa1c1c07f800700ee01ec7158d91151617a42f088a79c6622963ea8e2c8e0f1c1c717829d1bf91c1e15182951c09027604e8d4889131e4caaf827d09121a944c58777150a504454582a3052a396c6cd8dcf1c0a13f402f874b01fe001c6bd801d001a00b4057926504a609441e883d305d636e440781b1022e4dd41958101114a229c44e8877126e223c2d78707197202242d58e4d0aa247b2545d55f150a09f42f88dc51c5638bcab5829d0eb637f429e874b01fe24f40038d71112a003401680892ad206c46d74a85950a0a941518e26950b560471740ff809603fa51fc48b090a4dd4a4492ee819f033c6f649938c6a212470540cf813a033c3f48993153628fa4c9c9931ab235341478d50947f1fbc51f827d19c6014c025802b001a013c18a822b019e027492b87e9150a2aa45458e3d054a399a554ce43054a39d2545caa90bc62a2a554cd9b054a364a545c6a70d3617540ef8059151638fc6bd8e4d1b7202bc2d984fb0ad606e457b8c5d011204cc4464a8b8d4e1a6c2ea81df054a2aa46b94a858056355ca988d451a8635742d985e31ab250ac7ab40cf84fa033c0068ce3147f1fa454240cf84fa28fc671804b019d28fe3f4827d013a28fc92b86a1090a560a542c09d150928fe5458a3f1ab12a3e41e8424950b2a3c6a4499393262a12547cdd9053a37aa545ca8b1c360a0c7024a8b85220a746fd4a859c7e0a447094a3f9a9a0a146a54993854a0a3470d4317832e0732119c1c1014103fe3a5831d04a1027618b87e901fe376c038809d04fa37740038a3f046503fe04e8de104fa0a1c14080fe862f027413e8de11bd60a6c15080ff9bb233746ee409d84fa02744c980ff25de0c5c919473f8b9a49ca18bc48b090a07843b892f504ee115c3e887e90fce0c5c938836281ff264c04e827d0e7e03fc04d87e91483077c0f28cf9000d264e04e827d012a01c407f873f84fa264c5208cdd1bb103fe39f87d1275612143508868813b09f424584850d361a9404e8a8b01fe01b4038807300de0d746e18dc51b12372c145827f066a373c6e087d128764f6c27b8dd3150a36a46ea863f0bd237243158d0a81ff2a2c04e827d03c607840038041014e4c0451f8a8f1b7e06940d1841301fd2a3e13e8a8f282237046e282971b9d28fe18e8a3e951709f466e809d03c607846df806f0346103c5454cdd808a338a07fc6a10d4a161432b409d813a010413e80ce813b09f404e8f17019d027603880ff013a2a2e3f48dd91483376c1428dea81ff027466e8a4119ea01b40388073151605c435086a50cb23cbc670827f01fd2a2e0ef81e5151633e69398cf78f6a039267ac27d0141290604e8cdd04fa33dc0538a41044a33d267bc74902e209f424586a1090a1a94036807100e60d7467a8a8f0fa24eac33080ff19ee09fc6a78e191b1e385c7118abb152533de35081710d4a1984242848b06ba38b46c88e2b1c2238cc71a8abb067e2a4e3268d0c951f2a3c5494cf58b1654d4549ce2f2ae2384204eccdd04fa1d2c1298ce304a20c740038071013a264c542c58b0f6a4f1a04ec31d000e01b40398485091601c41ae83d109ee077c34d86a50c7e2a2c54287d11a9e2cdc5cc8b1d172e2a4c04e4a85950a001a545c6a70d361754003806d00e638b46c88d711c5238ac2f08a8a99bb02cc0b8827d0d421a6c35280a9014215442c6858300ae01b403886591e5e18e46708cf50e96338c128831d19ee39346dc8cdd1cb533de10e875d051636446b88e2b212236ba67ac6a50d3618e435081710cb233d467b8cdd1cb60a147014cf79c020a147264cf59b720a146d54ce3862a5352670c6a50d3618e435081710cb2385c70a8dad19bb192431281b318690806495935c83ff07fc100835299b31d3c9fb4cd7805a4ff405787058e0a222a12fc289066a06d41f885a124c2097a664cb7b019a2e9265ec48b08fe077c0f280e701d6012c1904cb98ab214f265bc041014932d60f181e5044a01fc0144cb38e7a00fc656d25b24712a6e1a58a9a99570a0c0454a9f8ec615a41428f80951716cc5e948db867e1d8c2f192ac8e0b0874451811104c2097c07e870502f221ca314c2830aee1d74a014317800e0034067847f09160c9465586a70d36) (ReplayFast.packedGroup 6 0x1e021b2c35b0202141407e809d1bda078c0f28cb50e3e16ac2e885f10e5a022c446888b235e04441b292311c0238541118965005201e420b472d83c6079402b805d0052088c6fd45f181fa0d6c38f81010a0a32d404e85f11bda17442d5809d111a108c8d789732462509c70a471fa4e603f22f8c08b00ba376a1adc1010a0a03f40408ded03be07940158033006200bc65a81d50e92174429880ed063a264c6d541d59c0236cc3a580ff063a09541e882d4820303f40408ded020207540158033006200bc1ad85f50be217446f245f183be0794076831d0e3e38021adcded03be079437e80ed063a38046d58749132614c20eac09d1bda077c0f285f103aa039c39f80e50e5a0bac18e893106b63fca396c5ab0e0a1bf20eac5f1013a07544468dd683ab030c04e8ded0d4e077c350869b0d4a07948d791eb0e5a379491885ab01da0bac18e887f03aa4e62396c5f5010237b438fc59722e517c604e800d009a012c39685f10b561c7c8d787051d151cb6025800d013a0bac38f91eb10fe376238fc71f111a022a38fc1e503c2017c02e80591c2e553c6cb45f183be03aa0eac09d03aa017c3ad808b249e222c211923f12e61cb429f43658b5617342e88e2d246238a21adc88110fd09b60ef81e519ee039a080c0fd013a078c0ef81e10202089413683650be2397c3ab835b26a61cbc4b88973235e108c28b808b011e186402b805b035e372c0d1840f1c7606e49158db486b702746f681e303ca3924281804d00520d6c02b94028be3030c04e8ded03aa077c0f2805f0eb6493c045888d1116108c8d791eb247e25cc29f871f0f7e1cb472885f10ba221fc17580ec8e5b1b4c3ad872f25a21cb428a47bf8da61d6c061809d03aa01340258e511c121cbc9e792d10e5b16749f1471f813a37b42ef93530e3e01340258e8a8e3f1bf49394707863a3fca37ec5cd0ba2392a1b2c225013a37b40f181df03ca00040158003006600c401785f106b61d9420b80770052140c7458db3063a0d940768e530b9a1cb47988e4a86b71a9c0ef86a10d361a940f2939906b639222f8c1df03ca39441ad8e08882f077c0f28d9506b63632136c10101fa02746f681df03ca09b42f8802b082d09b603b91a282030274245848506be040402e826d1c5638cc4c88af31b21105e01980311c5237f41adc5d1063a03b2136c10101fa37bc3ae805d013a37b40ef81e5066e4b2c4cc861f11be238c37e872f05d625fc21187bf011600ac07685cd0ba21c7c725410181fa020404e8ded03be079470b8e1f00be39146fd874b01fe0c7402582d504aa03b41e985cd1c4238643968f3081fb03f457a87cb15e603f61ad800700ae02746f680fd04da396c7158d971aee02bc38393fd1116228c20b81010672229c72f44179c56001c02b800d082e229e6f687d31cc91c1e2bb87071cb1105e6bb8d97013a37b472f8abb1cb21c1c9c184172af51c1e2a885710e0e392220bc3391bda1d2c04e93fd111e23dc1b982eb04a20a9c4278e3a84db0d6c0038057013a09b42b2875b082e01ec453802d0116493c445923f11623d646c448b1800e01ec6f685e10bd222c46e687d51ba522c63ad8f58914f1d6c2b2809d1aca35a451f888b247e3d6220bc565000e015c04e8ded082e00b46b88d651ade26443de8d7f0faa35e220bc0070aca015c04e86a70d421a6c352808b111604444538d911b1e4b2c8f784171b4d229e2b2875b000e015c04e808b111648fc088924f1bda4cc42f088a70eb602742b2924f0bc237b49a2957b0faa3862382c72f0a2909b60038057013a38bc6bd8d9b005a158c045888b022209b46e7807b1c3612263b4896284db38bc6cd8d7b000e158c6b08e7500ae0274016808b111648fc4ab8d831cf103f61ad800700ae0274245848503c2499ca0588b10116223444591eb247e122427e826d06560d74137807b04d203f47178e051af6366c6e7821b286a0bdc05788770df631840bd853e81fb13f40038057013a502c045888b114648fc3ad853f0e0a36346b68dc1015e03f40bd8181151221ca382c09d1c89122672d8e2b116a21fc701426d800e122402b809d28160d6c458808b111648fc136875b249e2354722870491ab02746f687d51c8a252c7f9426d800e0204168826d00f6015c04e940b1bda0d6c458808b111648fc44691eb003638bc7028d7b1b36373ca1f94351ac2255c726873b1cea39e44d58e769163158c2bc8e5a8913502c933835b013a078424485f11162158c45a8d97134632a2458c09d06b6502c24486a70d42001c02b869b0d4a022c445923f16ca22c438293989163502c2f89267000e015c0f088b1285a0bdc4d18d9a8e0b36349988e088be317c47158d911c5e38cc3ab85e9249d19863ea8dec8ca720f4330435b800e020404e8ded00fe01e432982d106b623cc46a435b8102001c03f865305a2121403c848b06ba015c006809d1bda1f5447c835b1c3637ec7088d6f0e0a385247cc57b2add0d6e003805706b638cc73a8e091afe3944382c57128590d6ea059267000e015c4c588e30846022c382833f19522a141ad857111f12a1671785711c51262e3b192cb04c20cfc6c84653800e01e403f8057013a37b432987d5150a262c7198e291c2236447178d710ae24e0a4c5c09d13162a4c6cf8d9b1b1e4f2c6ca4a93947e222c211811112e6)) (q (ReplayFast.packedGroup 6 0x507a6abc03f217935563be939a9aa315747984d4f8eb64b426a6c2ab26e10fce2b483f29a971334a6f4d498c2253da2dec5f90b7933ce0178cf29a8712b4a3e4d398936519268cc4ab28f517762bc85dc9a1b0a5c9ff4d0b8abe4c32682c29d1c8933e601b932899ef00fc8594cf5807a4302615c04d259d225e3418c2a83b7018c9af411f83b6047a43dc1db10f50e56110839483bb077444b48a9844222a216ec21f05b928fe24f8a3e914f128c4534ce1807e4f3a66ec06b286d336e3a7952699af15bc9754cbb807a4f3265cc4a1297132d6363945885730ae49934ca985164d12630c04925312bd626292e095e7125c8b64abb8bd21d8419c93429553210c890493f83c224fa54dc4a903ed09563a582548e0f1d343834a938a0a32d2545c05321292a262c593c6950b014c94e4a41898a5422180d4c1060128fe35d952493571b7437949a38d76136c8c295249327137c0fc80b7238d26460af81fa931f128c35e88bd132e07aca3b916293171ad409b84a303d52596133929492c71b6c7ce49578d821814377426b84d61c9c1cd917084d709ac3e4919c929721b490b4949895a07da005c0af006a002a4a2c6d502ea081247cc6dd10e21bd2479c59d0d661a4a46ac48708f608f419048b586be0d8c05b94709163125ca2e48a78d7a07b2452c4d10f96218a451c6d710ca218425987b923b6081a404c475096a135c1f58340855f01c415780a48f7f011415d8ce284ab012c18e8254880700cc397875b08060234446888b235e48fc28b8667260d100e3ad80330e5e1a0433a93b50a2d1006201847108011d6602e8fd686371d2c18d82508e3f46bc8f58fd88e0f01447bb46fd8b164d1a352c03f0e7a145a330c06f024207040d441d583c607940ea435d80d63cc2136c00d23bd025e9be8260805700ac04b8d48819f118416640c79bca15546f340979bda1c7c52080c7013a1a84352807300e2025c04a806d00de1964242848b06ba07845b28b1916962dd40ba80cf1b89031e04e8ded09161a8424286a504da001c039807100da01bc1ae86590cc21bf43838e2f1c5637140638649179d1c1e04e826d000e1214038848b00da0d7437e866100e61a84352806f0cb237b40f0898f018e033c5b680932151033e6e183351b11031e06380b30ae6033a37ec0730d421a94037865917262d945cd80930ce62c72330c26d000e01cc35086a500de19642428071091601b41ae809d1bda1f443308d4f0e0e0b0c5b24661890a01c4245806d06ba01cc7158e110cc21bf2383c00700e601b4242807109160d746a7870717262e6c5cb8535116918a639e862884db37b438f826c8e7f05cc6df472da2ce2e4a38fc00d0082001a1fbc06b07ed18a601f8628819f033c7164707891611fc5bc8b6505860c7a37fc03f0e7a48e237ece2b00d638cc0f0806d00de36444c58dc50bd20cfc4718c83197624ec049854102ea305a34dc2ab01fd19863b087691c3d18a628a91a7247100ae6f6955f005517c62c3956e88330d940dc92bb11ad105e2ef957287ef1da493143778e7a0fda1b2c73d25350d6e1ad8b1f026e2ce21adc13d02722c52015c02b0af237aa0eac223009600a2015c02b1bd504062f0924e81fb46bc9f780ec805703f40408ded03be0794080850506b60d940158033006200bc65a86fd03aa03b4330870686cb0d6c08080fd1bda0d941bb84170c5237b42828cb5009a1f54725441781fa04041b28505013a105c65a804d0092012c2f8441781fa04041ad836506ee02746f681e303ca10648fb86611fe639ac7168e190e62105a20cce152346017420c808a8cc31d249f544199c52353c20c43779bda1bf4006927286cb0d6c08080fd013a37b41bb8365001a015c03c873f1c5a1a6c70c436586ee0d6c6f683650c531f5470c805d0c52027433091a30d373664a9f89648c5322946f6436586ee1cbc285835b01fa02741b28e111c5a01743148049283e36ba314c73f1bd90d968d18d4f06ca016404584199116108c08889731fae2a2a1b2cd8f06ca105e02e899886ef03f40808505196a012c024872f06b602746f6862906ee36dc9a987d51b750dde04e958d111a46bc49343658d4e1a8434d86a50dfd0d6e08080fd013a0d6c1b2800d009a012402584171bba1064aa885f10e5e18a49a993651c1236ec3ac83f71d0a390c20892850656249c496893111ee22544408377011e08e426a81af23cd18a600681e112e225cc8d791eb0846145c045808f00b606bc3148da919b63412314c71f128917c60f08e011b661cc472887570f0225c44b991eb084648b40478cf31c7206bc66d8dc88833013402580490a0a02746f684191c0236cc6ca873100b2022c446842323d625cc11c8781076e1d643ab8e531caa17c4728441980960124282809d1bda077c20c92310b5603ac175872d111a108c8f5897310fe4d4c9b28dab0eb24f34314472d811601646c5441983c224c48d7889512e2022c047936500b2016c0d787591b12368c20c92b08e3f04e411c46299c12383470585f18f2620243a39264882f03f41b2804906b6027420b808b011e01744a4441781fa0d940258049009a004c1ad8101013a108c4b984170be2017431445f1884625cc44691af0a0a02746f68e15151636b43c98775279a4d9471087590e8e388c4048726882f38046fd872f0eba) (q (ReplayFast.packedGroup 6 0x23ea993c47d24cd39762668e5ca6471e3428d85989a2710d468950b1899642c298ad193123e36b621f84da876b128c1da4965873a25921aac3551b594c464368e40a61b1d141295303918626848d04e078c06381a980d2310d464892977c8c31342462a956d2ad23150ed645e899722de0ed48b147538a4a1d4a35bc49b0d6e04f40f552eb8d7a04f4a4e52e3923e4b5625a84daa32b128c35e88bd132e46526c7c4bd1b1d4b463858824a32b229c8ca8856a59f539ca478868a157014c85552c183021b541ff949304094aee3a08824a55b267c4438d389d171af42518e8b114d4a960259228a53b160c32c529b809601241ee529981d63cb294ac3e1009e0f7a939c0430599499e1b1835f00ee49c2932c017001a03a2727c2431c9d0abe02082aea4b74274267925b09e9498e29381632385176e36285db0d4618fa92dc34f01dd47be8f7804507b9493e1bf9334a4930dfc277523b85ca03649ce485385e2214a919c6112463146c8e1522b84960f8a901c07b06c147de113822506bd042e0859518a3df0f746c98250833b1844362851b0c6d06660ce81990051479e024804b07c5475e36291f49d5f3af475882851d5d4716006810c9a831a046a051ad9b6e028a716c6c9095a38b28d3c49309b9364e1ee874f07c123361cb8d9284bb233423b425b84ba096ca5951a380ea068a8bec14f07c142ce43690b2a2db131c43694e0a2cf45ac26e5121a2d6458a735c3971cd543062d88ce0a17b13148ad45d38d8a174a73cc1371cf142ce26294cea1631b840d0821690f321e404650a9870e52a284ac29b21913a2e4618e8a9d8b3b4c762829b1da9395e3e18e569d6b1a5431c4e739ce63ad4801829120554246371917aa10b1dacabe4fd7a30a136a7cec04924ed3e0635b813703d5064e0c994b49eff121c1e383209ef73bac8668283212d3a1e25583bf1d0d3dde26284f29eb71b840cf82169eaf0a7c151828921a13cc6251916e9e5f0e5c20d4f1788a2380a6dbc06f1b6d37a62518de89c7f128c35e8e3e9ce3030c7384e8b93422162743c30f09193a16109807522b53a0e19b906a9d03208c1ef4e7f8082028a73ec82307c9361e3638d869cf3128c8b78e77918652aa73ac627001539ce739828f051a3af2739d009054a3ac2738c887114d39be03892f48f931ecc3e44e6d899e1f2c3e78de69cd7068420f4e6982e60ffa6d3c6c71b4d399e35c85b510ad3996a7391bb04e601ec32e4e63896a10cc26d4de9a2de458c0968de89cc31b14a4b4475868211d41fd4e038dc6134c7014e5f892e215272ec83d10d1396e07890b89cb306440e64e578f564efa72ac23d07060c8a729c453062d1f3e26887cf06be1dec6d44e5189060c9a6d6c7c31b59393e0ab83dc9c97013431c4e4989a61b8c7144e47832a151432e4e458d2e1a8c2ed412b82b60e640954e4386f60b7c26887cb114a379c3bd919c9c831f2c0774e3f90ae465c4534e3d8d2a529a71dc7b524e938e6171848c831b06349c64dd7892e375c26e4e3580da02926f5c0e31bd5382636a8e089a8720446a1412b830e04aa719d1570409389e48388ed04b210c47134e318c224a92715c6bd094638ac0f54dff820e37fa717c24702ae0f8a716c15d2a050ff61af890707f9243648689a09c57465c8b14e299c42535a713d47508ea0d02712c24724e9388e28d950e9c43456c05b8dc09c3f0c9c3f6831e9c3b12ac3d98249064d386e03d82769c331b8c8af4e17896e47f416d94e91239385644491fc9c27456c05d8dc09c230bfc7ff414b829605740144d758f1a35d2706c6d72441382e8c284dc9b3f1e341be8d9e9c13381426e4e078a36175a702d157040d322625b84b91911380e4c480771f5d3806243847d091604526ffc10500510916122809f05ad37f6109917d035137ee1cc80289bf312ac8b8918f07361c9a6c4c6c50a36362431b4345a43e12fc1a24defa2aa081a6f5c6c903f537a640883e49b4320ec6d0426984d2041c1b04de786be37541b14dd389be374c0fc4115a31e04542464c95897212d464a4de1809646f26ebc91f132e22c26eac07725e9374e02480e89ba309647ad4dcf847a0b426e6c4d12389372e1cd848c9b93148441087528e1f1c3c385883e9afb35f41f24dc7891a463c17187269b8b456c6e080bb016e0c926e1cc4924413706109915b00ea04326dfc81102c236326ded15709ad36ee25583bf262136e600f81a89b6f01b49d84db5904641c26d9c07104e536c623a83429b5f146c2e94dad81760ba26d5c3bf091936a637184d310d1369e0b081fa9b470efc1934da1906e1c9a4c9c6c71325367e133809f05a9367617193be9b3712d48c34d999112136a6cbd163025a204431e4d95895e038c19247cd8f9a4efa6c9c4cb09190c16475830491ab0e0c11e88d507b936460b881cc996b12b465a4d8f83021b541024d8d895608f41c188d507c9362635185d29b0f12ac0b080e303f536160ad863c9b07091416b4d7f872e34626bec487064d35e61e283269aef054c25681fa9aeb0e0c04f8d73847a0b5a3e4c4ab06f6092416f83208f8b1f143e487269ae30a54a1a4d6d854e4d6a201c55708050d762ae835c91b7018c46d425f80ba097a658c75d196135ae0ef95169ad3125ca8d4d6780ba558a6b2c5632ac1358e24c94b69abb0a5ca164d5b8ada) (ReplayFast.packedGroup 6 0xc5412747a98f220bfc3d440978eba025a7f4ceaf053a0a447f4555189721b4490d509b8992426aaa7c91f117a265c27c9162aa9b10d496a554b8dba1314109554980661cd428b52458e7a4912aa3c03b0e7608ea469c2f9052a234a952c3d32549190603780430c81551614090ccaa8701b40514de1857a3782655c031195555061898a8aaa7f0174144808a9bc30c4c6f0526b8ed249aaa9dc2c301fd54e62db80392a924d028a0d141157554de7059148aa6b1afc31b55339dba155476f55318d461a6431b552f8d8a18da922d2450a31518e35e84a328c554b634e86f2aa531afc8ac4d7d895608f46be4da38956121c6d155279e6249641025525899e1b8c84e8213030e37faa8fc76f0a8d546e2488daca3b703ec8ed54f780ee27227bbc6c729ed367e22c8d9e8807017c2014d65806235921f9c28b07e5259622c89648f9b12a47bb42e785ce1f324d5c6bf1355545624d95148917122c015879f08fe0c9205ac06b01690ea601d83a8a8530a44a14542f852250ba0ffc1d903fd04ce27d8132825301d409453e9807e4fa245ad1f711690c0624c8300a11701a48454cc382e2330a8ccc4fb2331546629193d10051542e24a950aaa2f128442a550b9fae07b28f0c14723c1540e40b8a50a32f465c90e5153897225124c7c98f114e121c8a9480f903e203a4c6c4b9131952cea598b4ea9d7005c00680e4918b23143744cd38c7618e4410804d0a5919de33b8ccb0cc6333233bc6770cd6334a7abcf570a5553a635186990c75536e2db90148023007c00880e8824b04940b34e258446536a2c9c4ab06423894192451d8b26140c28e8726a9cf02ec2464da7895a369aa70c68329c14f4630a93d0a9c31a14592501b9d66406c1489000919b078446649a3893e268a864c1bf17f53b5676a90c89ddb12ac1238e2f1dda0f72a6fc49503d9536e1138320a95752ac5a552c98f3e00aa8f0c61723c13cbe0cb8f2e8f6f1d1c96487b6a9ab51945df547d8e8614ba7bfd157234d3d5e029947c994f19b433c8ca69ddb12ac7bf415d895a057402681f29dab3d5c76a828b05423b4a76acf571daa0a1c77654d3892e2a62a67c45f02b64512a60cb4d166228fc5ac54b98a5a004c39354b793b252d64e5836b138931e663c87a71941106e266841aa7a30e649e854398e9650e28f0c39923c152ce5c78d8f173552a68f694a8a8af0f44a2b529ba536039aa55cb4d06de2d52a54c63907b618daa53cb6d177a0db45c9517d903e45f26e3c4ab1b8d34264588d089c2f0dac70b545f8956517aa4ec7490a51525e02183e498cb109c26d4c6398ca112421a8c62a6fb133441b937c986b1a1461a549380e6011405248c5918a0812702c4b91c09426e6d08868986b19b433c8c34a0fb2d640668b309ee7011471a4dab879636aa764c3971ee53b16764909b20fa0a1414e8ec4a1373b24152828f1d8941f6763829120ed3b26764907d05020a64762507da1a20a0c7764ec9a13641f41468ec8a9131a143418bfaa8fb12ac02680511af951ee243847d07c94326a3d90c521920a94768547ba8f63b8c1478edaa8f70a4414690e0a8ef064432c54758e8a4eaaa38c2811fd551965ca836b170551663418b9296d72d945b55457a3da0f4c31e4dfba31e37ec246543b92361ba2a01c6790d062f32657c6d112212dae5c8940316d632baa1bc7170e16208a740c22304523a0228fc06d00ee147a8b3c49722ce397a28fc23d0a3d50d65a78b5506da2d2a740c7250e263a02a16c8b1092e461aa15c9972439509e5a6836b169d507e36884b9191f1ba44628206984b1a146124c6598ca10dc647540b897651d25b5c36916d5309633c8c24888f111c2198b6896cb502c5bc836f16c9506e21a8b20a82310e45d74db9802e36e2a05c36b06da2d8aa01c36916fd006600c800d02d94fbe51f9185234d4e1ea7583baa49701ec32c4ab3a89a448a185c4a3117a265c4538ab301864e1a081c30b0205481e92593ee9a4b20646924d498d8e352220cc03308311056903841491a702344699238a7e71b1c0fc51a38952515a084c10923454bde06e815103e50c2e97384a91eee134c37182130826427407781df27e612341aa838106164bdc0f951c5801e47129ffc1c50425042600f80190211202e8bd880aa7ef093c91e53f3824e4fbe40683a0a58312f49604db184b210dc6d89474a79b1b240a893cc92cb06244b253eba2d6490a6f5c4af1bd5264636384af01ba26429f1c6e12589349640b8d24a7c33c8c9518feca7ab0cfc86653cf82e225329e6c0df03e94f2e24b8856a78f3b8c2b08ede87f70cb41fd53c5904e41c29e0c2db093222aa081c4a9020536563da8d949cd30e342168e6890b3127442c53bf898211542794dbd885236f2085c0210036042a98ac49b26294ede8c9891f087e11b2120c24106454ed609e8fa2a75b04d40b28f9aa737008400d8108a733007c00c810c8df3129c37c538d885a0ffa9c3c79f06454e0e41e92c49a274e0c6898d16a70710fc2178d2aa6fb0e7c20e5371871a0ee21bcc37904ce13248ce53618b06028a9afc81d0d6a04e4a41535b81760c929a6c6b7232e51aa9a2c43d1fae34e29a1c23f267f026416b533d84460894167516f932a22ec24d916f075a458a956c6bd25594cbe3e5835ea6530bcc487517f8ac61da48bf48fba9b6)))) (q (q (ReplayFast.packedGroup 6 0x437a565c3872632118434289b093db27b44ee886d07461c443918825103241c2525c1df0d9245ea511c44f09e527b62e98a2313da26e40ef86c922f61b7c33789fe944727b48038a2315963f74525500790da26c44ea845d200d505e263848ca80312a499a53d985861e3a9c0c7ed0fae03ba97ec43f1032125c8d09483134211c46cc52c1904a206480f434585b603ec1a252918f960d8a922d16b153147c609692fca073129481c519789a65422841c38d085e20cc9604ecda126420c1448ecca307125ca505125893a460ca3550698dc251da569c81715a540e61cb844f07c1398e24b8e6295a7206456950198fc603ba803d1a313713d268ab954c9e23043484e4ebb8c0e4a426f9c6d90cb1379636f86589b6b1314a0b4d978dba2c2636186f294ef1cdc7884a4d85ee3a2a516c2f90dfd1a5634a84de918b158c2bc856f22491bae36f86a88d4315542b08ef68c5700fc92245d58ada3bfa283c6d1097a2312063c5d30e221c8c43580c70d7e1b0ca818db4818f174c06393d903be293430381df0d421c44391882d2a06208c6f940c78a0a140c063862b0baa141c2828567145a3d42283c5070a121bac539c6ed0d5118ae2ea85050aaa413a2eac5d50a0a140c2ad90368ba718ac28285030ba628b453990370ac240ea539c62b0aaa18ac2e98a2d0a0a15b48234a2d8a0a28b482287f1209d28b651685510ab229dc82c8ec30e221c643fa90230f1e1f9c13e82cb05860adc3ed9069206a3ffc808906d0e6a29ca53bca2d0ab2154438c87110f1e1f6413e87f10fe61f9482a8ebb2032414c16582c3056e1cd48148ff3200e29ce01f806b29a23d22516c50320861fc481c4a29a32e28fa4fcc4531e5d27961bd91f08c57279431589f893cb4e04539462ba80218aa365c4cf042518ae50385d30d7a1b2c514862b13ca140c4b088bd132e229c62d80c30f3e180c2eb4a2994e628a44b088bd132e229c2db8c5a9453174c35e86cb8dd21b2c36886cd0d9e14142848a2c8c57174c35e8a2914e6140c4b0862b1b2e2bf2516ca7716121a14a3b8a2c94531ba43658a2894e7174c2ea8a0709461af428189f30d9e1ba44b088bd132e3cc48b1945d025a204431e89f89453141428486e90cda1a143688b01145251dc53945d5aa7e175428186eb0dda37948bd553f8a0640e2a9ac4a509e9174e2e985f50dee21ac2e9c5d3140d2c3e3368b0e8ba7174c33c89f8aa5b128c45e89971cce229a2e9c5f50ba627b64f985f913d9365e45e89971b2e3cc2315c8bd132e3cc43159162a803140c28486bf280218e4a28c811025a38aaa00c5030a1254d29ecc6db22f538fe0618e3ea703188c3128e2a8bab140c82145d38a0e140c28486c50c6e174c2ea88110f3e030c74545198c561462469c73711a510162048404a67301c499c52ed80b215dc045528f80b64a3a0bbc111247e05dc1314cad80be00c4656528f806206d414c808ca30f1cdc8f582350746209275ac6111d6a51e206ac5b301a9312e39a8c4a8c8f191c7e3864b2099191e32486471f99189e3138f9f0c463e8a313c6270c4a40fa83dc639292218ea7a9c7371e913d467a890510ac241127a8c5730ab6411a7a5c03f0a2d3d2617c829324712a4e0298a9328293d1e251918718b53d1678c93489d130a443ae8e88846701bc1194f3f8522017404b4f3d866e1d6279dc28900ba4e04a9f4f3380ca17849ac4c4b8072312a330c3e90c86198278dc05f005e06e40464f19809e4f6278ac8e504c924ce499853a9e270f6c12a4e9b8e5e15c49764e898f024a3ca9f4d7b80960c4c9444ced805a022a625c5b70a2925062b8940087ef0cdc1fb41ef8c0a1f7c3ed80eb1ea207bc30280eb0fbe3a6c30280eb12821f6c3ea87e30fbe181c97d8ced18963d4c0758e8900da35ec3958f4b1e7e3d243ad806b0516025c3c0832b12e225bc08691af247e003c0518cf51eb23c640e08f1a9d1301b46bd8e889e230be491c4d7ba3da011c296852b2146028c3a686bf059e071ca96863a989733b430392fb0c0a03ac4a087d50fbe35ec6254e899e96155c7a44d7ba5f635ea625c60501d6181c2fa8f11052e1cc478a875d1d121e04789897105f247ac6254f158e620a5c79e8f3b05f21d6c83d8c4a9e2318143038f111e7a3c4c7998e8923da1cbc7a34f118e563c5479d8f111d13018c7444f159e2a1cac0328f3f1d130a2c19a809699db181c97d860501d625043ea87df1a0a35ec7a58f390eb603ac2fa82970e621e044b891eb18960be47a94c4b99da312c677823524721bfc2ce86bb093600eca2885ba9af715847a54d0580e2011415480a492831f8c3ef8f4283df181407587e30fbe3d0c682860501d61f6c3ea87e30fbe181c2fa8d7b1e8a554c3ad82a300be02040758b8117962f2459f8b6d0b3a127c16891ed1d121aec2dd8f471282555c461802f03dd554e30287df0fb603ac7a84f458aca3d426bdc60501d61f6c3ef86072aa63d2c3ba925f0a8e005c00686d9242215e46bd856f1e8a14ac296862f2aab1d34a9455538c0a03ac3ea87df0c0e2e045e487a71ea5341630280eb0fbe181c9638f4b0c0a1f7c3f180eb1e86181c30287df0fc61f543ed80eb2aa63d442b28d0516da2e045e49555054e1e9c799555581020b5c8f68f532aae00cc7a455539ea20a8c79041f3895207ca3a2c745057a) (ReplayFast.packedGroup 6 0x40029c6c38d271908fe04c823f05994f563e58868a73f37fc84e538996b617e45ac4ef38d423bca8fbc36323ee37fa073c017001a039a8b2c181085e20cc25e916498933124102531b82b654a297ac39708a60f82948d033108640aa937c4b706d64fba924c4cf25c142ae85588baa3b71ab425c91c78f4e44ba8c3d157243d45fe2258a98a2f70dac92151758e8246c257ac4a90d86511457a84de9327456c7428992a2bb20e441a872695eb552c83f8af4a25f125ca4c84dca20f1b6c43784c710c9438609688bd1e61437e8aa9146a1a31b7c43050c989221af49a250bf8896125c28250af917a265c798917510a942ae8aa921ea137476c90f4fd7892a112c7eb8f80a12b1b0ca6e476d8eda2034393409581360254014509185124b2a847c0330ad6017498d508985f6034a83fc0b70092005283bc2a520ab15bc9f6504ba2b611e40fc4f4b8e7a18947a5501b83622b8a45bc0790a9122a665492610b41021e02c802d010d061608d83ed115222dc0c24ff9932a267c8aa88871f8f081c005cf310016229a7c8c49728ba45ac7314f8d8eee0d3420282749f071cbc3ab85b720f13b26764883e8f2b1e5405c85a8802b00548ae4f65802a426a7a8c0152a493d1600a94b89e4b0054a8c4dc7802a371a6fdc0151bf5052e00a814a833300540cc418d802a06326ffc0151bfd37e600a8df8822b005408a4e01802a38026d0c0151b413b1e00a94b0932700544c948b5802a22d2135c01504d53ae600a94ae8f8b00543e24e73802a54420a4c015029136ee00a951c9b0b00548e34ccf802a49ba393c0150e4d00a600a8028995715ac8604bff858251d218cc31925112fee8ef87150b511a7e8f2800d264906ae02e942f14f9029e35191ed27ea42ac05381ab22c2056c1e9934883571d440d592f3014e3ae434f91ed0b8241142ba8b248d3f06ec0df8fa11e32409a0d5c0a723da1704353869f00a64fd454590ab0ea206ac78c815b17f63ae47a88dbb2192409a5fdc69f27ea47b42e0882d0d4e2fea0d5c0a70d3e4fd48f685c1105a1a9c3518053151642ac9a483d322c206ac5fdd4151ce65224667868717fd06ae75c8f511b7606ac5fd40a7802a47b42d286a327ea42ac02987510446361465580a700524f448f081c528863ac48134cab995601cc758c84f208d36168f686a700a61bf48e090051b0a029435386fd238240142e28f250b8241140368f63015e236c9cf904a9b77411475c904705460a941488577202e409c8028d6d1b7601dc03d834904221cb47b14d8584ae47b42e085c50d46014c9fa90ab0ea23ac47638d8525e63ae41468289204e405c9ed8cd926913b1e052805700de32ac039806d050e41147928fc7208e3d8c80b83f1015e1f747fc904a9d63005412b85a50d46088c3bf828f1b0a32ac053802927a247840e29443204d36167398a0719b23d12655c073204e13dc7a24b0f80e64e22580c04f215d0806100941c92271454489851695fb011c2954ae38062016c046471f82420704021871e95a70a942014acb80924fa2560c1bf22fd2a963b882b71cdd24ae67c892b19d929f602e8caa812f0cfc031809694c71d6ca124a53808601bc0e080a294a310f42824a4b8c2218da523c1fb0c7218ec026874d0b8a14b2522c2f9230d28ce243847d07b9226614b82f71131282ea6d8f2083ab00540ea8006940f406c5038ebd05124022503c2a305163ac221dc43b06de11b24ffc5f5287527ce24a954c91eb415447a904493db124421e84da88330a6420c49dd899a219a4eac6df28f1273e7c493d5220d270e807906b067e3db24dfc4c52901031e84780c705260a5c13f90d0818f031c14090949373117483f4863898e218a4d8c1c50cb923d62f48f648f43413c2ef906c8987130c92447238e6a54e238cc38524f918fe83b908905123b1a063d0c5050a438200ac015018e281a314d097217e0a2c84345eb8a1a44ba2e9c2f90c51142624f82fb03d914168a991571531140e35784972aa1007629a85ea802b007400a8a4b0dbe19b44ff40f38f9642e200ac01d002a03cc363867915f903ce0ef917b0dbe19b458040158d5e00544f9402389a24a4200ac01d0046077c84880f300290b761b791a681e71b3c2fc86e912c2265c2ce85030a12125c4588e5f10ae468490e881110261e840798a7d14c6058431f40f38d9e1ba44b388892a9a257c8aa891b03b212e4a0f9551040a487c54c891101e6112408e837311ea22a416e84768047007401186c7002a1b3c2fc86e912ce22244b0899712be45540ef84971162397c2e9954d14fa2b4c571921f06b2273a011c01d0d8e17e4367801503be1ba44b08967132e2224011850515a6397a282c5050ba722c490e8aa48a0b125c458954d14662b8c225835909b612dc560402389a61b1ca848679161d00762e9801d0cda294a00ec01d002a008c5238503092e1abcaa6891f132e1c62011c6df0a0a142401147199162468472f8a51148a20446c247118d9e194e2fc86e88047065c329401d8ba61a14505401593da277443684c7002a13cc25485d3137100564f98acb138621b438c8711003a00540118723070a0dfc128810d139e09dc84e89bf01f63e347c28f830fea0a147c847239596270c43687190e22007400a87230d0a26c422e845713aa094c41292f51032401e861910904fe)) (q (ReplayFast.packedGroup 6 0x181c05187e32a791c86390871b0e261c9435f8a4b148636ba411c6d912ae1c8438d87130e4a208c1ea86bf0c2236bc5218638821705ec4da810b084e20b42298975141a4c6c4088a349487181c7a24a35892a3762506c17b021626d4416845312ea109c24a84db123e265c7e0497589665424521482d884e1c4c3928825105a2ab424a89751bb212cc25c950914f125d624a8dd9269a12cc25c950914c120b636c86bf149654a40e1947922d620b2085c10b12ea05ea4d3c6bd06ce125411184db1bb23d1ca85891f05f60c2ca3b4975845221ac6a59035107f10fc21a8ac68217042c112817b1d0211e47979509148626d4111883e821705ec74084792a1212ac1b3810a907f1af424a84dd1fda459a20dc3270fde0c7a0bdc17b136a25d4435883f1f0a106c11189a513de272c90f89ba934b12544639155061624741b384dc92eb3e144e589b502f63e1443589c508361af4111836b23fa44bc48f88bd1c22229a41fc71b0e4a51a441f92e6883712e425a84b714ba51a455741a589563fa20bdc9ad136a05ec22584d30e361c9443592e7107e25d4209903482f71b6c4358f8502f6112c0bd86bd092a075c38d82250432006c3928229044600849569007034a269c52e84b71bb2136ca858f471022204c48e891f117a3cc40968035025e0f947fb847914ae219417982ff018a46fc089883f121e42dc9c8887d07d20e520d2c4950a0a2a64561891d22aa487c583417b804a006c0d284950432269451a8a0d09721b5420d9007153250b462483a3123a247c0bd817f22aa22f47e3441b884e10d420d8a1aa00f1af424a90071342215427593ed097214149a28ad4a00f125444488c315323cc4506813514c104de55681371c553fde114822326653fb6408891f21c20f8a085c10b29693fa6114822307bf0f7ca2883dc9fa73d1c17d950a9d0308a41118e809f83516c4fa4fa790d64b9a7c2c6db29f93cd63688c489d030f740ad8e8095571abc52ac497087e49148d04a1190d6255a504cf3508be109c1118a111fd611b448f88bd132e282452a88a718b60bfc3428aaa94ab1a1452a4a1190d6408a504c22314222824453942f18b53cd6809884d203d3c9ea388f351e4d3d0611190131fda0be499e90350fca40b279ad42f1e3a0be47904139827211c49af4f1f871a4d7a76dc2f71aad3b3e3578e5e9bb3448426d4a2f83c228ba562caab06d62b12547c4cb044a08a40d08a8e94cb265ca724a43897212d453243f589b6247c4cb83f51486539452a43f589b6247c4cb88bd044a088c0eb86bd1e8e229c8c5850905e60bfc56388ab07ea41d26d7c6d90ddd0fd61fa8fd296272c4c56a86af1032397a548c12d2a51293e3579166945f134c8c74137826e3fa45174137826e293c5674a81844a088c84b954521c928f63dc89cf06720cdc7c24a3985b6491a003c4c7000d13ae40c8a60819f180c6d740078e261c9451c80cf2632001c51e84a5095213ac54088250026088c0108a911d9e1e7c009801b155a376440080a31db3162431e4dd98e360b2c978863c9503033c98c8a3d09521294767800714721c4c39288251bb22ab4540863c9bb31c4c39288250026088c0108a9181ca2a42540ca3d263213ac23080cf1472006c85184610e364bc43cf8800947b001c51c822704521234111873f9bb20be46ee4007a632089c00d80250452001c22e914f094a284454a848d03c2295c0d1873e800f4c640678227045228f4003848c947b1c4c39284a909d62094a3b8ecf1d9a2a042308a3d1f453b3e0098025038e0592766c2250446401a548ca9105fe0bec8494a919e6a0be47a040cf947221b494380ab095212940678ecd0e2608943928223104a2a44540910905f2430a766c225044651dca3a8f7b05f23b3c1449086819f1c4c00980250e4a088c0679151104a3b34a3b902305f23ffa766c2232212430c7e082f914792ab640c901495233b3476c90cb05063ba251cc02b1472463a314c225044618a2526c56920f128e62528a4d14712a1e76d8283218929361128227044648f45268a91150e3fdc7f587d106d20d7c5564a879522088c112923d0026089c0128a8704fe0bdc1b4900b1e3e2ab43e888b4950f088c112923d203a1f948114a4d8e261c944128819044a088c806901f04fe3fea51cc4a9094a1c4c39282231f4e28e45438a81104a20645264fa7895212947d380130042419499e4fa789521294009802509d645447d389d2949b407c5268ffa9f4f1c4c392882504463e9a067c2250446033a832c0e501561f9439282231e4e40b47fb947125762a441d99064800f004c00d802103be03940035009844e08a42538e25259212327fac81913a53b6614a827f1db13fa650b813d1411293e09a8a4e9d5f3fa4757900905063fd2971c30b25c547e625a84b7155d45ae38d801b23f127b6268810a827351ac8b589ec826f04dc09c8a429e23006c0108f10a90752d419a8ab0a90313348c7547790322a429f6c819142d28f65488a11026a28f29f4d3e927d951d640c8a869c0b38142365471a85e3fdc17b901ca85f0bfc17d8fea88370894114841aa02b205c5674fc5844a40041118feb044a48f413e801300360a0c759908d014a02847f88fe11f8a15440e39017202a019c3248f9b0e7a46629f6c22504463fb4801827f20254fa6112822328e2) (q (ReplayFast.packedGroup 6 0x41aa0bbc57502ee415a0f4c33504fe07a453b90670c3e41843e887e720d6415c2b583d68c3f09fc3ae85710eb2044472741e980ba234446b811108464b2c65493fb20d641842b587db20ad05de05a904d26ee3db413f93e71e560bdc33080630c3d02d613f806b016a05dc0f48ec10abe156482b904127ce3cac17b87db0c3e41aa0f4c17703d2155482041e982ee07a42ad905683d302d4035827f1aa905de05a806b04fe05dc76087bd20ae07a48208d5581664f9c8338f2b046e234408892cb0cc31f6c83541e9816a05dc76087bd20ae1634299827f1aaa198481982cb038a02a20bbc0b500d607a482b81771e5600dc39b83d71c4f419c53ec7d120d507a601880b504fe3f448358a7d111a47ac7024177806202d413f817711a229dc0edc7e720cd05de3b4806b022209840ed832b1eda02dc0878fc300ea4b5a05ad06102ee1da40f480b482ef158483040b5a0c2158479587310ed201ac13f8df51c4e3b040188e4f022212243ac8f6d065602dc08680751f9a05dc05a808c9c9f1cc496c4e278e621da413f92d91c2304449598ca91ed91ef63b4827f0f7a3db470890610e62353c0f4896f25663caa708c27f1fa241ac3ec90729c0b29dc66dc7d120cd198666d876900d61c7c46e893504c619849354e0184fe4d1c6aa806f014a028c16581c119b640ca6aac27f1aaa0b2c6fec65d0c8e33326aacfcd04ae40cc21083f11761336e8cd8fa4909701cc1b3822b04ae1bf42bf9061014a028c3988999059e07140338fcc87af29f49308b1087a309f41e8884920de336ca2683d7078e40cc8f782a51d810f46a07944920de0f44300c84b20650ca6820872f04fa1dfc2a88df7109e2124839903320de13dc7fe8285201e4ebc83583291eda37f42c1938b2656355482b8fcd07d20f3c79b85e300c2209c0e386191f4a1a948cc892d0cda24543004dfd8efe37f2194c3290efa37f63fb858e9bb71fdc8394dbd858a36c642790329b5f06ec0db8fa520fe3f322e7c1df0dbe18442e78d489b3b0dec8c64d9987a648a26cac0330ade4d426b8c56f284107a614b81e88f171b7c3c54cc3892a247448f9155117a451c0d981ea95b312ec56c4a4386ce290a067c6c5019d1cfe39f802a94a312445284519807a1462350c5630d411e2e0cb9382848b1e2c1224b138d7e36ba588c05d21211db6114876c8467010c1194b0b89a24f52525c6bf14952c1e15993388abb157479947418e824a5a57cc3b72a8d1e562418e008b8f171c3ca47af8f5e367256fc58325f502d613f80b484b7087412d4adb9d0a37f2135c7c904d5202625d8db088df11bc4044133807a04ca56cc36d1c4d2b5e12b8cc295ab055c7764acfa93a3d5a122c45f048900de01b8d7086ef0a641bb4ac7873645f2561c4bd1cd12abe22f8e4e95431b7c8ae8864952b05546f54a3d9c4253fa4d3c2df1b290cc63f284e5267906964e2833103490e9e1b38a3d1f260cd486e4331894e0d9c712879f00560cb61138229282d06964e2822704460d9c0d28e2506464534257813701862a544da41a5934e27144ec81a508f212cc3cf87b513960894009801b04460d9c1b689e91382125c35c8857155e268444484db084e0b34051843f1d02274a0d2c9cb154212bc25b89b5092a075c3cf82250446316c7a38995133e109c44381a51e6204dc1d383b1121e0cb419890870fa64202557c36706da270424b86b90f1a215c99e89a1084e3662550c3670f3e00ac8c74a958d7a4c0c4534a9188be3a02547c1811f9d29e601b922f247129865248ac9002600949d68a1e94af019c965906b257e4172314c2250c52295c86682852201295e13f829721b5290e11282230c7e09fc14a8ed2943740240034a0d897236f46c749a98d9e486a4d3c36704330894113821892eb1254a9b482d87aa1192415cad909762ac2390c1c50cb513ae24a86bb03d504de09b8ac889cf089411382291bb6139c808441d89da404210cc4d1265d059e22e8e80826f042c56b89b5026e125426a87130e4a088c4128167107e2b1c10c84b513e6269c48f9537132e04b43368b130dc628bc25892e309d6107438d8191039e18f4587947889d70e0c231416782162b5c0b38a8f0cda2b5220ec685142d059e4da81370c32042c56b8167109a08660858ad7136a04dc30c816709d61b4425c86b11352125410c8f35134e542ca9b8e05022e1a140bdc0611ce9059e4d48495043238ac767899513424554444866d2a9a2b545638a8f14c212e43688685040e451c03081171ff104de085813715ae19e45674137804a004c0b6810b136a04dc9a68b10826f2ab4389872510564ed421f84951556376453c84b515be19b45478b0a8217042c0bd89b502ce1c8409b8225045220b47f4841d044625d454a8a2929922b6a4bac495096a4b547f68dd8905b20b42258435143520b611282291fd2107623c841c826f042c0bd89b50e26004c0128725026d1c86085817b136a1c4c00980250e4a1c8409bc82502ca54a409b472182ce06944da441d907a10720b3c9b502f6042c39084b302ce1b6443588648e43109c24a84db1bb2247c40888bd132e3cc40969529026e3fdca2d94c90e41208e4088a908e432be45148aa082cf042c0bd86d909aa004c0128229044620f4a64886b08ca11a4411872102ce0f9423c88670dee0894009801b0446) (ReplayFast.packedGroup 6 0x3db47d2800320ae4f9c2c38f2b006a02c454491ed1d820f5c7fe40b1a7ce3cac05785ab0b92419c844889b12fa1f6c55d906a800701b47b68065057a40843a18fa50bc2000c3b5837101620dcc80780b527b23ff21b9c7430b9902c67d282bd204201b47b680650bc20dc4760802f0abe02c480782bd1d8240847d28df703760dcc5928ffd0396014c6a643718a6637dc2a8858b1d8200bc05881bb201e0224446888b23d648fc29e853b0df6191c03d88b327ca40cc7fe829324a9000e15e902100da3db47d2906b06e215442c587651d82000c0dd92e486e301b415e8f6d0bc20dc43a185690b9b0adc9b945699eda1784760855f17950dc67b6902120d60ce41b08b968203157c08042358fea3db482b8575046a0d7602c8089111648fc9ca92e5201e4b74835434fa7ce1f6c795930f20d504a67b6805900fe1fd4826864720ae158c2f0811392660222053c00d014e19743238b2c814f378467185330afa4c943fa93f5014e47fa036cfa5022601d4036807900ee3f34760904d201e04a4188d021057b1fcc8394129805e0a240be41139bee0d747fe91f3209a4f9480780531f4a0dc4760802f0376158c0949021057a338c6f091bd261a419c79582eb06220c242b4888d1116227491f926b0c8e1fd482b8d0b0b6a41ac069834f015a044c1058dfa8ad30174044412986ba3ff41b88ec11bee4f9480782891f4a06ec017805d02fa51042b18fcd0c8602344458111162241ac144805d011a222c08892e907d23374195933b041a082c3e8836700a615a416081d3025115a60888cdd065646f498684ab1f8638849ad437180a60b0c2c58e3486bb3e941ae900f241240841b8905727ce4ddc2c38f2b209a0f5c76082b7008e38d21ebc2950376158ca9581da86e33e941ae900f241240841b883731d820adc02380a486e7020414a857503762db459282b503a50dc67d29209204200ec2a8858b0afa3b0482682950376017c20b88d31c4d0d7605a902102ee0b1e3fa9056835302d481081ab1d820a0c018807500f23f340be904c82ef02d4810817720c206ac760857502ee418405a902103563b040d482c7206606fc141803100ba0234446888b23d648fc9e1906f06e23e949d2857d209a3f0c93680b706b90dc60bb9061016a40840d482c7206606ac760803100ba0a0c0df808d111a47ac1d882390e6e0cd63f49066846b47cc82641a9816a40840bb906103563b04141805d0aea08d42be904d0352190c935893d11ca225466e8ced06564a2c79541a9816a40840bb906103563b041418031046a15f4826817d1f9a15d419a8fa5024201746fb8371111633b40468f2b035e36bc63092930352132c8c74371816a40840bb906103563b041418031046a15f4826817d1f9a15d491f8fc3025249b405b81af06bb177c795906b2a56336a19ac0b5204205dc83081ab1d820a0c02e935d111648fc93685df05fb1f74835423582ee418405a902103563b04141857516d906ae03682c91fc105de0d58f2b046a3b042b9806d016a408402682850eba1cc43c0897112de47ac08892b3209a15fc05280a3058a40cc916925102ed08d60d58f2b016a408405b8c2b20ce0a1439880f11bea00c42bb8cb11e7e25c44b7832b23d6044443f823905fa0bc4a14835d209a01e494541ab81e202d46fa82351d8201742bb8ab7035508d611a8285209a01ac3988d5120d602d481087e120e509fe0e08fa4846b011c05a902100da15fc0c1cdbd014905de7d281c11f9902d61eb904102ee3b0405a904d04fe3db40c1906b046a415c37e9061008e15cc425427f82ee3b0405a904d07ae410437e90610afe09fc19a8ca91132237c79588f722e60dcc17c9066846b05dc76080b5209a0f5c82086fd20c21cc413f8adf016641ac833833705f215a47b68ca911ba237c4bb91eb11ee4c2453b823506e21ae401d92fc8ad305dc76080b5209a2b7c1eb90410166419c37e80470afe01cc13f83670456095c71a92ab059e028c9d187170e16071c0e2865f0a5a3f343088a572692291446e43d787ae173482b43d787ae3db40bb8ec1016a413413f856920d6508c2a8858501aa418485a8f2a8ad30f5c7b681771d8202d4826827f0ec615a406a8f2b00823f6c83085851c0115a605a904d02ee3b0403985510ad2478c83045cd87ae3db401f81771d8202d4826827f26ee2b7c830906b0b9a21fc8f589710ada4d4a2e6c2eb05f20bdc8338f2b0b9a4ae21ebc1771d8200fc05a904d00e60f5c82b83f3265a41821ebc1771d820f5c7958063066a03c428580b5209a01cc13f836704ae160c56f8e7f20d60d849658b9311ba47ac53b86ff20ce0bac2e68b9501d614345cc8d4927450f5e031873d02ee3b0405a904d04fe0bdca1f80af11a229e408885b32596415c0f4cadf20d505de05a904d006205dc8208d5520c20f5c2b5905726ee07a47b643d79aaa41840bb90410e7a00c405a904d04fe07a47b6937720ae0f5c847906b0b62336a6aac17720821cf401885711d111ef6833906b0c3f1f5482b41778062017405a904d04fe05dc83087310eba187c9658ca920d63db4a1185511d11187e01888dd022247ac7278d5f14ee1544795917320cd05de018805d016a413413f857d02ee187c7b6833527f6223444591eb022229dc13090670df645cc9578f2a8c3f02d4826942307ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1974323854d201e2c0415580a717fa0a7c810417d8002060c83081291ffa4f6c819857d274a05de426906e8253060c8308129209a15f49eb900f02ee06a48f141779eda060c8308129209a4f5c80780b520420b1c0c19061025241349eb900f016a408414180310aea4e1417e41298062060c830856302ee0a5414182992042403c819920911663db43fa8fcd20ae06dc094835c82ef060c830856300be14cc0188177201e05f47e68647036e0234446888b23d648fc7ac853b0ec241ac11a8f6d0bc20d3c82b4235a4123814810417d82ee403c1128001030641842b1817d0b5600c40288121116601ec81980291aca0dcc056888d111e41bc44e8915274a161c82b82351eda17842ff4235844a482483f902127ba3caa0bbc001030641842b1805102ee415c9f385f11e56419c39b82ff195905de018817682fb00c4000818320c21d0c02893250a5a41342c39057046a403c141817782fa1da47e681011eda01d40bb42358002060c8308051264a4134383906f06e640cc3a1852d0b0e415c29886190aa200c415a88b31f9a197432381b707520a548109209025208d21d4c1b700be2b8c668888b112248fc4a8853b0bf21a221b9c73b006235941d9829928310dc67e6907f1ed9079e1538f18830700044278849206641bc1ea8635104d04fe13e82a324ae408201dc001274a02ca017c7511e31000e3f0906a80030004810800320c2079c8198183000641840009021027e41340f39033058a00ec7608fa5005e37d4398829d06e2403c02e85dd07522234445817123d604440e5823904c60e8c1f4846509da41ca1b8c00320c200ec760829d0e620004810813f209a079c81982c51f4a15e4017936b1f9a016c9f842c58eba1d5c807906b00fe0ab492b41e78006213c830413f800641846d8800320c23e9401d8ec10002408409f81839ffa014c66c80b2827f109c02f875b0a6606ec2bc802f1bea1cc414e808d111a222c83991eb247e13b411c93071eb20e8c32383a9201e0ab4207846280770004810800320c23e9402383711ffa1cc41b98183209a1d6c427903320e60b1420484ed126a24e449e88af23d622e4472803b1f9a07149b18469201e0fa414292e8807700ec10d811700d206cc324934f21160fa40568463074608ec09f82eb018a079c0728f2a8813000c830875b008e3d648468fcc87af4b1c8074183800641840009021008e15fc0c14373808e0004810800320c215442b0904d030701cc0c14371800601b48304339821a082ca73406d858236c2000c00320c200040368ffd04ee0b0627b80b284ef36c483040b3909241ba000c06d1ffa00047b6800320c23e94760802f016609dc826857900f23b04807805d20c20a8c3a882231d121cac04590671116044479e875920d60cac3e987750f2646fc08784d3154109de76080b3201e000c83082a31f4a00bc2b282c120ae3f44744906b0e5609dc83342c1800641842b280b3201e3e9401782c120d61f54aab906685831d7419b8f3a857b41ac13bc7d320e502ce001906100da3ff40298849109e41bc81982a71b3102c6151802f0aee105c679808f209a3f340dc93f9206501b60008f6d000641847d2803b052e01b415e90670e9202c44b891eb1abe21fc79582eb009a174494440b19d82418414b80b301624132059c0b5201e418414b822b06ce1df405982770efa01dc1128f9728621e4c16b8409237e1f4c55042bd9d8202d48079061052e00ec115836714ee235c8f5842312e202c4826877d0166509480d87571f9a41ac7cb8fab286102ce2a892aa81631594531406d816a403c830829700da47ac4b880b101664132058c077236901b614b8d5f10fe29dc79582eb20ce174495c4001800641840008ffd0e620a5c03680b11d8215fc2c4904d20ae15749668d4e816301b42a880011ffa000c83082971f4a00ec02c93fb1aba02c444684231e56419c8f589730e92174443f82eb251a09de95a906a80db00047fe80b5201e000c83082971f4a00ec036906714ee47ac4b8800320c20194059c75b0ac25092058c00320c200047fe82971f4a00ec53b88d7084615e49fd406d80023ff405a900f000641847d2803b00da0ce4835877706560a5c39883670e9245cc79580af1abe0bdc53c88d70b56108c296800d008e09dc8e88ec105ae33cc2078fcc80db01b4833917311323caa036c29714ee0be43af4065a58e4132000c00320c23e943a88065000200d40178f2b1d8201b48078ca911c624ec058904d0aba415c2c485ca80db1d440298df7055201c454980ff215a4134833877720d617a455d8d051306154449d935880cb1d44029800320c237dc0368ec101660aa40388a93215a41343bb806520d617a4682855126b2358449b8f2b12fe03fc55d9066816701b47608751000641848078ca911ba238c44e893b016241342ae90570b1202cc8f685cb20ce16ac79580af211102c600190610afe36c415f949280db000c8308fa503760a8c6fb88a9201e01b48269415054e36c2036c06d0aa20a8c2d0888b247e555c972855d0f7901b615185a1111648fc454900f23da4b1c82695570aba419c2e4905680073e940368f6d057a4084001904d0afa1bf4760802f27ae403c05a82891ffa014c8f993f500fa18647e681b1022e097c6799033111a0b04457936d2619000e15e902100da) (ReplayFast.packedGroup 6 0x3db4034904d26ee415c2b5837680d3156478d402d80f61fd4016406585320d92016c06900ca3b040009041005a3e9401e902101a23db402c80fd126222542b7808881fb01ec0ed80651d8200b47d2800120821cd4a0e40d180f601a40328ec1000241040168fa5007a37dc03b8f9726ee41ac826855900be034483388d30e463ff49ef8f2a81a31f9c03dd05700ca01ec8198ec101a2408414f802d00d2074c58c40d1805a3e94000904100ca3b0482b856b00f640cc1bb8ffd00d200f49048de11eda3cac02c80af0b66022444691af113a14540688703026501ee0328ec111663f3402d8001208215ac034802d1f4a00f4044888d235e32ec837807b1e564a947a58ffc80f7000482085b319f2144c7fe861907a6209a034c0651d8200b47d281b9036240cc4598fcc80cb0004820802d1f4a00f43b88df723823ff40328f2b00d23db4057807b20ae16cc07e9021275e41ac08080d305fe0cd2080c5b30e7a22844bd87a9066903f67b68f2b20ae000482085b305ee16bc44f892d0ace33e203dc58d0fce419c17f8001208216dc01e85af1142235c95b8af920dd01a60328f2b000241046fb91c11ffa1cf40388771005a3e949048f97204241ac03490570b1a1f9c83385b7268225ec49792b70a3241ba034c2f7000241041ba810080cb00048208df723823ff439e807113921dc473784c907d200b47d2804101fa01949048f9706a222d47f893bd014241342a881891f9a01a403d40fd8b1a32da032cf6d00e2415c03280fd02034cb482640fd9f9a018400090411bee47047fe873d0ee239bc1f4802d1f4a14cc2a9807b8c8e4662032c041000241046fb91c11ffa1cf43b88e6f00e200b47d288b320664e84826855319ea466c4948293247e40849988057a75e41aa016c02d0c86015c76088e70466191a02bc05720ae000482080330ad601947e6805b00f63ff49ed940f206641bc0da8739011222348d785150b6216cc833869b1e5501ee000904100ae415c2b5807b052a40849048f6d02522ae482685e1022501ee02b905700ca3f3402d8001208215ac01981a90115019601686430ee201ec03291bf2099019645990330ee2386c0be800100ae0204299859100c900b601680578fe241ca016c001208200b49ed8ffd20ae03f4a7b89c915723db402b8071209a178476085590a76040449a8295235e4084655833481fb00b407e8ec100e2010c0e380a081fb415c0009041005a4f6c7fe873d007e22cc7e687711bee016c2b581ab1eda48246ea83512042101414a8037011632cc795888d05d602dc02481f101f906ae000904120ae15ac4598fcd00b604a4810829519660be48338b710bc629f2094c001208215ac1a6906b0bc6044e19a85b11eaa4302032d057000241042b58b6c805b1dc40009041206600b4760812903563db403290570ad6044c0be8b6c82270004820856b00b200cc55c8e1b209a3f342f081b5022501960d58f6d025200b4760903300ca2ae4826820f053e08d2032d03302fa083c03242358fea4082107c0012082156401993fb111648fc9988660835704a40168ec1206600048208df700ee48247cb94f716024084835817d1ffa06ac82b93770fce4134833855900be1d8451692410a7d06ae7cb906b00024104019856b082e0192094c02d1d8240cc6fb8129209a160403f8ab9160205f47fe800120823b0482b9055035322348d78cab0307419c3f29072825300b476090330ee214cc09494f71392386c13a8f6d1f9a083c0da81d10cba30645fb80fb186504a60168ec100be15448198001208237dc0be812900ee48247cb8b01204241ac7fe87610e7a14fc01b89351e5646bc8f58aca825340cc0168ec102fa15447b68129020105f66fb8299053e3ff4810804f237a4c341a483c522e104a60168ec100be15448198001208217d4094853b126a24f48d7889519ae3594837940f1ff904a60df805f000241040198df50bd217942f3906b069a408414f90551ae22234445906f235e47ac91f940f260e3ff437d88d30d4a50fc30d891282033db4760805f0002410401990570bc224cc045402d846601c44e4832b0ee239bc2648df723823ff40219033044a00048208fcd083e0e7401480ad005a15442c6858520ae413403481011eda482405b90211e560a4c06a41018bc24c8429d403b8fd24082016c043277900060168ec1030641840009317201d0006000818320c200b4760858b0076413412b806b0ed204043208fcd0c8e04a481081ab0fba3db483589c3015217a40e38541206624f41f88f14825300ec000818320c200b4760858b02021904323865d1f9a02d47fe93db20660a1c56b4101830641840168ec1014f0b241619021016a3ff201dc02d1d821bf42bf803b20c100b60c19061014e3f34016904d00fa47ca016c001030641840948ffd27b640cc6fb8051014e3f346a6900f051a017410e8121037e088c0968df509fa158c0808f6d00ea41fc00a8f2b015a02f4016808f10f22b04a20888d1116190c322889d02224ba41f483ef07d606b443d820d0c5e50242d580d101a6127c16d8476820304a47fe818320c237dc0008051014e3f346a6900f0ed2158c9ed9033051a06fc0be90211bc21fd47959057005a04020bec4892866238a053c001030641840948ffd27b640cc0df80811bee05c40e8817d209a)) (q (ReplayFast.packedGroup 6 0x4184195834d0eb2403a001c07b204225c40009041002a418439787810eae000a03dc971111a0004820802d1d8200cc00a906105464d4c9fd906b1eda508c201904c807746bc8f58ce10d4a1bfc2d5861905d61eda016c01520c200b4807803b056636c201dc08b2042019403d801520c200ec6fe91d91b61022e0009041002a4184016900f275e41ac03d82af1e5600e47c1906701131fb4839407b805a403c00a906100f63ff414d9033160e3e9414b9021007641343ad80012082249c494923f1eb23f340e2921480f700b4682900e80cb005483080012082010402180451e563e947fe86251db500ee1eb802d805a3ff400a906100760a3c1609032807700b47fe800120820054830872f0076419c3df902100ca41346c0906b0c3e0054830875d000241043978d4f12de55947088f2a80cb00b47fe803b20ce1efc810807b00ca3db203dc00120820054830872f07e6018c82b899903d10196039802d1ffa00ec83387bf2042011400a906100024104397942320d626649a9806712e23f348d78cf504fe028a01dc02d1ffa088c00a90610eba0004820872f0f0225c44b791af0222312c795803b209a524c15d82bf204240cc6548f711eda3f3483f89271f4900ee0009041002a41843ae872f0f0225c48d78c4b1e5625bc0168ffd1c22408415d8b6c805b0054830875d000241041429397002a41841428001208200fc8f5887f235e1c1401687a720cd00b605a9021002a4184142875d0002410439787d70fde41ac82b8a9f012e3cac7ed8f6c802b00b480780151ffa02d418840379efa41aa00ac0151f4a4f6c03d401580ca1dac83580151d8200dc7f1904d008a00ec04490570b1a38d43fa8f6d20421f9c998914120cd0226032876b20d600547608fe3209a00ec016900f000241042ef926d126a46bc7ba85b10b66419ca9d8f2a80cb005476080371fc64134022803b005a403c000904100ca4f6c27b8fa520de32ec494923f24d642343234065a066005476080650b1a415c7f1904d007600b480790730fb21fcc83590210bbe0a1c1fb407ba06600dca07817680cb00dc9bc403b802a3b0400090410aa215549a3904c806f0054760802d014e403a00ac001208215bc016900f00760054144807a802b0004820802d201e00547d2803b00ba080439a8cda802b00ec00a9033005a403c9ed803680770004820803b20ce1cd404480652041022600a9033005a403c02e800120820a2405a82011ffa4f6c7d24065a0d600ec83387910002410439a802d201e1d8c00a903300ba00cc10e84fb1bea01949ed8ffd05060224837862319ae365467b8929126206dc088887511020984131880504720cf49e0890927190226016900f002a40cc03293db1ffa41ac01d90670f22000482087350ec6087427d8089100621d43fa89291956415a044c3d52575019600090410076419c39a8fa5283a24c444a802d201e01740009041006606ec044403b805a403c0328289007501968358015206600b4807805d000241040328ffd27b63e94100935d0e72222c837811107a62c443a2902080cb00b480780b5007500de7fe80b500f50056016900f000241040198037002a238c2118d66806f00042b79040802b00b4807828d00ba0004820803325fe00dc7fe802d201e0a3402e8001208200cc00a904d01163f3403e91e519ae415c83780d10df61cd413090670fa2019483583db16223e948108f751bc216cc79540d18002410428a8cf50b6216cc7d290671e263caa045c015209a00dc7fe802d201e0a340009041006649444ae87630a2a41ac3e89067189616c479590571bc24ddc810825f1ed90056016900f051a017400090410066493400a407b8fba4082034c0750672042200ac02d201e0a3497483eb07d2337419589551f9a00dc7fe926b24da190c00a90670fa2270c6d4933a802b017400090410066087439a95490a2a00544468d6680cb00b480787450fa23a0c81040158da63f341118001208213ec6fa850f19ea3e94045804f10ee02b407a80151ed900de016900f051a01740009041006637d439e803708323e94032888d111646bc8f58111247e338435286ff04724f0c35983a5075e01a482b807b26ee413466e92e924d649b416d83ef0c1a1b4c2ce835280f70bac000904119c216ac352923f022200b4807873d043a13ec6fa8f6d00f61f548338c4b05e21e94795926523ca41343b48cdd24d621d419d860d1232201a045c60f023e23ca03dd00f20d6270c9d340698002410467085ab005a403c05a902100ba00cc4958cab1e56419c02487d1063241ac9c28f6c80cb00b4807805d0002410401b828d0066022a01bc02d201e02d48108001208215ac163402d8002410401682b71d8215bc0328fa50002410401682ab1ffa1cf415b8ec100660ad481982b1204209f41128069209a017c01b8f2b01a222348f58f5300f6419c82b87d1082e41aa068c001208200cc9fd928f06e101ee0009041005a0aac7fe82b120420adc7608033056a40cc7a981da80d30004820802d056e3b0401982b520660ac481082ab1ffa01a444691eb1ea6060a034c0651f4a0004820802d056e3b0401982b520660ac481082ab1ffa09f411293fb251e3db47e6937720fe415c06a8f2a80cb0004820802d056e3b0401982b520660aac7fe827d0372019446b84230b42) (q (ReplayFast.packedGroup 6 0x1c4c392822313a620947fa822d1ff500f62568a908077276401d89bb06563c4201dc4b7092e0d9c26e891d22aa487c4f740378d5e44ba019ca030d0a26b2016c225044618fc5218a86802b029475740119516013c31e4003822e01844394001802a418400090410ada00540088001005a1654001402d806e408400a9061005a0b146d8402d806e4084000904100223b04019802d002a418401d88dd11c646bc2118e9b109e1a048198097011900ee00a9061005a0044760884920de00dc810803b1eda01e401e808f035e06fc0db81bb20663f347d2809707aa4dac090900f0eb2098c19583e9021a043c8fd800f041a19440b58d6b254100f60009041005a005452d906080770054830802d000241040088ec1109241bc01d8e9b0c32296c0088ec1005a00548308001208201646ad8fa527fa250479581af037e06dc024903325a63f3201dc02d002a418400091a5208100de01b900f005a00447608001208200cc01d897308464fec7b68077002a41844b891af0e0a16ac8f582251bee00f46258a2d1e563ff405b9271009604342678dff24ea03a41a884af091a049c0918695042500f60088ec10002410401d8971235e419c66b906f0e8e00ec4b891af0002410400a90610e5e33d47d2802d00223b04019897308464fec7b691eb006e403c112808f20ee36bc8198f2b03ce50147fe403b805a0054830800120824d4c8358037201e0044760803b20ce213c819803d00b2016c7b68fcd081e50c201ec01520c22124837884f206600dc80780111d8200b400090411ab63e9401e8ffd0e9e079a01ec03305f2234c3408d5680770054000801100061f542cc403780223b04000904100660054830872f1d11004600a9061006e4084008900f016a01b47fe4011806e40840168003002a418400090411bee01c400887550eb641342c1905700ca00ec83385b10ba63ff415490ad0e9e02ca01dc01520c200443ab82bc80230004820802d002a418401d872f0f0200f482b95651e5641e42d68971235e145c35991eb0b5601c401b90210006163c424861b19ea1df48378fa501a23ff437f82390e3e3f6c17a82ed1f9a3db413d8011013e071c5a59033074a07fa008c6ff05d601040088fd8807b0004820801520c21cbc4b891af0a2e18644b7923f005a000c2c1904d109233d47ac906f1f4a3f340e0871f024223647fe403b802a41840009041007a00fc7d28ffd0552503c837805f0c0100de016800120820054830872f0112419c6ed90570b6200dc3c08a4d2aca25c401e803f1e5646bc7d28ffd0626144473d862320dd00de00a90610eba1d5c02b900e805b00dc833802d00763b02016c07b201e09f400a90611bee0a8c152829d204240cc0168ffc8077000c00a9061000200ec7fe82970652408201dc03720ce01ec8078071007641ac13e801520c237dc3df80ff0e960114a1c90211e56094c856831b061e0a843be9033209a3a1c2028d611b660d5c7b6407b802a4184148828505163b047fe87bf204100ee00a906100f6408401d900f05220a1476087bf1ff900ee03d902104fa00548308df7007600b49d78ffd053a3b0203dc27d002a41846fb82a305160a5c1508ec1201e3ff48198045063609e201bc01520c200dc81082a3052e0a847608ffd2066017e27b906f002a212483040378006000400a9061006e403c148805e806f000c000801520c200dc7fe829d00bf0ca47604037807609f40009041002a41843978df7006e495c8358d6d00963cac62585b7125a25e498482eb07a100ee00a8276806f09f400a9061000241046fb8017001a01dc038807f1eda3b0482682a520660ae401d831306123cac7c68037189500ee15c824d04a20efc385870d068e09d41748404805b1d2c18a8ce3049e003c00683cb077e46241a3871505d210141394003800241040168ec1011641bc00191af0076419c6258f2b00be0054830827d054a0a7481992a51ff9017e02f904d00f60004820801520c21cbc3c089730846000c8d7808b20de00b476080331d3618649fd8f6d286e4aaa01dc03b0fd641ca045c02d1d8200048208003235e335a03dc01500f6418201dc03b20e501ee3ae83d6807700b47608001208200548308033000646bc38290570b663cac7bc90670116017c82685ab1d361cbc03d906b0eae1e044b789730222108c9768f6d00f202dc01d8ffd044609540258d7b063a03b4810814b1e7a3e94058900e807747ac0009041002a41843978239103600ec837408b802a418413e80a680f70004820802d1d8200cc00191af002a418482b8f790fa6419a02fc01520c20004820802d1d8201ec810805f201e0a44201407b802a41840009041005a3b04151840280bf00548308001208200b4760805f15a640ca02fc02d1d82017c00a9061000241040198003235e1c1439782ad00f641ac6ed90571aa216cc7bc80d480f70ab40168ec100be00548308001208200cc00191af0e0a3e5c7b6808b26b224f444a807b00024104019801520c216cc7bc92ed01ab3cac83380a7853a03fc7fe408b8bc201ee3f19056800700b4760801520c237dc46e893500f64084001827d054a0a4414e9033201e3ff4963904d014e41ac09f808b002e0034a4782b90f321012053cdf726623db41a5807726f635b204bc05d00b6403c9b58fcc8007000c839408b802a) (ReplayFast.packedGroup 6 0x59498594a9229a360c06381ef14760334541420f8a5a292a0dac6db10d653cc75d89e3041e26f44f889cd0bee06d2113c2251d7627f44f1866513ed0896435948c8447196410cc7792555085e33f89ae841f12dc25c8a5e84031c342d441ff89a603420dac0fb036907e62a784fd209d03b636184af118203b426f41f1834220f49f141e9872e114c6a5411f8a36047c4088d892a621e7c71f922483cf10d4a1641dba43a1e9c0dfc99d122e16fa0dcc6dd0d861bd20dac4fd09fe1b5c8ee82068363450c01041ab83b2140427f8693119e08120d4c1612a51069622594d28333205c8b3418d892e076428084ff122224744ca8a99109a397a0c4c83d0cb9060e2d2803282fb1b84a3c4177894a49a20b5c779161d059e1868daa829720840a4c81f004104fe03b821682731a14611413785be11ec1ce83211b3a012c00d4133887e04e2094c4ff0a0223f2093c4c9271d048e28d86c502aa3ddc04593b30c2a184c01680d9012a04863c18598823f1b147159163025a267c73893b2822710d421c842f1839042e24b8d9b1cbd042636e808d0425040623982f305de03fe70581ec81fb006c0b2816b01ae4fca07ac4af03f1001e0038aa081db001c83f4095800e0252072c00722b90356003939e81a3001c4c940b5800e2bd2059c0071ec902c60038f50814f001c79240a1800e147204bc00710150236003819880f7001c0c64077800e37fa038c0071b4101ae0038ec680cf001c1354059800e3ae2029c0070f8900f60038e728067001c0a4402d800e36ea014c0071b090096003895a8043001c393401b800e00a200ac0670ecd004e0298d98800f0054019800700260fa47e28007011a00f2009c007011a0084019827d08d1001e00a82250066088c06380250fca008411380130892110c2268a17000e287a009c0210026006c019827d002a02840164007a29a001a010c0150066008402c806b27d101664ec8015044a00cc1118021018e009400384a70fca3892010c08d13b20094019827d00e21fc438d87e5012e01641118015044e4534009802101ca1c4c3c780770b16175c035901d00f6282c5c14077811a27640358076813b056c045409780b21c4c3928229044612b40a989491cf901c600a8033044a088c91e40598066023402c8070811b009400a84e51435022e06786a324610226116830080ef00cc00a822504463fac80082831d6501c6019827d08c60fa401980151f8901ae019836f0349009600a8071007a009202cc015034a0dbc1b4821915610096019827d002a1c6c3898225044e088c012807700b201ac2358469079a38dc3148f7b080e4c2c3c785850816197203bc025006609f400a871b044e1c9402c806b08d60f541e68e371d9a3b24420910a80d700940198015044a088c0e38f7a80b300cc00a8a80804b00547d88033044a00541118f7b150218a4866909704fa1c6c389801b004a1e3c97885510b0a43bc87a8f4b00d61da4494923f1eb214fc96f8fe50c86442c0e29312806701dc019403d834a0bac044403380b2270401e803280f700541118f26806701ec00a8225044e006c11180330d86022c04484af11820c8499b86070fce39fc168408b802a022c9cd8f5d13de26ec07d89ca811700544f64089802a0864a5b403d9382016403d803d0112472c3898725104a005410c94b71fea407a044c71313820164392803d104a005410c807b044a2ab49cd901f201a3dac0d282eb290501fe36186f080f7005400382eb034a129c71290230662286a02cc01500e226d44ec84951382016403d807f002a004c00d8025044602240b2813701160694175873f096228bca4081a3107e0fd2045c495002a088c7f58f9b07620edc6ec4089892a01fc00a82230112137448f830b092a01fc04484dd123e265c00a94ad1411022600a81a505d60dac10c8ac50d0a285203dc07b00ff042c4ec407b93b201644e08015044a088c03d82cd013e280c34189e080f726d424a845f084e136c48f8997231604da03bc0150042134c37182191b8101664e0807700b20054003821923f220aa02cc015000e1c6c112801b0446016410c8ab1097e29a4a8686e315de46fc8af8aeb00f61144167878d15ca14d48028333202d01ee50f8a49002a08940098025159229840b2813506663e6202cc01500f6086402c407b896e28bc371915f00f62a3450a844b002a001c25884511e8101ee00a821880ef01dc00a82eb09661c6c3898725045206946ee8dc7258204da03bc0150966286a038d46d000d01b6765806d21b20a0c783406d853a0a1476b4065a30e47f202fc4911419016e7ff9063050a404202cc4b70972297202bc6bf0c0e1bba027c81922cd00fe36e8f851b8100ee4359094802b00541c383851382271401d803f13a608b44e987130e4a088c4128ff50886428201fc03b002a0e1c4e082250026006c11184a5007e1fcc0b380a11d8900fe00a84a500760e1c4e0837f139613cc26089d704b2139a01dc015070a004c010803b01ca27141c389c106fe272c11284e309d213b401f822d13a6113c4eb8259231e027417f8d6e807f088c707918e8077005425481df065900561b3803b13960dec1be89c1138a276411280130036088c010844908da247c45e8997116248744fa89e9007e32d44da80e5114e316c17f879f1ffe381c3f98014807f)))) (q (q (ReplayFast.packedGroup 6 0x5324007870f0dee26ac5eb85310c0e2f848d88bcf102e17aa019d09d016202b496b86e322be00cc5dc40d585be39b2056c6bd0d722d1c9e68bd6806712d421a818700ea082c0f080ad1736041406a827b123e265c24b942d23422f845d58033196a2d1ca8580c3096a10d4a16810b10ae46845f088110f3e2eac0948b8914522f5c29385da825338bc6d19170815b10d4106818f00ea082c0b880f1065604347018e21015a063448e812900122dd20c6c9f32a9a2d1c24894d7175504a600284b5086a247c4cb8497285a042c42b91a117c2204440a88130f3e2eac65a815b1afa117c5a38b891bbe400c79187a305b6032c487839304b5002648388ed096a0db412c8474800b098c33689fd025207e40f882630d0a134c00480050d6213f427f82270d9e06344a186e901e2259c9138889046628820c6c263044e1b3c09484d30bf254240fc82630d0a0634513422784c61a1409484d32a1228aa0fcc2630252134c12941ab8ef208ea0c6c0050946098c35881d70a0213fc48882271176257c4ca812d114e1ba48b18857018617d4408879f1cc104a60c68263025219b453f4129831a00245358263000a04a4114868513e6283c3c58a668253063400282630d62075c28084ff111229d43678692801300240c6800504c61ac40eb81ab148208a4308868314da29d43678227025204b44b09231052906ae0d584c7031a29fc37194c70356063453f84c70dc6084c43681f8835719b41314009800a098c35881d703561b3c09489610ca6001425182630d62075c27f850103561b3c47f899f10ae1e7c00486931186229c0618227025a458c40894e90252258437485f523fe27aa0d5c2630d0a28aa0c6c2630da2001435881d70a0213fc0d584a30d2623fc09488cf1186267c4b081ed22c6215c37480c31cce13e43cf818d0bea2bec5768e3d10da2c14a79921f157d06ae00281d709fe140413186b10da223fc4cf8293295a06aa149c2630da204b411341ab800a128c00281d709fe140413186b10da223fc4cf947f000a098c35886d109fe14040eb8693118607b406194e90252258437485f511fe267c8ff8c5b000a098c35886d109fe14040eb8693118607b409489610dd223fc4cf85b5031a2ba40d584bd15ba40e414941ab800a098c35886d109fe14040eb8693118607ac47f899f035605c40d98a27039a1174149d18b1599063600282630d621b440c642738dbe11e423f80070f2e219a004c00904c509ae3a6852884a75424004423ba37e153c03c93b0844f00140eb850109fe094a0edc49503021b5462441bf826a11148bc4167897250b20a0c0b90035031e4369222800b031c0028a0481bf02644b280930035001600289b680f71244aa6403d81b2037c00d400589f613fc357800500121b1c65a8685143200f4341866d23424c7c26f8a25146e267406184af1c46245c5098273144d00f60048cb50d5e140427f8a190d0619b48d08a25146e265401e8a0f03b232ba004c6850525001635784fb09fe01ec33c81bf196a535c0618005133a245c13585ba800b19e40df8cb502a612b40ed92f515c2535c03d85ab035e1abc0ef8005281226e41f18aed084e125c96a8923160a246c3884005874613ec00480050e023e7c81f81410c62235c420884d208648740009025154608ec42e81671fdd076e33c81bf29ae030c65a8153095a0e8c03d85ab035e13ec00480050e0220441138de31f3e050431888d703b63b3c65c8aed154608ec2638fef062646420edc6af09f6140427f8995133a244448b86e70b7506fe0df881100f61abc27d84ff104e472c0fb94ff091e030c42a899d122e16fc4a987a7153906fe03d86af0a0213fc33681bf15a2076c8d08819232e267c6f88a7b0da223fa0dfd1cb153653fc71880c315e22a9c3d381be844f013493d407b80f6076c8cb82270da208a633c8a7a844f465c0d786af0a0213fc33c8afb04522b4453d82972341076e336829e80f72a6ca7f807b15d2173c578866b02462b9a03dc1f7091e0554357850109fe01ec0ec86d1097206ac4888171123a31940e6407ba9fe030c0fb847923961abc03d9509044e076a03dc1f708f253fc15093cd01b219b453f86e300f6084a150c66d15fd048e3018122853f19e458642998852042a14bc1d929490a563298a70807b1b84308814d02be0a546b5803d003615140be42958dc2184436381df0422412c9ab803c852719e4518428b8d8e4562143c4d3107a39aa141c83d161509fe90e836b27d509ee24b954c837f13ec27f81bf2795076e27d84ff14b2076c538427980f64b5a13bc46f07fd09ce3d385be84d717e45824263818e2812130c029263d097e3e5837883e7134c3718e2103e5094612c8400818f031c12889da84af21bca464251a99a21bc36d86f30d82094212ac3f91301094e79886bd12b10946128886f0dee27ac4db946d242e271c06681ee84a3276c063d4c9018e27aa11ac91f2a9908ce4f98a1c84533f7465a8a30844f173ca7f4217932e22f4798882322c506d636c92c482cb151c2a4870b001a14b2063c22710d63aec0da84d32a12278c0b280c71625059610b89f6818f3e9c41c886b01de1f0c41a802109a6542436d94f32446380c6cb81e10b563aec35f86110d524844007801f017e46b40638639004a54a2063c6bf0fb61f8c3ea85ab1d76) (ReplayFast.packedGroup 6 0x4b9a001c0050005002e002800a84b7001412d4293800a21ca131c0050e11094e002896a849b001443a423b800a21f2119c00510ed089ea0692132579083635e8d3883e70dec4d3418d9ae63c5c6e7416f8d9e30ca09bcdcb1d9104262198dc281db1b3c65240498d86511426f80490996042405b92e081c7016409b40b5918e2324455890b07f502b609a94d8806700cc05a80ad168d02d60c68032816712ac11e839707bd00ce0198be50d9e2f72019c0e316be00cc5f286dd01662d1c05a86c3178a134c96b909d01da05bc5c4418d81c62d7c05a8bc525ae42740768b890dba1b0c269816f90d63e14a64933710ce2e6c5eb87e30faa0dac3d39104816700cc5f280ad81c62d7c0568b2d0dba21ac73c8be100ae1a1c5e7409d8d82181447c403382de2f1424b8bdd01c62d7c37184d30d5e02740198b9b096e02cc5c484af031a2f5c32985f912c2486c4cb836727961e7c6e2418d80662e6c0598b8922960272019c16f178a038c5af80331f5102ce5ee810117ae05bc5e284970d5e027425b836b006e459c90d879f102217d42fd8bcf1b122f8440e80b282df038c5af809d02c312a484e86e309a60784436946d12961f34081925b06aa4c2c0f941018d5e089a059c67b17563f74596409d82c22e2408086af168e21b45e28bdd013a2f5c32985f912c208ec45e89971736229c62d918b01861e7c4f28baa813b04044368bc50d5e2d1c059816117121ed4080886d178a2d1c25184b7047617ec5e7816f123e36b433c8bab1f5202745f0416f917a265c453945b0186381c5f0416197ba04044368bc5168e28a45eb86af02de02ce5cd87cb02c2038c5af86e312c2259c45e899711123cc4453916318b6516c4f9812d018620443cf8be117720b9c2ed8525016505be5a38a2917ae128c357818c8203038c5af8101041904a68c98960820305bc5e28129047604045eb85f917b90406094816f178a08ec2fa86af168e1ed45ee85fb179e08cc48f91fd06ce0db408088008467075c45e899704663cc445391630b36030c47e8e070c422f8211dc4b7168e128c35786e9243625844b3836706da0c2c4448b7509b608f41da8baa82df038c5af816f041908ce45e8997114e458c62d80c30f3e47fc40b8be082df04a425380e316be1b8c5a38233070205ba119d27d025108367208b9a82532e240718b5f01de1ee45a38a2917ae127c35787cb17ba2e6c0948bc5031b12dc1b591fd149e00dc90d954f10221e7c2fa85fb17c236245e7412981c62d7c371812909762ee48af8fa882532f745a38a2917ae1abc09481618dd219e42fa85fb031904a600282db093e075c4af896111da243c45e89971e62229c8b18c5b231604b408c80cb018a204440988150f4614245d583432072096c5dc41018f1a2dd2071c161020204a45f2820d01c653345e2420d968e128c0808f85173612fc1068bc50466231c8aa88bd132e24744538c5b09ba136c061879f06da0ed45ba8e55175508ce7c2823b17350836a368100825304041068b9b05be04a4436837b178a008c25c849701e237bc114420d8466083211dd21f17b908ce43681288457134416f848d05be13443e5837b114a4674933880d0ef601646ce420d978a2f7424b84bf243e05ee8aa822882531abc0948b9b17ba040416f84d103fa1f2c1bd88a5291637348ce80f10ef646fc0bd8bc50f42507a0bdc7cb152e13441bd919d1b9a229425386f9082a390a0b7c4c710ca2dd419584f326ea404412c8bb908ae113c59692ad175504a619581fd041a2f72080c16102022f940b78bc517123e140948b9a82032e240b78bc5092612e40808aab175612b4114817b149e205c7d481f717c108a648e899509b62134767417b971205bc5e284b90d5e05ec5cd836f16ea08a41778aab17561f2c249810103b245544879147040e0e2c07890b9177205cc21a8b2d0216117c6a142298f961abc25c93cb1ad2265421a91551772396c1034227a43a46ac329417b82de2f140948b8882df21b408084c702de2e6c1bf91b882df2f744368226823712e41b58f7f243d04065a38b8902de2f140b080050d7a12e424f81d913f604a45cd8f8517ca08a48d39167225e25d448e891f0202330c8aa88bd1156081c10288a702360eb40bd42298d7a12e40948b9b0f96127c0ec836703f20dbc8aa8b75040e0814078802321720b645dc890f07da3f4a094c36b025105be5c48161168e08a45d5934d17c228a45eb886d17ba08cc11d8b9b0f9622941bf94f30d3a093411584bd177220ec41b802d103205bc3a09108849b1af445d89951e62545c0968811269108ee0ec84bf243e231c8aa916f278108ce5ee886d04522eac5a38a2917ae1af41b381f922aa487c5cd8f850f9622945f2822b097a2ee441d8837005a462c3ff89ff133d08ae5ee9155243e2e6c10380f1004611f499a4229894a21b45ee822729762e6a113c1fd0656083607d810f1edd082e126944d002107e635e88bb132a142462d418d979e047c5f041618dae2f72071c0e3175653c459684970972112ca168a9917c2247c0b08d87132e2f5c35c885510ae20443cf8f851b1a2e6c5ba836d025301945ee40e3892e10fc54c891d123e45544818997095e127440c91a1246a1ae43cf8bd701c637ac0968bdd077a487c1158b9b05be0c9a056c6e322be134c01f8fa710d6)) (q (ReplayFast.packedGroup 6 0x7e25581a3239a473c234801f03c62b1c6c983e1253601646e38811090612cc1928367149d052e36f83a1072e39742288d190f86052a1d0c383047a12ac8e692b1239e49dc1f2881f00b10dce25588d486c72ec42fe8bb286bb14a43a68ace866b1b7c3da86c50c2212ac3fb87f10fbe0cd443480f9049220843a94335890612148bb832481f3216c07c42f590420bd2198c6110cae01f4962405381a612ac06b81e100a6034c06b832885f3000432b91bb0b06160417c906308d2211481a43298dc212ac84e84d306664e648e292751d0a37046678e1d064a02f4198834685930f6c821862b1ffd05aea90809f289d04a60f48c9080a70b7c26787c906f6372c02983630666164a08ec67918bd03e63d780e481a7035c06986af01f22e8459e8bc10cf22f0c09486cf0ca604c45df40f982d603e42488329023a0b244b08967117a2224a8a807b066a10fc54c878b162d0b2606986af02d60b2407c8329023a1b3c329813115562d62194c11d01f20b240b586110d5e034c1ae895f12c2259c8d988bd1112545403d909d06e603c4834853306520e06367859d0bf217b21aec6cf0ca60ca60988819053207c45d9411d81f20b24069816b01ae1b3c35791a125fa267c096891b2466194c5a040f98592034c0b580d70d5e2ce41948b51097212540eb89d10d9e18640988229174a45542ce8653228e081c488896112ce047407c88bd111245fc005432981ae2ce4164816b0d5e034c3678131174a194c4b3888913e607c45cf42c9974e0b245558b5a8593035c5a18ba702d6184435792ad10322ca414c92a7107a2ed20b5c13b0d5e0b2448f807b065219e40b586e12a3612dc72e87cb173104ee33c8ba882630674a28923281a70bcc06b86af05d60d741b2837707020d3c1bc84b92a3612e448e891f22aa22f48a3820729be452403080af027604c4069837087030d741b286e1070201ec1d085fb17623974a8d87cb096e2e4a1d0cbb52a3612dc72e87cb172d0e061b2829394ca247a069c5f90bf6034c4ef829311350de65ab85fb16b50dde59f85fb16850d965d185fb174d0d76357835d0da212e437489671112546c1b2435d86ba0dd63418b5686bb0d9406b835d0d5e0dc436786e912c2259c45e82c911125454308807b213a088c1b9d50d16410dc63418bca86cb1a0c5d1435d8d062cfa141c6df05050d6e32d8657032a497a070c52701c2175a1a6c7f720310c9e9fa8322844706443708223254d0bce3418bbc85df148c2ca416b97862ea418c8b5c82a31b44374850712be437c5d74039807215b47c140fd808e01440e540db85e6036c00d40f586b62d1459581351751035e0ef84af0dbe03d407e86110d8e264454a8d4902aa1e2c354831103f6035c0c592c50cb205ac2a2857b0b8e073c177834d08c503f607a86df095e03f472e883d2446065c3f087d328060c4c32d8e470c2e054419340fd81ea465c25780fd0556500c186835506af117c6ba43558cf22f0c5cc8b7317b60db4032431d897a0d3c18e820506a7455424b8228869f1b443678b5a862b2e4490f8bc081fb03d48cb86af062a03f2048c2df01210cd65d78b9f16a60c6625c951a8593265c18c925d1cbd054625780dd199e05440fd41ff886a042a07ec2c916a903d636f84af03be1b9418586110d8e264435481ff0556452c65a927909be03d4087833501fa035ca0385a91cba1c7438682e3022611941d08825205e3d7c246903110ba0d3c81486090a8a4c721a7c5e310322e9a0ffc1ff06150d363c683831002216c3fe434ba8362c8a1a4c44b28210d1e6d487e125cd0d0e3688c8e867702f42d44335a4460d0c089c33b022507fe25786df03fd044e08983348677044c19d4343a446119481a433d847a0e0c8a6433b889610fc60d43399f2e0bf219acc1f088a3442199c4d30f5a1ecc07280070fa636a2198c0e50f861e72196c44906da11b2194c679176d0c9e06e8324863f10c459042c996ba2d4c1648b50863b2d545df8baf178217e4283431ba1762c9a18ccbc328d62e82188c3111a910c5633c8bc315562ea2177c4af02a6478417743138d2e4812145d50f081a0a2a188d4911c610c3e5ae88b116a90c3633c8b5c861719e4184c68516550be63c682f885ff121c6bc42fd872e1092179c2f300350be61c18dce827f133c09f42f78bea166217ac5252a5d0bce667939c85e3259c444951a831706540c542ef83f6037606b80dc85db065432c807303950ba6342867918610b360399360857f0b7c15f419b8dc2133c8ad8213033601da164c429103a042a163c43728150b1665a8b5085570dec16f86df09a21f2c585883510720aaa0c5c18b003505160c5814503990b0e00d809529e90b062fc8bc0857f0dec18f4231885a3c7a03cc0790035060ea2792c4819f30d46a08c368117381c067808b29d6060a07fc49501fd037606e801a845f08bc118823a857b1184a7142b9886a4b8a15bc38d085e4baa154c2a901610ace02381d285631e7c72242af86f6499a156caab1a410aae02c92671b39037e3c4837d01be548a154c4af25ed0a8e9e680b085430dfca00426390da53ca076c6d101d908ee11d8262853f1f2c268837b05be499c4f242978d5e1ba48d5921c852b22f44c74277894e0e142774203897210cc0b98203119623248aa88ef1216247413b400580e2) (q (ReplayFast.packedGroup 6 0xa5c13d8c0287eb2cc40668b4c87e70f5c6218a2918e90fc600f82638dbe098a183c4a10f4e28fc06688bb117e3a2c48788eb060d0fbe2fe85f91795007e00f802087db1a1433c8c0a87631a145f3401f87de1b8400f8db501e20ec436783cd1296257c3dc83ec87df007c087886d05fd0fb68d9835487d71a0c3428bf287b70f6c2d441639042058c91542f985f2195a1f0cb43147e2e121efd36f166d0f6e3cd848c87af1b3c1e643d18d0a1a0c33c8c28801310c400441db897a076a01fc4d3007d0f363568652865f1a8c19741d5870e07521ccc86d07310d562fc8354837f126c0df4177898205da1e3c3a700650ed624a92e2876712e4624432f8d32291a033c37d00cd069626791f6830b0e9c5c1401f803e00863428b26803f007c2fc8021074e2e5c1e28b8481ef10cc1da40218582007e1d9801f00421a1436886af0dd2259c4448961132e305424b829710aa300440894d3084e125c555954d0892303c6088d7f17f1008635783b3003e008436886e912ce22240d240218766007c32184b90da21ba44af9155040a259c4448961132e507c07b81d90a06125c42a94d315560cbc48c88130309007e010801f0d0a2fd200fc021003e1a145f8401f8766008434283c5003e2fba1e2c4b707990ece01083a716aa1b441d98bbe87531b3c3688c9a829f12fc0a741a398420a5c6024021834600841d486af182a341c36786e912c2259c4cb88891cc633fc0f88d088753068c010801f0d0a12dc6038c2d0d5e124c1b589a88347007c01083c707522e5c35686cf0ca6257c4b391b31112068c14b83c4875330041d48c16878f007c0108685096e0f1c60483cd86d61e9c01b43c78d5a1b3c329896711120ef458d429589560a521e2ce6319a90ef625b836b234d0ede249954c876b125496a43b3852e2dfa010cc2503e200820d1c6e11cba42c43dc81a2875f124c8bd427f892e09fa0d1c0f106a9015629180548043068c1d383b30042535435683af0d9e194c4b38889052e2c6c7318b7c87672efc5e083a916fd008601083b10d9e1abc24b921a87631a1459443af972e0dac5c243ad97a61e9c5c242c185822efa1d4c6cf052d0b3e02091ac81470b3c16a80450145038e16f80e2868f00ac1a3848a83ab027c3c681d4852b265c14a43a7a8da007a1d2cbdb176a2d0c15b8ba6874313045114295a8fe0a521cfcb510d6e2cc21ccc7c304dd0dce36285250c7109d613a948f0ee21fea1b8c3a7139d0d56367947284df131c00341d588c20b52071c26f01c6075424643478f3e32f2071c39f04e2038a0c4cab91cca065c0c443358dbe3972199c23d14664602194c611063e0c74051431f808e010c31c431d80de01cca3c42f9a5061962171d2c7289e108214dc6df131246ec92542859fe60a1414d828121ad0a1688b8285219d0b269e986568557039c73f414ba33e216206bc5790ada3bd2029c59d01f6228a00fc0d7003e052c59e805301a704c41794053803e034c06b8b3d0d5e12ac5df805316aa1b445e0865312be25848aa831502a30dec8ca414f81f60d0a09fc6e1032204fa0a5c01f01c319e45e140db8dbe53ca00fc01f01a612ac155801f05be034c255819b048e0dec1998320814f12ac11e838308a239547ce8372803f034c05391e1003e1b7c8cb80e1021e18440ad82ed2386149c06d40f982b648ca070c10f01a6029c8f0801f28060c341aa845f228a027c0ab81d1032a036a053c01f0f6a034c05386df0296043c1858611066a0bd407080f90662036ca70814f2465052e36f87b50956427426992d7273201d493f91c51c42333c124832501f20d1a053c5ab07460baca70830b0cf2067428d82c92465008625a84b7171d007e17180d305f2007c0ad861100421abc36f919703d220d441c82ed021e054402c91d11ede052c80880e50f8641b4053833f02e22d3c18e8b8e82a3043c7b786e506e2182439685fb20b1008600f82f90c224a9c1a782e301a6000435786df03d20084962886506ae05c425981512712125c1cc42f9803e034c18f940285c7007c06982f907420ca4308815b0dbe20d441c885b05da01640a580e505c61e7405386990b4e543c291818a8743007c17c80d306ae1abc00083290c224a9c1a786df03d24b140b88151092e4e2425c8399908e31220a8c6e902a2259c5a794351c290ca600f82f901a60c7e1ab919706aa0c3217cc01f01ae1abc06994030c22056c36f919705da008441c885b23be51e40b882f9048e08f4a2b80a522c10be608786e50c1251641b884b711ea0ddc1bc89a5228d00860f486df02b6184425592c50cae0d6c8dd93d310d21204010916107ba08f4a49402182b61844213845f28ae1c841f28eaf1022042c5b4401f81a60c2c00f94e105f2488c0108469206a111c18f923685f3007c185861103460be4a86832885f34164a7080d305f21b84194c10f05ff3dbc342943c83471a1418d401f81a60c2c30880d709560ca400f883d106a217441c885b00b253840a580e505c61e74353848d07320bfc07381a3014d0bfe2558e1f05fe0f1ca74414b84921e1c6e440a7a7a20b8c3ce86990b4e029c6a3801a804320e441a8059095608f41c1878d0642372417180e4803f035c069830b06521b7c30892c50662195ca7085430296007c1cb8e5d0f861f4c3ec83a1101e00821d0c2491b91) (ReplayFast.packedGroup 6 0x207ca8281b089cb0c3c5aa44b18cf231da187c3a7284e47f448f8997061d0d1690f88c7117a14241a244179b22451a005cb8d001651b4258800b16f2139420b8a290cda1a0c0198b9501f22e4a20bca9b166d002e01b84b1082e2e44336868309de002a274d1852a99002e25886af0da2125c33c84b9045245548a3820709e6056c0b881af078e00cc0e68e5308be13a45b28389001603ac1ef8f2089e7125c0d78c53157a343c03081e9117a08d468044ef9292139220bcc7d092e105c2778c390cda1a0c6438c7f03d204c463d8c812a9a248c48d83d7190513be0a986c71b4e19b464386110b9e13b60a08cd2882f19e4642406180c2105c0f5400b80c2125c6288cff156a55340bc891f117a002a274c61102b603e49a48cfd102207fa273c3b503a5050636f861101f247840ef86c71b4e3ddc1d392650d52148c0a044e58cf22e6222dc45b215106c601681b089631a1458e43f18e2e4b42050c6e309a61b14a748ada806f0fc405080371742290420242858fee1fcc14243f181420f463428b1e875b4714aa141ab835620a46d443098066198c5e140a181420bf68cb8404856319e462c4177914e316c06182b081430c2443686e3213a134c6e080bd25ae07841ac81771b720fc48eb84a51b96471407792e709e613d43b9854f05fa1f0c1a6930501420f42184c0370dc6134c6e0909d017a101437181e1003e475c61242fd92da4272143cc570bf631520d0c6850cda2fb20ccc897023e30d20b7c6cd02dd05ae26990b1066a0a1c41e81a105fa11447cb40ff892a1ac407f912f0b6a486a01bc037171a05f401b86e309a62de43428b1d1c522cdc5148679172a2e64202909d0c2204c4111403782d6134c37186850cf22c7c5d48037147a2ce201bc679175200dc0be8b7a806f2e9c36784970d5e12dc1b58a29149e00dc90d8ba510221e7c258416b82d6066472483a71f51066672484b703321a1485341998d5e066465a830882d705ac0bec66d078d05ae26a83ad06d62dac33c8685170e2c6c2028611032205f40b592a6875b125c35784d5096e13745278037123a20448d98199102619b401984e503224ec40f48e0301e2139c5a2815b0759139e24b84b709ba247c45e891d2366293c01b8733102213540eb897529be04b401a83ad170e2edc16d87a3018a385c48781198232096a1d6c1910dc21844962817d269218f4299816b25e60eb45458381071248f45b744e58cda00cc37081e1003e134c84e8dc1017a475c18544e38d0a2faa258c5f51b120d92250c38d09764f047ea4209897e082221cc38d0932247c21c890326e111ee35e827b1e8e4ca4a854439923a247c487899710a50a963a092970e8e1fea148d4cb288e1fea147c47b27910a36148828d051e0a9476b428da1b20a3478340d78942035c21c44a18ace15cc2ba8ef685234464777829121a506de7ca81b71d4d123e78185611df9122e028852c8913349489140cf835e033a23fc18b2a010b1e4558909058d033e33a80ce821312d408444758bae176429385a5003510c6478929e844310fc110440b8816487a204c4310012102220fc0c3088d03fe35d80fe8813247492143b5828e055c00d41db886a076a110c449197d087e10f8221121d0cb6438921903de1bda130c6110d7e1b7449f9249020a066c0148e4b04c10c163d38305243900762ce85f70a6a00742f687b91cb50c16182899c860f358c48c425d898221b43e5840911490076369859d0bee0072024c04928da0972167c871137d09760248b2f164e5334438841e83730b6c183418d84ba487a024cb2f1f0a012459340a795b22474038c4b706da11fa024c049164501ae25190ae80932cbc23a8b1d0092029c43584b7162e01ac58c92e701de2c541b6832d105e1ee498a891d123e2c7c476890700e2202459040a7963a2c641b680651651012658e80a7096e21ac024860700d60e0c58a8b1701de4c543ea87db163e06341678e5480d711cc58b404990d612dc1c1804900d62c545909315086a0ed411e8b1e80d706e458b4049896e21ac03584af00922c5a053cb1d014e125c5908b29090b3d2490f40a7963a121425c886b00d72c544b1931500d6029c58f44858d72125c24288c7132e22c48d0885710aa2cac58f879f1b7d121690f8b2888ff10c426b439582320e54318814288eb2cbc7c2847488ef11f41728dd2884310842a34475964e2c74591846f163511ce4358d9688df12dc1b586b9238d11368558a3e888f1aeca6f441f883e4a62222c0011082210c82f4439a25215bc7814421916e1082212c8c51de510863ba92c706c1107e58a80cd163510660d38a8e882f045c0054415884e534a208c171107a06d2156c1df095e024211dc2ad1941023629b8539047501c61cb807109560232205d157075d1026a5d80ab08fa10441af4407886610021acc6e309a6384a19cc4af0671053e2fc814e8673134c37180d0848f0d641bd8346811b265c45e8de880e308f425588cd05c213341cb81e11c7209241238071011a36a419c93b0880b19b40194403803e19bc019402196fe28fc59e401f803e008213dc91d03f2469a0d1c6110dd5007e342831b074e1a1400f827b04c6068c3678b2887f7313c4f98ce487ef124c2488b7a84f754343428b17003e1b44342826305060e9c18d81a38d5a1ba40d189671112))))) (q (q (q (ReplayFast.packedGroup 6 0x81c078840523c2025491d91db0239012e033830d0cda1a0c019814116ad00de0208067009610148f0803702b61844060814f01f2029436f82ec818300dc25c86d1092e041426e8683123a247c8aa8997040e03c40608b35243a2d02060c8bd01d6184435794df1126025417280c10d3201aa082c10516660dbc59a410589721b4424b807706de11240c2868329a60ecc51a86df1702247c0b88811109251e4a96863d1db21bf4828407796c628a45b7403789721b443578497025207e4a018037012a04740cc836f09ba247448f9155117a081ca6f80f1018607aa025c4d50022019ca558405061a056c3088e5318c60412020c0670096114c22e8427002201040a991691fba32d40e586ab02e20c3408380770582141a083c6d10229010620280670096117421381070da201040ad81cb02e2045407f82f301f22efa08ac4970765010608380670096117421380e10da2125ca6983b3123e05c445e81cb025a0102083c40500ce012c22e80110d060c340838c6f187e325c51480f91931041e03380110096109c22e830d02b6101430894ab020b11b448f88bd132e3b3c4089349298101de33c8d2880ab0134a48404b8096019c0e9815703a213440088055080a036c0c587f303ca0b94143898680ab1f2c0a384d100aa0ed40d682e50dbe379c1af877b1615015603a92028097019c0f48404808345240944011a13a05bc14f8067002236dc37184cf27fe04141da8405032205ac09f81a1107202640208047008a513c1118e6f045628cc75a88110d5e46c43a38e451cda3904025828507de04e2025c68303fd004637184cf03c2019c0c78011095a535c0fb919702a60a7c05892d709c2074c387815d0096117c8d891d328f60f9473681370eda0d340908eaf0ced004684e80670326117c0828107076a04540958077002210140d3861101d60154111401187a6004208ac10700ce04141da819308be0a7c0c78405027e20d441c8115048e45d4982947b1cd9091e0338405027e500ca898246822b133c0f083cb077e092c08a419380ce064c84e41ff998207fc6624193820a041c273418f872e063c22981932762074c08283b4853f1b8c585428787b20f22123c11d006e07e209fd1e1027d08ae0ab81cf03423dcc1f141a78256053c09f41a18136073a010c021177d066633c8b7282df019c0b1c4a508ba130a033c3a3000605bc0cc8247033205bc1d383c7034212ac1d1800305be058c0d384d106f61f2ca45829f00460d1c18d919d0f5a0a1c033822b28261dec3f580011f92193482241a182de058c1d1800308061ed414f416f8332100c336801f02de30bc6068101186506661858cb505ce225c301819903410b9e18583a30006184417a87cb0dbe483441a883901ca1e5472b402d8f961b1436f920d106a20e401682e701ca208429291b681db1b3c0768283192503b636680ec833b06741ea92328563109446286a10ba90a1e8ea9354849b0114a4b419b90420f0c08a41638cda066a0a4d29502c60522114c24324e628ca0d5c6e3217901f603e81aa83d70b949ce419b8746000c019801f03360c2c0a7c61124c5050e25283a0800719b40018032806f28a40944003806e45b400141298cf22d1208cc061040900de001801f0dbe252c1cc830b0c220bd2005c4a508b5000e0198003006e002c08c812902860f1c356814f168606c69378b848287007c4a486ad029e19e45ed4129800600dc08c8129078e050a0bdd1bb05f1050e00f811d0c321abc24b800b097e1b440d7822922aa081c8a3921f092e317457b8cf100c246141de41398cf21a0c69d4129803e252408ec67917a9032690e899d122e26548d991550f4e03ec2fc86830b7216f4104838101920d5201bc11901c200dc07f8bbe8237315c5148ce881ff0e9c59e8a2916fd00de4a4801e800700dc0058119023604e400183c7078a007c24b81e918da5534491891b07e5000e08c801f006e002c08d80ff0c3204e435784b7035e29bc62081e9192210d4a858003078e31ca001c4972a9a247c45e8f31006a12dc21a8a3510263d1c399891d120e23b40eb82db06d611ec3d180c50726050c12d88ad0682000c1268831080103fe09c84b7003e047409484b70cf21a0c6228c9d06ae31a4651836d0d9e03fa094c01f193e50b421a81288273007c4a4830e823b12dc258867906d6327c9f78c44823700dc5aa41198066002c0d88119023607a40f583c7035e12fc357811d0c221b140ad80f90c76204409c916706d61a0c6774139a43e231c4cb8e5e823b1abc24b84bf0da205ec103921f228e047409c891f0cf222f4581806082f7125c25f817a83f319e45c341eb9fba046e1e3811b0c221b1465a86af03f2487c27181eb077a01ac48f41f9918e455448e83bd00d60ec208dc3ed02360ba20f5c685181104e61de83fa823306c40058119196a1abc3628611027203e40f586831a5907ae25f80fb243e0d0c463806b050d04e63088139243e231c035868517d104661e386af09ca03ec90f88c71196455461288bd132e23bc0f48fdd0562128c0f581ed22c613e46948ceb132e458c62d8733006a12fc0ec82db018a07e445587a30682201408c44e58cf234d20d8c00b006e00cc272861116aa06c40ad80f9269220441e384b7149e0dac1f5c68318e106c6362861107d60bd4301819d0a36) (ReplayFast.packedGroup 6 0x47e1bd919c823b4a8ca2481f48237003c295406b871a0b6c116842b11f5017e6c7818103b2124402f8429071a01aa085c77f05dd04060c881ca81db216c32d406180c2247a069c2932a3503263628474816b12e426b408b8dae426a03bc37f04b901ae25d80b480b71b1c14540118006016c069801105fa2a6c0358b4d0da201dc5bd918b133e221c48d83cd07c101ae02d8b8301161b4434180770d62034c362805b1702047c28d85f50dd2258445e899700d5022e341807701a60bf402d810b18e101de02d801101a62a6c59a405b8022034c064808b0202000c33680330c22131c4368263018e1b7c97c817b073207543c3820b00b601da064c0ed0022034c54d800301161abc4d9811b16822d0c4ca91550cda00cc13180c7166e2cec10481790191022e069810100222a6c04587b10f5621b4137840480d705dc035410181a6004400181010d062e8c51488190cda2f247158033025a18449a48373104a1c74436826e82031abc07680030022034c54d86d1020225844cb811ba3422ce2080c3770dd103b606980110006040426380ed08c20e1c0ea878d013e0b5c542859526d2184413180c7053503b617e80ed023608b45a5411b85fa00440698a9b0202000c1058b3110da042c075907d1e71042e301811e82030bf41ba40ed85fa000c5a840d38022000c413925d01a5038611684432149034e436907080cf04f4033401180222dfc069801101da0bf407040ed81da1b4400880d30006345435794e5133e0b04a1d40ed802203b2070c2c107520a5a049c499045a024a008c0e102020044085811d0235042e008810a82370f5c5c2410b80062dea080c01101a60bf40018c7318d653944cf891b0255004600180e100221b4408083192856247a080c101174d0046070801105fa000c5a886ad087e0f1440c8b4f02160a0c5a94105877211c416e40e181a60bf4001811b16b10046069801105fa04140aa81210cda4c7c06180e118f248744ce89170b7a3292070c4b901c1048606982fd000619b411d411b95562e92082c003020a19b455586791a45041617e8ca681c348743d389951ad24554213841681a7000c008810501f2034c07041058022034c0198309024619ac5de40f98dbe077c7188d4923ae149c20685a508fd034e00886c90006034c0aa84050dbe173c71892330c2235240fd840d08f20d6c43440d381a6000c555813a81a7004417e830d0d06048c5ab409388564dc203dc479264d0046069801105fa0ea403d809301e2000c09b811b0272231c4b08121118e258410383d7097a349c33682831a65034e008807b01a6004407040f386e64a5c9a440ed85fa2d5203dcb3d0023024c078801100f61b4425c820722aa09ec03d86d1012603c425c820722aa2474001951b16f501ee17e8011027e024c17e810f00f60bf45a6407b80221ac417e800300f6247c49188bd12364524a6f839f025a030c5ae834f0dd217d4980837880f70bf4008800316a201ec21d80ed05fa2d4c5a58d9f06f103b65a886b101e6258407686e881e71ac4a304011812603c400886d109720d4c103401185fa000c094801081270bf404980f305820ea459e86b10dd2258445e802081e7024c17e800301f204fc25c810505fa04fc25c86d1262a03ca09fc6b1069e4e24a8394c081f303e43688b43166a04045a0410597a62e149dd89a281e7000c5bd8ba50bf20412049c093167a19e45e180d38cda034c0194093827e03cc049814189724c52049c1af00062dec33c8093175103ce09f82fd00062d4498a93b7096a509ca5580f316a504fe00180f915562ce207cc2fd1661024e30c86d1092a1ac407c86e9128e024a09cc9970272539466f4139917a265c51f94e51a29046e08d8d30826f31bc64c8a3f117a25841eb8c9a82570f5c63a40ed8d9e03b403d8c8c82531abc61d88190cda0a64623878b1879048690f83d71a05047625c82f0822b05b40f18632820f53fc1518e20820b1ac45d28ba1019a541c22340f98bea047c1b240c199ce4f046814067885e527a025c38d147101068428ed4806f013471e4023a2da019a008c6791889000e1d18003080a004401b80670096184422f815b01810046008802300822cc2060c6c701f2369a020c4050096019c01b8011020a533c35880230c2201041f58a2916b21b14035891f076e2d4a030c8bd00c1024e35784b90da209ec86f8061a2aa0764103821f00c1008e202804b0126369c033803706fa117c6a480c1009a03a49448022812710143578067006e01040258105012645544af891d299e1b440ad86e9005a0d8c4f983768127019c25c837d08be1b440ad9147040e05c407893d103920264049801b00470b94011410580ce00dc025816f299e0bca07cc0c109d9012e008830d080a00dc1be806708be07e4368804b0182500c08e878d048a027c14b80f90a620bda07fc8b1176d03e6121933e818347840a984ad1c5a1b240fd80d9007a062c04981ce80831324020404b83f2012c094867900ce1b4406084b904f64554102817100ce500c01b845f013e0742060c1631785010613389f8806f00dc65a8040806f019c020815b006e19b4019826305e603fc9198bbe808300dc070866d0081012e008830c8083098c0194037806e32d40088037009612e436884970082019c0fc940303320dbc26e891d22aa)) (q (ReplayFast.packedGroup 6 0x2cba076c7b3048103a6435922281b31b0c8b4803c8037036c1c180d905be0b849cc851f0035036e1c184ab08be4d0c56a8aaf0f0a0e6c02c40d987060cf471d9180811f4b5c41993ce80c312e435e8495131a0ecc030891c807b00ec01e405580aa2aa488d88472271015640888411552213488e403d802200cc047805501b204e47188d490e82162c37e89b100790366001808f00aa004401987d9066a344c06c80db007a03b206dc2cb08c50366008803300aa1b7c06d812680ab004401980d901d2015409c40e981b2023c03d801100661f648cb80e9025238c2074c003066a344c692812a81b3023c008803301b205540e981cb032e1e3423140d9800634944139071002200cc04787d90f1a0cd423181d302aa047a02ac1551c6253fc6a480d900a9023e07480110066023c71894ff1a9203e402a40d9a79a072c9dc80d9031503a603d80110066077c36f808f1c6253fc6a481230a4618b405c80e881b707140e3809f08c60a0c41e818906260a3c26f408f800601ec0478427002200cc8cb8d2501b604ae0018bad178e0fdc5c58b6101222f8c5dd8c9503b2266c4d09125071a241418340db8006349441380110066023c03d8459050604141c4901e811f0044019812b01b6023c01ec6c702aa1844a7f831f062205140e681950079023e001808f104e3494098884f2275036e095809f011e036a09cc0031a4a4f12095c003011e004401981d103a6065c0aa8d130261023e00880330dbe023c09381390d8e184409541398006004401986df011e049c4138d250272344c09b911b15521584a2791148273065c41e91c8824f004401981df0136027c0a282c3023e38c4a7f8d49017218b208fc003023e03b64138d252061023e047815503a5023e001808f002200cc03d88271a4a03b4689903081db000c692882705060cd409387e101da0b5a047c003002200cc03d81af0aa207440e9819702aa344c4138d251de2023c88d413780062f42098c003026104ae18f80f90621036e001807b002200cc06d812b1c6234940934131904e1222095c6df03be209c36381550c22352402d8521024618b413990d1280e07ea094c6df03be209c3a081551a9218b44348479065d023e047827d053a5124850408f811e108c4b98aa910b6447c3ab942526ca4284542910e8113000c48188e9175a2e2c0448b76824f047c5b5838921c5047e00182211a2e110c66340ed80062a144138d25020a438c77490ed1a2603b42b583350fbe43ea082c003178e2e2c1b58b9c8207000c5d6843f178d03b60018d2f087e347a060c6df01d901eea36807a8123000c0818bac80f700ec03d82a9095e004401981df01221b7c141837b0f962c2c9038dcc80f7000c25781f7104e34948a5801100662eb45ce8bc717c62f6425b807b087e1ad44ca912506da2ddc5ef859d232e2d8408781d901f61b5c7c5891108b22eec30e949480230044a788667020d01de1c6842f270e4592008c0c11f0a004200ec4b500ed00460018bad01820a8400e801081bf206403bc49d09b2037c8c1401d8006007406e40118006034c0088d1300ed037e347843880ef000c24e80c117b203745dd88190d721b1c1c684b5106621548c1899506ce472c23b84d10f960ff2008c01101a6000c060807700962dda03bc00301820a8c5b084b9087e07cc5c5836f224a2f8c00ec1230ce22f42008c00301a612740608bd910321ae442a8995133626848d9890511122f7c3698011171601dc5bb8d9f003a2f4203bc43f045a0412025c7cb09a20df41338459024e4df41af883b05ca037c3ca401181821f2c0ef84af05be0aa4156825f06f60044025839d291601dc0079485057d0306060811f025253c45c64129823e533408f94f101822e8409494c9174904a608f94f1018204ac5bd8305018653fc094412b823e53c406091cb0253199c5d4411f8182199c0718107800632d45f140e380062eb2060c03b00062e7406080e31c324b5c0b8800309aa0e8c68984b717760e3441983ff0cce242c5f1892123960ebc5c540c18006038c1d18e1925ae058437184d31a5605c468984bb071a20cc1ff89090006265c33391a11a6e1a3c35c91cb020e0302081d46b17c5038e01d800316c2000c0718c8901ba076424e8b9d1402206421f8bdf01f6472ca7f8b8b01860b6c1b583af009e2bcc48e891f0d1a1e8c8aa88ed121e23a448181dd04124a7c1c8838f060205fc3dd822e81c700ec07180d280d7000c5ce8be3103a01aa071ca9b01bb000c3338be281a7000c5e3407b80064684a3586b91a7d01ae0018b8b17762ddc24c806a803f247c07b401186f60b7c2649201023e09c407180590641000e008817d0005004600f801107a101de25780dd231900460be8010803f1a140be801e80970b7c26887cb055d007e35780110cda2064019801f01a60a6425b8b1d05062c8200fc011003e2c8a011c0fb1685007ea36801f095221b4a5d812900460f44094801f10da008c081840524461a14087943d1b4a2c5c58e8b1b16421274a7284bf0095007e436807700f6007c3428b14803f19b401986850cf2007c59581310d062c9203dc9bf002101de095886d0f9651b4008837f01b6131c92780770156408c44b906d08fa01ec233855106be3cb43c682a720c634347ff412b90da043c17f8129a8da0042090c4572345) (q (ReplayFast.packedGroup 6 0x1b7c43280e310321af415b8131085e5254514812d01e604ea020c02d0012488a016c03300360024002812b009e038c252802d027e363c41981811192242c0058123086e0102027c03300360024002812b024e420c09f92ad231603e44ca915508ae047c90f812e80830944003402d803600240a1401b80120014095812701a6012c00d8033092a12e481a850503b603e409f8453262a038a00dc009244604fc09380d3092a001409584b900964c54a16811f0dae04240304009800a04ac093886d01a6012c25c84950036002443680050256049c01681310256034c25c8035809650b2016c0e30096034c25c849509b6247c45e8035006600b409d8a3f025212ac0a840358c3212e424a84db123a455436a915300c100b6798812d0059006e09e8c4d023d0026093886d000a04ac0a080d2800f04f40a783aa800b001400380f92a1a042a003ce19000b00140038127001203e4069813f096a012c35e90c91e8e03dca8580e3123e00d41b382fb052a04a2004d09d01e24b5c0b8813f000e049c00280d3092a012c8cb80331066037400480b104f204f405b80bb0082006c1b381892302038c4a6890d2315006e09386bd01e2001406984b5092a013c20480e30036048a020c13d01a604a4082827f081204ec09181bb0ce204da004d1970066037426986e301a6012c007808f1b52138438780091b8204a4007808f1b52056435e813f232e00cc41992d7030e01d484e84b5092a01f404a80e300820d9c9c0834d2306526c40887a723ce032409d404189a61b8c034848708fa0d4411491ef0292010409140699cda1f3c8f483e68013003c09f9197006620cc96b818709a6078400482df06f61f3c03e8df9012a038a004d1970066427407892d702e204fc069813d1c06002448e8069070608fa004c9070012528c09180db01c5023e26986e30f963702003c0050366001c2348463024604fc02580d3024e01a448e9197006620cc84e80f125ae070c26986e327fe078456c813d016201f43388667026e04c429182ef0c7a42141e7819a80d3048c069813f096a125426c82dd06ce062406a8128800f06cc09f8127000a034c003845f01f24b5c84e86810262023c4f98093123e22f4050885b000220cc019806907820f0c05640a1800a034c0d9813f024e001c025845f01f24b5c0b88681026227cc48f88bd123a241c049909d096a4b9c41783ff146a3d1c4538f31071620443cf80c3025a01a40508d7d034204a2049c09301f102b63e587d31b1a02d2047c0f9011e024e3438136811f04fc96b8171009636a441780d3096a27cc48e890707fe0e2c48f88bd01f21a04098909d021601a626981e1033a04ec51f8129095645c40344007800a06cc0938465232e034c09f80e313e62474483808f006500162628007000a09dc0944005800e001443680e3103252f417580e30246110c55980e0800f001407181270d7a468440c899b120a001ca368128800f001c09f81bf012603e42308122800f115422b8123015a03e2002c4c5037a1b8c988894b10da002c09e87c30246001409f8e03086e096486a845d01f21a04098841d01f2048c09f8259219a0da409481c7000e042a0e3c7b304922084a2f4005894a0e5c2278d93000906f626281e1262242cc1ac930a8337207c0cd412f829e02aa05ac105006b034c09f80f90866125c01a812b016a24748aa92210dae047a01ac0d3027e12d407c8433092e4b5c84e817101e2136448f88bd132e22c40988cb5024e3d1c4538f31146a1e7c0618035025a04bc4088815102606f409e84090246395409487a3018a096c70b41bd818632d44f28129034200b40504075a5ae01d484e40399e4640ac817902d007240920ddc603013e4c8a0dbc0bf091904d690f813528c506cea868e1901f2042e33a8032812b199c09888192316266c3388883026e214404a810a82a7114c0a941ada3aa477a0b4d45302d1069e2ef9098834304ec066812683330bac44941938326083a0cac76326cd064e52580512a51063e0668b8683174dfc37941398c4a04e20c4c0d3027a0db40914185830a15d42b9855b1dfd061624785790ac644c20bfc4791ca105f60db81bb03663aaa0bdc3130de1043630886d909a609849708e851ad604320bcc217123d05de19b840682df21bc911416d9032040e24b94d30766040c48f41198daa04620b1d5330ade158c873415da78e158c2bc90f282af52741934155897238220a7c37f0279052e35e814a80ef038c220812280d701dc07c84a903ee01ec0b0812b027e12f40ec80e3266a493c1c3806a80ef038c09f8161025608c409886c7098e21b403b41038d16521a03bd1f1103210b424e838d077601dc4808033120e1b7ca7c8ac28097055407c815707d2055421380d302060e8c0ae81d7092a112435e8123009604f425b814f0252041416d827b077a375c8b3890f123e204c45e88a71e62032c1ca415d83d200cc008812682af034c21a813e829f12ac11e8357029e06f20a9c01102a60c5c01941558896034a0a7c15b026219f409b41478b16011c29741398ada249c4a78138828b1924823404984fa0bac1d1822d08d653ba001c003009104fe0018bba827b000c5ce413b80062f6209cc0030d1104c60018be28257000c5b0412980062e2a093c0031691048e0018b76823f000c5ef40f98006) (ReplayFast.packedGroup 6 0x1b648eb413b8e16152a09bc10d042e2cd2098c8c722aa0a5448e8414825f530c5ea412b800a48643f1928082531bdc0024127a4ba03d44138fa282471b0c0089455006501c60c08e3300e1047618994548233048c82380d1207503e60848005038a04749d181210dee00cc30286470db6046435f8afd024603e49d587db13ba1c3a091c0dd01e640da090c86b000904760848005038a047408c411fa8aa047634b8313289e37ca08cc6db29f5042e7b180d11ec1042675d8004820f011c29581058d7e41ea004c6d9001251e207cc1451f9500962b7802481ef15c401240f38ada0092041c083004903c62b5802481db15d401240e38ce60092070c6710049037e2b1802481bb158401240db8abe009206bc55b004903562ac802481a7155c01240d18aaa0092067c579004903262b98024818f075c0dc40bf887e05b205ec4b92a4d01f66bb807c817750340ab406380c6065205bc38301d902d63a1814680131afc36c81b50c2254a43bc863923be003400440b3804a058c905815c8163159c01240ad8be61a442f740a1a58a1844164409d8cfe0092049c3db0d51024636c818a811f332459c404183960102044c0d70b320092042d1ed27ea17048eb40798a6a009203bc4cf23aa06b421092ab1eb501a67c2800480b71814002404b86920d2a024c085004900d62cb8185004900761588024800f14340124005806a001c0248035000e03e4002801d196a05ac067401d803a012c0698007000a04ac25c8cb5285a04c2024c153000900d60038005020e0074069813f096a00d200ec86d000e001400e80f908ba468a00ec005000e1a04083400781c6001c00280d3007a03e400e81330261007600e804906720012024c007000a034c071812b2296295435c813a805302f403c401d80d2001c06980e3000a00f407c843d092200740958a51153200cc48e89070dbe001c002803d01f2038c5858283105e2b0c09f401d800e001401e80f9021600140348129000e034c00e803d01f21b8c585868102621b1c1b3836f02461f2c13481df0c221bac02d815f029a00a405f81a4803b012409186e300d21344094800701a6038c002803d01f210f43e5837d10321a04098801d027e52fc23e80d080931b8c03484d10252001c06980e3000a00f407c843d04fa08b43e58b0b08d62064340804902620d34363811f023a084c84f8ff30a9e069a034c129000e04f4082811f00d2001c06984b701c6001401e80f9087a1244626812a80d3001c06980e3000a00f407c843d075e247c4cb84b7012201a401981f101be04fa034c005000e00f433a80f8800f21b4a3680e300d20014003881901f2058409580c7006605d425493bf02461304094822d011e01dc0a7813d09e21f2c2098291054a3f7a03bc007000a12a49df812300d203e40b0812b018e00cc0ba812901c608b440c849d023e01dc16d820906d2231c04488e9132e030c1818669197219c43cf81310276381c012408f823e00140b0812b10c622943dc813d097e082407d8369086101f68d4803c80d300140908006805b1a1c012c02500d22ef2012c137004a00b4047807d167e08340498ba2805b00b45924093812600b4592807d167e023c4c58bcc8127024c0a1886f026d024e09b886f17622d5c01694c3083200ca047c13710de027404981370142023c6459219098e1b6c35f80b10de9024e056813701663e1404988bb22aa1b5c9108bb1243e023c0a18cfa8167023c45d91551a3634f46c78143176102b609b94c30143028409b9219098e023c0568d1d01631f8ca9a40ad80fa39dc59f40a18dee04da04ec025026d0256a1b8058804b01f404e82cf0049024e09b802d000602740168bf31176455409b802d1f0a309c90f8c12811f230c4d0807d23162cfa016c02d10da1c645c0402d811e0e1c5b682eb026e21b403e802d1126181437b402d8126110c116886d026e023c01683a3070e0bac03e93e108ae441ca64870f01d6093c78e402d85d601f436c89570059024e09b94ed1745023e09b92c308ba2e8c09b92c308ae2ec422e8461084e01f459f849f05d621b41c6808f045a0adc04986d92986255ca378d3b0f4e052a049c6db220e131c7c292cf0e1e4eac9fb408f88ae2ec4230813710da01f459f808f056e332a047c9ab2986319c8418ccc80fb01a45de94cd026d01a609b94c900d101ae85f803280d3135409b8069167e0364001847316ae01ac5c984b70896125c6268bca80d301ac26a849517262f2425b931508de2e8c5c0807d06ce01a4a53407d80d62e4c25b813710d612546eb91fd179a247c10b803300fa26ac5ab407d89ba24740eb821f0d7a4edc48f88bd22aa42fc08c815480d301a411e82b9176101d60bc898c80d73e1409b406988a202ca02cc0592276210c89f40599092210489e40378a5214bc01b8956809f0fd45ac404182fa000a016c0eb03323cb2012c8930659006e2ce808a801714b4aaa852a801325a43a680250c5a168c296400780d600160278041027e00b400d80050256131c36f8007027a002c08f810f02464b3c07d8dd0800f006c02784a500120cac003404f824e0014004801b005a0104095813f01c6013c1c6849b097a075c26386df0df22194091882f107220d497788a70186129c131838500b204f419282d9058d013e094813f01c60adc0988611098e)))) (q (q (ReplayFast.packedGroup 6 0x3e145ca803b176612ec2398b4110d6008c001802b00663f5c097402b800a21ac011802b000500ee002886b0046000c074803300570014435866917aa001436d805701c5008e00284d32a1200cc4d5866717a9007e0028023006600ac5bf801f1636036459a814d00762e1ca2e934d13422dec44481e913e62df201dc02b16fe001400f8b1b01b2053459a8023006600143c58b7d042e08d200fc03b00562dfc01180330896014c3088497003e2d34a69891d22aa2e1470686d716fa0ecc19a81710181007e002810d03e204dc59a801f16f9014e24b844b170e51744d088891f2204cc54c8b7d16f605ac5a6403b804600cc002803b29862e1a01dc02b16fe125c0118033000a51744d088890d022c6c06c8b3524462df421a898d232e2d32015c023006600ac5c38005007605bc5be403b8d6a0014a668b350d022c6ca76806716f500ae0028023298a00ca011c0050cce08945c3402181c6027401986d929862c245a2401b96c60334599400980d2001401d80050c0a21ac09f85f500560024001801b00420c545c88bbf167a231c46588bd110a01844c5803329862f0a010c01b000a181400480030db621ac2fa802116822cdc011816300a6487c3dc882f119227744858b3b02e605dc10140218972006c00286050012000c01089451c1a487c01980e9171d00860158009000a1814001813f22aa2474071803301d2012c4c6401b805600240028605000621ac5e08b430972125400d88c7117a3e045ed94c300d5006e43589450066530c3408bda801300ac0fe8005021e1b6c302886b027e17d400d87b910ce21844ee8479090612cc02f8021001201c418a8bc1167a231c46586d701f6167435d84a3117a22140f685ed018614cc20d91ed021501c600480050db621ac00d87b910c2277443384790c0a00ac24184b300be00840ec813f0d7201c45da8b3b0dae167490f88c7117a265c47e84eb088e182c09680c3083647b43e080fe80e3125c00286db10d6219c25980710066121403a8b4280e3125c7a48d8e80c31b5407d859d0295002600286db10d6006c3dc886113ba219c23c86050056120c259805f152e04fc59b8b91171e125403084eb025a3d245cb86d7171e07f410294b302e200240f38b9880c313a45c740218056001430285f50042018459b8b9716f216740a24021862a49640104061829a01845a18b35167610d42054061836211342428b7c80bf20bc5e98bbf172a2d040b08bb3243e125405388c722aa2dbc45e891d00be51940a1405f977e0e0c45380c3016e0c948c087ad174a039402f80328037001400d80e9006604fc070401b8bea001430281630056022c00d80eb02da07bc794401b800a181404586bb035e006c5c88b97171e12e452a81e7086a018200dc0050bea181404584bf00362f045da84a300ea00cc36a805f00e206046c78ba716e202f4463838308be04b445e841f066501d60f3843500ea2f6a045cbd3177e2e545d9921f092a3d22015c0050c0a21ac2fa921902561ee43ed87d500560544a3682bd08ae07bc13a80f9140e058c0b68b6e80570014302813f000600ac0718032805717d4002860524321ee4001802b098e04ac43580e92a6a058c04583a500362e645c682b7171d00ae00284c7025621aca9a85f5000a181490c87b902c600ac0b0808d0b3a006c0a2946d16f102365d38b97097e031ca368b84805751b4015408b97a62e9409a8b94805717d4002860524321ee40b186bf0f861f1c09591070db607bc047849b02da2f4c5ca89e71706487c04584bf05b61af41a280c50196232c2cd859f029200ac44281a3012e0e441c780ad00661ca4046416d87be033400d8b8482c72d0459b801b168505865e980fb1729057e963815e80c31b5c030415fa3da007203dd4f100f5054609592c281270544049415da99a00120acc473000900b6016943c81af035c06f8025224d055e327946681e303c475f414f891618bc385814f002e477a0aacebf019e009406f905b207a1a7c824415382a63be40798f0682a70094067912a82a306dc354414f8e1a14942d4414d892a124c59a40b181623af204ad1e3012a477a0a5c0790bd905260ec818c828f21b44df41458d76512a0a1c43509ad04fe303800482234ddc3ed836081af3adc0688f0081733c240798efa816303cc75b4055a86e0152000c001108e4a42008c011006500de05c8036810f117c07c40298d7e1844a3c80290d51018e08c8051056500de2e185a8806300c403182cb006d018e01b80f9015100de01b80ed01be43c43f890f4806f3b7c06b803680631dbc01892f30a96018c076802521d21fc487740639dba02c401bc0631dc100c67f5827d05960ad40188ed1006e3b740588ee10596018e3f88eea806f021c770803722e63b949d48e9f00c63b9c3ec8eea80c7178c3b18063067e261201bc0870ede03849558e8f1dc21d0c74f80af000a00cc46d8ee70fb21f445898036810f4f9c9bb87db0fce3a3c74f8ee71dca08dc492806280630ad413e80ed010e00c43f890c6806309f415a8087004a03b401887f121d100c67f5803104361d0c3ec87f10fca43e487b87630f221cdc9d48f8700c623748f582530472200c40983a3104a43ea043c02501da00b47f590ef21fa43349f393770fb61f9c7a18f89010e223444591eb022208dc0319102827b) (ReplayFast.packedGroup 6 0x4fc00591e51d4203cc751400182120002006c03f01d2046a000c00101c200ca000c075016e0004084800d03be017c008807d00f602f4009920f00950036000810900ea009457e9213020204840348017001a00bc0948009002a252a006c00102120094135920b02422bf490981010a5601a4006802b00b24a14a4e8017281a47b4168800f10be1fe40048b5d009e205c00c402f8a560034a4e920b15fa2dac1c480b324be1fea012c1210125006674c80cf1e9d005ea4e940d23da02ec0bf800fa5f21f8c01a400180020484084800f008d00060078109000214cc08c400f81f6003c08487f1002e3f8c06c8091032207048ba80090c4e2d7200bc10901f61fc406b810901f61fc407187f50fb61f9c02d800f23ca4f4c01e80e7019a072c0e88bff0032117422f832316d600c2007c0ff02b601c43088637021201d400787410141003e084800f01fe2754529801c801f03fc0ad80710c2218dc1f8810900ea152c8ef800f0112005c198805b252e0804327401580b6013c053401180fe0042009c04d00a2023a007c00f019e0094726400f9ab203cc6a94007800e003c75f80db20a5001e0039048801f016c0aa4007801e142c0a9800f000e03c482940078fe2003c094951f01261dbc95592c700b61f6c3fa80230222001c1b88b98801f003c0318061258e40f402a90d9043a017400a827d0512020c036828d21fe4fd4009802f2a82025c7df8f4d0a8e510c45b939328ce1d547f38f8f0086419c1fc8117015e040a00ad2c721b2015c6f680ed226617040379067002a510c019864b1fcd00566f6864300ea1aa43288fe707f2005447088b924a621047df93a5226d015681e800f1bda547c8f1800d28fa030c2e0808c801f37b481e800b82ca01d402a800b001e00348ef8bfb0e1614a431680c080c3018c77c8f070e861dbc030826d0a59018602b876f0e8637b4a8f91e3258e4aac03a800d1dae3a9429780c30b82171478280611d2e1f6497980af1e1609f446d40639bda1dfc0678ef901923c144248f0d274a3aa403980570b8201bc96390671dae018c3218075010a1aa4036865104aa3ab2039c74d04d614b4007800d02ca2fec065406f80ae17040ab40638066510c3258eac80ab053c90940539ec6034c7b3404b80ea01c48fa403b8162033c01d404780a602e201dc03b0161011602590eb004a3b8a01dc025207500d6905852915fa14ac385826d0069008603a80710651000603a80b70076000404f80990a5a14ac09d8020808743647c7833f226900ee01d8001013e010ca278047010e01144138444808f011404f8054808b027c03a8611018a07040c140438076000404f8118807703ec3f88fe3209d000601d800101f500ee03a806f00e6379434b812100c90006023803b01f206bc052809b008639640e68001008a3ed47d98fe301e63eda022c643008a1dfc05a86550272210c8884045808a1954082910c808b40ac7f187f10121000607c80a50086073402286551fc60002022c0f9008639640228047007640dc0318fad020b18940048b5c80c7010c7d080470076026c0158063154a40dc80282810c4a2dca031c0f90136018a05ad10d222604e47da40a5827e029201dc07500e20234308831d063e031401d80a4808f01d4023808d063a428a023c0b5008e03e481340b5816a3ac4023c04700e615fc05241038466237413240d1820603440798fbc82073eec06e8fb881ff184406240fd85a60b5c1be91ba81f7048409440cb80ea18b202ac54b289e0152010c9d50c220704065400580420012074c225000901ee03d800481cb29cc00240e38246001206cc11f0009033608e80048197041400240c7820e0012062c7c10009030e09e8004805300a4002409181220012005c00b000901fe03f80048183064c00240bf82d2001205ec227000902de5088004807f00fc00240ad94960012053c1ef0009025ea9480048127530c002408fa57a0012046d2a90009022e10a800480eb1b6400240718d7e0012035c6dd0009019e437800480cb1bcc00240618dde001202fc6c30009015e36080048097033c0798edc807b1dbc96392ab06c1006e011801f00360dbc0668b3c803b165400e403b83824a72015c005244600ec0cb86d90dda015c02582e3062e51e46f9804303d21a8c08a802b0079015e911803b0dda065c0e8845308ae1fc401e878b00ae072c36c8df3003a1a8c07e811480af065c0e581d108a6115c01e878b0032497c19a4053819e0094896404b88b203e201dc197107a05ec002402b88ae0542011c03b174a008c5df800529da000c340804a804700ac5a084d500762e940118b59000a3e145ca8bd300ca487c1b3813129a900ae01d8ba5000a53c4001844b095a1b0c0ef802316b212e436d802b17660e5c26690bf285a00cc5ea8611012500ee01d8bbf00462d64002805316820364001805717aa00ac5d990bf017e1044019405780762efc21f802302ce2d62029c02316b200ec0a08bbe8077001401d804b84ae2f5201dc00500762ecc333816f006500ee002838d085e53349758b40805700ac0198011217e000a015c4b509aa0fa400280d9009650b40018bd502e6040c05f881103522e92011c0051f0a2e5443584d325ce11cc4178b4103ae00ec5d98023177e04ac167954b015654d45c18171084e12845d24023800a)) (q (ReplayFast.packedGroup 4 0x477c04587150015003e004806b03c2016c09f800127621b2c0138219075a4714014865b024a0102002c00d027e00240f0805b00d619440cf934b23be1c54002800b867603940258094800b003409f8009033e477c38a865103c2016c005950d002200140008faf0906004c038802101fe024c02580ad008a1fac01b83f1105a003c19294a901fa006a009c0091f5e120409f91df03c2016c00592c7002200140009437007602a416680a3049a1192006c0090022016c09f800d027e0462008c0090fb61fc407740058012016c09f8023098a019c27a847d2a6a051c07581ab015601ac000800300ca1a5c03880bf01ea00448e28077000a02a406382cb01a1004601180032a860016746809d031e0012007ce9501ba03cc749800b1d210026034800f001200440ae8b54802300245a784b700b6008c00780010006112c35c8497285a136c5ae891f132e4684162400f801e04fc000802c801f0044087805b027e00046c5800b1ec2004c78780e70556479400780f71ecd004e09f8d8b00b6002c7b080230b6e3da43f58f6e80230044087800100b604fc7b18013006601e40048b5a80273d8c00980df1d39004e0108afc8023043c000805b027e00447878f631ec20aac06a8e9c8023043c02d8023027e3d842db80530fce3da2007cd4500b6) (q (ReplayFast.packedGroup 3 0x4fc0048001024201ac0408065008e01c4011808106ba527400f87a7000d0006004806b001a00040018065017e01c409340038012003409f800100b6000c00280490102019c3fb87f1001e002c59992ad16cd003e2358465001601ac265950d0426510c207801d23da0b42002c00902b20012006c1590011002e16b815f05a9001609f8001000a1fd43f187ef02561fdc00580a925b60aec1be83ad000204fc054827d00b60aac004806b00ca08447d7808b00e2294c24084cb15fa0f740898038801700143fb8ec2800b016c09f8011000a00349d1816500750016004806b03c2016c09f800d001e19440cf934b000a) (ReplayFast.packedGroup 0 0x24204a402d80050022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35295 : (runProg 6 (evenMask 217) (s35295,get4 s35295 0) p35295).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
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
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [14] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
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
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [12] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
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
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h44 h60 h62 h64 h72 h80 h103 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u126 := (R u62 Z3158 62)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s35295 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u120 Z2892 120),(R (R Z7411 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z742,(R (R Z4029 u8 8) u72 72),Z742,Z742⟩,⟨Z1384,Z4952,Z1384,Z1384⟩,⟨(R (R Z2055 u8 8) u56 56),Z6362,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩⟩,⟨⟨Z141,Z3328,Z7497,Z141⟩,⟨Z991,Z4254,Z991,Z991⟩,⟨(R u93 Z1489 93),Z5226,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 (R u44 Z2258 44) 60),(R Z6686 u64 64),(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩⟩,⟨⟨(R Z323 u8 8),Z3563,(R Z7677 u64 64),(R Z323 u8 8)⟩,⟨Z1116,Z4600,Z1116,Z1116⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5525,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2493 49),(R Z6855 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z531,Z3823,Z531,Z531⟩,⟨Z1238,(R (R Z4803 u8 8) u72 72),Z1238,Z1238⟩,⟨Z1850,Z6090,Z1850,Z1850⟩,⟨(R Z2651 u56 56),Z7093,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2992,(R (R Z7432 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4079,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1410,Z5003,Z1410,Z1410⟩,⟨Z2146,Z6438,Z2146,Z2146⟩⟩,⟨⟨(R Z188 u72 72),Z3378,Z7519,(R Z188 u72 72)⟩,⟨Z1007,Z4342,Z1007,Z1007⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5279,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2321 109),Z6738,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u65 Z434 65),Z3616,Z7730,(R u65 Z434 65)⟩,⟨Z1143,(R (R Z4739 u8 8) u72 72),Z1143,Z1143⟩,⟨Z1752,Z5619,Z1752,Z1752⟩,⟨(R u113 Z2517 113),(R (R Z6934 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z557,Z3879,Z557,Z557⟩,⟨Z1304,(R (R Z4827 u8 8) u72 72),Z1304,Z1304⟩,⟨(R u45 Z1886 45),Z6158,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u62 Z2742 62),(R (R Z7193 u16 16) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u60 (R u44 Z3055 44) 60),(R (R Z7451 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z922,Z4136,Z922,Z922⟩,⟨Z1427,Z5064,Z1427,Z1427⟩,⟨(R Z2188 u108 108),Z6514,(R Z2188 u108 108),(R Z2188 u108 108)⟩⟩,⟨⟨Z244,Z3456,Z7562,Z244⟩,⟨Z1030,Z4396,Z1030,Z1030⟩,⟨(R u93 Z1580 93),Z5353,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2357 109),(R (R Z6791 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z481,Z3679,Z481,Z481⟩,⟨Z1169,(R (R Z4759 u8 8) u72 72),Z1169,Z1169⟩,⟨Z1791,Z5838,Z1791,Z1791⟩,⟨(R u113 Z2550 113),Z6979,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z593,(R (R Z3986 u8 8) u72 72),Z593,Z593⟩,⟨Z1336,(R (R (R Z4851 u8 8) u72 72) u103 103),Z1336,Z1336⟩,⟨Z1951,Z6238,Z1951,Z1951⟩,⟨(R (R Z2812 u56 56) u63 63),(R Z7291 u64 64),(R (R Z2812 u56 56) u63 63),(R (R Z2812 u56 56) u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u127 (R Z3258 u125 125) 127),(R (R Z7477 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z959,Z4202,Z959,Z959⟩,⟨Z1456,Z5193,Z1456,Z1456⟩,⟨Z2241,Z6590,Z2241,Z2241⟩⟩,⟨⟨Z292,Z3503,Z7637,Z292⟩,⟨(R u93 Z1076 93),Z4487,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5434,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u109 Z2421 109),Z6821,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z504,Z3759,Z504,Z504⟩,⟨Z1197,(R (R Z4779 u8 8) u72 72),Z1197,Z1197⟩,⟨(R u44 Z1826 44),Z6022,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u49 Z2587 49),(R (R Z7072 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4010 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1356,(R (R Z4883 u8 8) u72 72),Z1356,Z1356⟩,⟨Z1984,(R (R Z6306 u16 16) u80 80),Z1984,Z1984⟩,⟨(R u120 Z2875 120),Z7318,(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u113 Z2921 113),(R (R Z7417 u16 16) u80 80),(R u1 Z16 1)⟩,⟨Z750,Z4050,Z750,Z750⟩,⟨Z1391,(R Z4958 u103 103),Z1391,Z1391⟩,⟨(R (R Z2078 u72 72) u103 103),Z6386,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩⟩,⟨⟨(R Z163 u8 8),Z3339,Z7501,(R Z163 u8 8)⟩,⟨Z995,Z4265,Z995,Z995⟩,⟨(R u93 Z1494 93),Z5230,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u44 Z2264 44),(R Z6706 u64 64),(R u44 Z2264 44),(R u44 Z2264 44)⟩⟩,⟨⟨(R Z347 u72 72),Z3574,(R Z7686 u64 64),(R Z347 u72 72)⟩,⟨Z1122,(R Z4628 u103 103),Z1122,Z1122⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5552,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2505 49),(R Z6873 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z541,Z3841,Z541,Z541⟩,⟨(R Z1248 u72 72),(R (R Z4807 u8 8) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z1857,Z6106,Z1857,Z1857⟩,⟨(R u120 Z2667 120),(R Z7117 u64 64),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z2996 u124 124),(R (R Z7436 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4088,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1414,Z5014,Z1414,Z1414⟩,⟨Z2154,Z6454,Z2154,Z2154⟩⟩,⟨⟨(R Z192 u72 72),Z3408,Z7525,(R Z192 u72 72)⟩,⟨Z1018,Z4348,Z1018,Z1018⟩,⟨(R u93 Z1529 93),Z5313,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6759,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R u65 Z447 65),Z3632,Z7742,(R u65 Z447 65)⟩,⟨Z1147,(R (R (R Z4743 u8 8) u72 72) u103 103),Z1147,Z1147⟩,⟨Z1759,Z5656,Z1759,Z1759⟩,⟨Z2522,(R (R Z6942 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z562,Z3923,Z562,Z562⟩,⟨Z1315,(R (R Z4831 u8 8) u72 72),Z1315,Z1315⟩,⟨(R Z1920 u103 103),Z6170,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2757 u56 56),Z7202,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u60 (R u44 Z3066 44) 60),(R (R Z7456 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z927,Z4146,Z927,Z927⟩,⟨(R u60 Z1431 60),Z5079,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u44 Z2198 44),Z6534,(R u44 Z2198 44),(R u44 Z2198 44)⟩⟩,⟨⟨Z257,Z3463,Z7572,Z257⟩,⟨Z1034,Z4426,Z1034,Z1034⟩,⟨(R u93 Z1590 93),Z5373,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2364 109),Z6800,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z489,Z3689,Z489,Z489⟩,⟨Z1179,(R (R Z4763 u8 8) u72 72),Z1179,Z1179⟩,⟨(R Z1813 u103 103),(R (R Z5970 u16 16) u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2554 113),(R Z7000 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z3992 u8 8) u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1343,(R (R Z4859 u8 8) u72 72),Z1343,Z1343⟩,⟨Z1962,Z6254,Z1962,Z1962⟩,⟨(R u120 Z2820 120),(R (R Z7299 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u127 (R Z3263 u125 125) 127),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u1 Z103 1)⟩,⟨Z968,Z4210,Z968,Z968⟩,⟨(R Z1464 u124 124),Z5201,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u44 Z2246 44),Z6610,(R u44 Z2246 44),(R u44 Z2246 44)⟩⟩,⟨⟨(R Z296 u72 72),Z3528,Z7644,(R Z296 u72 72)⟩,⟨Z1091,Z4519,Z1091,Z1091⟩,⟨Z1643,(R Z5456 u103 103),Z1643,Z1643⟩,⟨(R (R Z2459 u16 16) u64 64),Z6826,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z508,Z3765,Z508,Z508⟩,⟨Z1202,(R (R Z4787 u8 8) u72 72),Z1202,Z1202⟩,⟨Z1830,Z6038,Z1830,Z1830⟩,⟨(R u49 Z2591 49),(R (R Z7077 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z688,(R (R Z4014 u8 8) u72 72),Z688,Z688⟩,⟨Z1360,Z4910,Z1360,Z1360⟩,⟨Z1996,(R (R Z6318 u16 16) u80 80),Z1996,Z1996⟩,⟨(R u120 Z2879 120),(R (R Z7398 u16 16) u80 80),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2946,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u65 Z21 65)⟩,⟨(R Z772 u80 80),Z4062,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1395,Z4967,Z1395,Z1395⟩,⟨(R u109 Z2110 109),Z6402,(R u109 Z2110 109),(R u109 Z2110 109)⟩⟩,⟨⟨(R Z167 u8 8),Z3355,Z7508,(R Z167 u8 8)⟩,⟨Z999,Z4318,Z999,Z999⟩,⟨(R u29 Z1501 29),Z5249,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2303 45),Z6721,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3591,Z7695,(R (R Z351 u72 72) u103 103)⟩,⟨Z1132,Z4654,Z1132,Z1132⟩,⟨Z1733,Z5587,Z1733,Z1733⟩,⟨(R u113 Z2509 113),Z6892,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z545,Z3866,Z545,Z545⟩,⟨(R u29 Z1261 29),(R (R Z4815 u8 8) u72 72),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z1866 u108 108),Z6122,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u49 Z2682 49),(R Z7162 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u60 Z3008 60),(R (R Z7441 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z901,Z4095,Z901,Z901⟩,⟨Z1418,(R Z5029 u103 103),Z1418,Z1418⟩,⟨Z2179,Z6474,Z2179,Z2179⟩⟩,⟨⟨(R u1 Z200 1),Z3417,Z7535,(R u1 Z200 1)⟩,⟨Z1022,Z4378,Z1022,Z1022⟩,⟨(R Z1552 u126 126),Z5317,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u45 Z2333 45),(R (R Z6780 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z465,Z3641,Z7770,Z465⟩,⟨Z1152,(R (R Z4751 u8 8) u72 72),Z1152,Z1152⟩,⟨Z1763,(R Z5717 u103 103),Z1763,Z1763⟩,⟨(R u49 Z2526 49),Z6953,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z567,(R (R Z3976 u8 8) u72 72),Z567,Z567⟩,⟨Z1321,(R (R Z4839 u8 8) u72 72),Z1321,Z1321⟩,⟨Z1936,Z6190,Z1936,Z1936⟩,⟨(R u120 Z2772 120),(R Z7237 u64 64),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R u60 Z3074 60) u64 64),(R (R Z7462 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z932,Z4164,Z932,Z932⟩,⟨Z1441,Z5106,Z1441,Z1441⟩,⟨Z2230,Z6554,Z2230,Z2230⟩⟩,⟨⟨(R Z269 u8 8),Z3488,Z7582,(R Z269 u8 8)⟩,⟨Z1038,Z4443,Z1038,Z1038⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5384,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u45 Z2386 45),Z6806,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z496,Z3729,Z496,Z496⟩,⟨Z1186,(R (R Z4771 u8 8) u72 72),Z1186,Z1186⟩,⟨Z1818,Z5986,Z1818,Z1818⟩,⟨(R u113 Z2558 113),(R Z7026 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z3997 u8 8) u72 72),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1347,(R (R Z4863 u8 8) u72 72),Z1347,Z1347⟩,⟨Z1969,Z6274,Z1969,Z1969⟩,⟨(R u120 Z2867 120),Z7307,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u120 Z3310 120),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u65 Z117 65)⟩,⟨Z980,Z4219,Z980,Z980⟩,⟨(R u29 Z1473 29),Z5212,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 (R u44 Z2250 44) 60),(R Z6626 u64 64),(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩⟩,⟨⟨Z300,Z3542,Z7652,Z300⟩,⟨Z1102,Z4531,Z1102,Z1102⟩,⟨Z1654,(R Z5473 u103 103),Z1654,Z1654⟩,⟨(R (R Z2483 u80 80) u108 108),Z6836,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z512,Z3794,Z512,Z512⟩,⟨(R Z1223 u56 56),(R (R (R Z4791 u8 8) u72 72) u103 103),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z1834,Z6054,Z1834,Z1834⟩,⟨(R u113 Z2605 113),Z7082,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z714,(R (R (R Z4019 u8 8) u72 72) u103 103),Z714,Z714⟩,⟨Z1368,Z4923,Z1368,Z1368⟩,⟨Z2001,(R (R Z6337 u16 16) u80 80),Z2001,Z2001⟩,⟨(R u120 Z2883 120),(R (R Z7402 u16 16) u80 80),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u62 (R u60 Z2959 60) 62),(R (R Z7426 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z830,Z4071,Z830,Z830⟩,⟨Z1406,Z4973,Z1406,Z1406⟩,⟨Z2136,Z6418,Z2136,Z2136⟩⟩,⟨⟨Z181,Z3366,Z7513,Z181⟩,⟨Z1003,Z4336,Z1003,Z1003⟩,⟨(R u29 Z1505 29),Z5259,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2315 109),Z6728,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u1 Z414 1),Z3596,Z7718,(R u1 Z414 1)⟩,⟨Z1137,(R (R Z4735 u8 8) u72 72),Z1137,Z1137⟩,⟨Z1737,Z5608,Z1737,Z1737⟩,⟨(R u113 Z2513 113),(R Z6916 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z550,Z3875,Z550,Z550⟩,⟨(R u93 Z1286 93),(R (R Z4819 u8 8) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z1870 u108 108),Z6138,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2720 113),(R (R Z7189 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 Z3042 127),(R (R Z7445 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z907,Z4126,Z907,Z907⟩,⟨(R u60 Z1423 60),Z5059,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R Z2184 u108 108),Z6494,(R Z2184 u108 108),(R Z2184 u108 108)⟩⟩,⟨⟨(R u65 Z227 65),Z3427,Z7552,(R u65 Z227 65)⟩,⟨Z1026,Z4388,Z1026,Z1026⟩,⟨(R u29 Z1556 29),Z5331,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z6784 u16 16) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z475,Z3647,Z7840,Z475⟩,⟨Z1158,(R (R Z4755 u8 8) u72 72),Z1158,Z1158⟩,⟨Z1783,(R Z5753 u103 103),Z1783,Z1783⟩,⟨(R u49 Z2530 49),(R Z6958 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z579,(R (R Z3980 u8 8) u72 72),Z579,Z579⟩,⟨Z1329,(R (R Z4843 u8 8) u72 72),Z1329,Z1329⟩,⟨Z1945,Z6210,Z1945,Z1945⟩,⟨Z2787,Z7248,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u62 (R Z3183 u61 61) 62),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u1 Z89 1)⟩,⟨Z941,Z4195,Z941,Z941⟩,⟨Z1447,Z5141,Z1447,Z1447⟩,⟨(R Z2237 u108 108),Z6570,(R Z2237 u108 108),(R Z2237 u108 108)⟩⟩,⟨⟨Z282,Z3496,Z7618,Z282⟩,⟨Z1042,Z4470,Z1042,Z1042⟩,⟨(R Z1628 u64 64),Z5421,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u109 Z2409 109),Z6815,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z500,Z3739,Z500,Z500⟩,⟨Z1192,(R (R Z4775 u8 8) u72 72),Z1192,Z1192⟩,⟨Z1822,Z6006,Z1822,Z1822⟩,⟨(R u49 Z2577 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4006 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1352,(R (R Z4871 u8 8) u72 72),Z1352,Z1352⟩,⟨Z1974,(R (R Z6294 u16 16) u80 80),Z1974,Z1974⟩,⟨(R u120 Z2871 120),Z7311,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3320,Z7491,(R u65 Z127 65)⟩,⟨Z986,Z4226,Z986,Z986⟩,⟨(R u93 Z1484 93),Z5216,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u60 (R u44 Z2254 44) 60),Z6666,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩⟩,⟨⟨Z318,Z3550,Z7663,Z318⟩,⟨Z1108,Z4594,Z1108,Z1108⟩,⟨(R Z1658 u80 80),(R Z5483 u103 103),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6843,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z524,Z3813,Z524,Z524⟩,⟨Z1228,(R (R Z4799 u8 8) u72 72),Z1228,Z1228⟩,⟨(R u44 Z1838 44),Z6070,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2615 113),Z7086,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4024 u8 8) u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1380,Z4938,Z1380,Z1380⟩,⟨Z2032,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2032,Z2032⟩,⟨(R u120 Z2887 120),(R (R Z7407 u16 16) u80 80),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2893,(R (R Z7412 u16 16) u80 80),(R u1 Z4 1)⟩,⟨(R Z745 u16 16),(R (R Z4030 u8 8) u72 72),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1385,Z4954,Z1385,Z1385⟩,⟨(R u120 Z2068 120),Z6366,(R u120 Z2068 120),(R u120 Z2068 120)⟩⟩,⟨⟨Z157,Z3333,Z7498,Z157⟩,⟨Z992,Z4255,Z992,Z992⟩,⟨(R u93 Z1490 93),(R Z5227 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 (R u44 Z2259 44) 60),Z6690,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩⟩,⟨⟨(R Z325 u8 8),Z3564,Z7678,(R Z325 u8 8)⟩,⟨Z1117,(R Z4621 u103 103),Z1117,Z1117⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5533,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2494 49),Z6857,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z533,Z3824,Z533,Z533⟩,⟨(R u120 Z1240 120),(R (R Z4804 u8 8) u72 72),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z1851,Z6094,Z1851,Z1851⟩,⟨(R u120 Z2660 120),(R Z7094 u64 64),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z2993 u124 124) u126 126),(R (R (R Z7433 u16 16) u64 64) u80 80),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4080,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1411,(R Z5004 u103 103),Z1411,Z1411⟩,⟨(R u44 Z2150 44),Z6442,(R u44 Z2150 44),(R u44 Z2150 44)⟩⟩,⟨⟨(R Z189 u72 72),Z3382,Z7520,(R Z189 u72 72)⟩,⟨Z1008,Z4343,Z1008,Z1008⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5285 u103 103),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2322 109),Z6742,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u65 Z440 65),Z3618,(R Z7731 u64 64),(R u65 Z440 65)⟩,⟨Z1144,(R (R Z4740 u8 8) u72 72),Z1144,Z1144⟩,⟨Z1753,Z5632,Z1753,Z1753⟩,⟨(R u113 Z2518 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z559,Z3881,Z559,Z559⟩,⟨Z1307,(R (R Z4828 u8 8) u72 72),Z1307,Z1307⟩,⟨(R u109 Z1905 109),Z6162,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u62 Z2743 62),(R (R Z7199 u16 16) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u60 (R u44 Z3060 44) 60),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u65 Z63 65)⟩,⟨Z923,Z4138,Z923,Z923⟩,⟨(R u60 Z1428 60),(R Z5065 u103 103),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2189,Z6518,Z2189,Z2189⟩⟩,⟨⟨Z247,Z3458,(R Z7565 u64 64),Z247⟩,⟨Z1031,Z4398,Z1031,Z1031⟩,⟨(R u93 Z1581 93),Z5357,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2359 109),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z483,Z3680,Z483,Z483⟩,⟨Z1170,(R (R (R Z4760 u8 8) u72 72) u103 103),Z1170,Z1170⟩,⟨Z1799,Z5954,Z1799,Z1799⟩,⟨(R u113 Z2551 113),(R Z6981 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z594,(R (R Z3988 u8 8) u72 72),Z594,Z594⟩,⟨Z1337,(R (R Z4852 u8 8) u72 72),Z1337,Z1337⟩,⟨Z1954,Z6242,Z1954,Z1954⟩,⟨(R u127 (R u120 Z2815 120) 127),(R (R Z7293 u16 16) u80 80),(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u127 (R Z3259 u125 125) 127),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u1 Z100 1)⟩,⟨Z960,Z4204,Z960,Z960⟩,⟨(R Z1461 u124 124),Z5196,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u44 Z2243 44),Z6594,(R u44 Z2243 44),(R u44 Z2243 44)⟩⟩,⟨⟨Z293,Z3505,Z7640,Z293⟩,⟨(R u93 Z1077 93),Z4488,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1637,Z5445,Z1637,Z1637⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6823,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z505,Z3762,Z505,Z505⟩,⟨Z1198,(R (R Z4784 u8 8) u72 72),Z1198,Z1198⟩,⟨(R u44 Z1827 44),(R Z6026 u64 64),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u49 Z2588 49),(R (R Z7073 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4011 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1357,(R (R Z4884 u8 8) u72 72),Z1357,Z1357⟩,⟨Z1987,(R (R Z6309 u16 16) u80 80),Z1987,Z1987⟩,⟨(R u120 Z2876 120),(R Z7319 u64 64),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u113 Z2933 113),(R (R Z7418 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z767,Z4052,Z767,Z767⟩,⟨Z1392,Z4959,Z1392,Z1392⟩,⟨Z2083,Z6390,Z2083,Z2083⟩⟩,⟨⟨(R Z164 u8 8),Z3351,Z7502,(R Z164 u8 8)⟩,⟨Z996,Z4280,Z996,Z996⟩,⟨(R u93 Z1496 93),Z5237,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2297 45),(R Z6710 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3575,(R Z7687 u64 64),(R (R Z348 u72 72) u103 103)⟩,⟨Z1124,Z4650,Z1124,Z1124⟩,⟨Z1712,(R Z5559 u103 103),Z1712,Z1712⟩,⟨(R u113 Z2506 113),Z6874,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z542,Z3854,Z542,Z542⟩,⟨Z1254,(R (R Z4808 u8 8) u72 72),Z1254,Z1254⟩,⟨Z1860,(R (R Z6110 u16 16) u80 80),Z1860,Z1860⟩,⟨Z2670,Z7125,Z2670,Z2670⟩⟩⟩,⟨⟨⟨Z35,(R Z2997 u126 126),(R (R Z7438 u16 16) u80 80),Z35⟩,⟨Z883,(R Z4091 u103 103),Z883,Z883⟩,⟨Z1415,Z5015,Z1415,Z1415⟩,⟨Z2156,Z6458,Z2156,Z2156⟩⟩,⟨⟨(R Z193 u72 72),Z3410,Z7528,(R Z193 u72 72)⟩,⟨Z1019,Z4350,Z1019,Z1019⟩,⟨(R u93 Z1531 93),Z5314,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2329,(R (R Z6764 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨Z455,Z3633,Z7754,Z455⟩,⟨Z1148,(R (R Z4744 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1760,Z5658,Z1760,Z1760⟩,⟨(R u49 Z2523 49),(R (R Z6944 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z563,(R (R Z3973 u8 8) u72 72),Z563,Z563⟩,⟨Z1316,(R (R Z4832 u8 8) u72 72),Z1316,Z1316⟩,⟨Z1924,Z6178,Z1924,Z1924⟩,⟨(R u120 Z2763 120),Z7203,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u60 Z3067 60),(R (R Z7457 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z929,Z4148,Z929,Z929⟩,⟨(R u60 Z1432 60),Z5092,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u44 Z2199 44),Z6538,(R u44 Z2199 44),(R u44 Z2199 44)⟩⟩,⟨⟨Z264,Z3464,Z7575,Z264⟩,⟨Z1035,Z4428,Z1035,Z1035⟩,⟨(R u93 Z1591 93),Z5375,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2382,Z6801,Z2382,Z2382⟩⟩,⟨⟨Z491,Z3690,Z491,Z491⟩,⟨Z1180,(R (R Z4768 u8 8) u72 72),Z1180,Z1180⟩,⟨(R Z1814 u103 103),Z5974,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2555 113),(R Z7008 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z3994 u8 8) u72 72),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1344,(R (R (R Z4860 u8 8) u72 72) u103 103),Z1344,Z1344⟩,⟨Z1963,Z6258,Z1963,Z1963⟩,⟨(R u127 (R u120 Z2822 120) 127),(R (R Z7301 u16 16) u80 80),(R u127 (R u120 Z2822 120) 127),(R u127 (R u120 Z2822 120) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u127 (R u120 Z3298 120) 127),(R (R Z7484 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z969,Z4211,Z969,Z969⟩,⟨(R Z1465 u124 124),Z5209,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u44 Z2247 44),Z6614,(R u44 Z2247 44),(R u44 Z2247 44)⟩⟩,⟨⟨(R Z297 u72 72),Z3531,Z7646,(R Z297 u72 72)⟩,⟨Z1095,(R Z4522 u103 103),Z1095,Z1095⟩,⟨Z1645,Z5457,Z1645,Z1645⟩,⟨Z2469,(R Z6828 u64 64),Z2469,Z2469⟩⟩,⟨⟨Z509,Z3767,Z509,Z509⟩,⟨Z1203,(R (R Z4788 u8 8) u72 72),Z1203,Z1203⟩,⟨Z1831,(R (R Z6042 u16 16) u80 80),Z1831,Z1831⟩,⟨(R u113 Z2602 113),(R (R Z7079 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4015 u8 8) u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1362,(R Z4913 u103 103),Z1362,Z1362⟩,⟨Z1998,(R (R Z6326 u16 16) u80 80),Z1998,Z1998⟩,⟨(R u120 Z2880 120),(R (R Z7399 u16 16) u80 80),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u62 (R u60 Z2947 60) 62),(R (R Z7423 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R Z773 u80 80),Z4063,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1396,Z4969,Z1396,Z1396⟩,⟨(R u109 Z2115 109),Z6406,(R u109 Z2115 109),(R u109 Z2115 109)⟩⟩,⟨⟨Z175,Z3357,Z7509,Z175⟩,⟨Z1000,Z4319,Z1000,Z1000⟩,⟨(R u29 Z1502 29),(R Z5250 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6722,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨(R Z352 u103 103),Z3593,Z7699,(R Z352 u103 103)⟩,⟨Z1133,Z4674,Z1133,Z1133⟩,⟨Z1734,Z5593,Z1734,Z1734⟩,⟨(R u113 Z2510 113),Z6896,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z546,Z3868,Z546,Z546⟩,⟨(R u29 Z1266 29),(R (R Z4816 u8 8) u72 72),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1867,Z6126,Z1867,Z1867⟩,⟨(R u113 Z2708 113),(R Z7169 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u60 Z3009 60),(R (R Z7442 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z904,Z4096,Z904,Z904⟩,⟨Z1419,(R Z5030 u103 103),Z1419,Z1419⟩,⟨Z2180,Z6478,Z2180,Z2180⟩⟩,⟨⟨(R u1 Z201 1),Z3418,Z7536,(R u1 Z201 1)⟩,⟨Z1023,Z4384,Z1023,Z1023⟩,⟨Z1553,Z5318,Z1553,Z1553⟩,⟨(R u45 Z2334 45),(R (R Z6781 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z466,Z3642,Z7803,Z466⟩,⟨Z1153,(R (R Z4752 u8 8) u72 72),Z1153,Z1153⟩,⟨Z1765,Z5719,Z1765,Z1765⟩,⟨(R u49 Z2527 49),Z6954,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u44 Z569 44),(R (R Z3977 u8 8) u72 72),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1322,(R (R Z4840 u8 8) u72 72),Z1322,Z1322⟩,⟨Z1937,Z6194,Z1937,Z1937⟩,⟨(R u120 Z2773 120),Z7238,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7463 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z933,Z4168,Z933,Z933⟩,⟨Z1442,Z5108,Z1442,Z1442⟩,⟨Z2232,Z6558,Z2232,Z2232⟩⟩,⟨⟨(R Z270 u8 8),Z3489,Z7583,(R Z270 u8 8)⟩,⟨Z1039,Z4444,Z1039,Z1039⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5397,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u45 Z2393 45),Z6807,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z497,Z3733,Z497,Z497⟩,⟨Z1187,(R (R Z4772 u8 8) u72 72),Z1187,Z1187⟩,⟨Z1819,Z5990,Z1819,Z1819⟩,⟨Z2574,(R Z7030 u64 64),Z2574,Z2574⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z3998 u8 8) u72 72),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1348,(R (R (R Z4868 u8 8) u72 72) u103 103),Z1348,Z1348⟩,⟨Z1971,Z6278,Z1971,Z1971⟩,⟨(R u120 Z2868 120),Z7308,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3317,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u65 Z118 65)⟩,⟨Z983,Z4220,Z983,Z983⟩,⟨(R u29 Z1474 29),Z5213,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u44 Z2251 44),Z6654,(R u44 Z2251 44),(R u44 Z2251 44)⟩⟩,⟨⟨Z315,Z3545,Z7654,Z315⟩,⟨Z1105,Z4553,Z1105,Z1105⟩,⟨(R Z1655 u80 80),Z5474,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6839,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z518,Z3799,Z518,Z518⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z4792 u8 8) u72 72),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u44 Z1835 44),Z6058,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2612 113),Z7083,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z718 u80 80),(R (R (R Z4020 u8 8) u72 72) u103 103),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1369,Z4927,Z1369,Z1369⟩,⟨Z2002,(R (R Z6338 u16 16) u80 80),Z2002,Z2002⟩,⟨(R u120 Z2884 120),(R (R Z7403 u16 16) u80 80),(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u60 Z2962 60),(R (R Z7428 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4074,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1407,Z4979,Z1407,Z1407⟩,⟨(R u44 Z2138 44),Z6426,(R u44 Z2138 44),(R u44 Z2138 44)⟩⟩,⟨⟨Z182,Z3372,Z7516,Z182⟩,⟨Z1004,(R Z4338 u103 103),Z1004,Z1004⟩,⟨(R u29 Z1506 29),(R Z5260 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2317 109),(R Z6730 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u1 Z420 1),Z3613,Z7720,(R u1 Z420 1)⟩,⟨Z1139,(R (R Z4736 u8 8) u72 72),Z1139,Z1139⟩,⟨Z1749,(R Z5609 u103 103),Z1749,Z1749⟩,⟨(R u113 Z2514 113),(R Z6931 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z551,Z3876,Z551,Z551⟩,⟨(R u93 Z1287 93),(R (R Z4820 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1871,Z6146,Z1871,Z1871⟩,⟨(R u113 Z2726 113),(R (R Z7190 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u127 Z3043 127),(R (R Z7447 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z908,Z4127,Z908,Z908⟩,⟨Z1424,Z5060,Z1424,Z1424⟩,⟨(R Z2185 u108 108),Z6498,(R Z2185 u108 108),(R Z2185 u108 108)⟩⟩,⟨⟨(R u65 Z232 65),Z3451,Z7553,(R u65 Z232 65)⟩,⟨Z1027,(R Z4392 u103 103),Z1027,Z1027⟩,⟨(R u29 Z1564 29),(R Z5332 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2338 45),(R (R Z6785 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z476,Z3649,(R Z7841 u64 64),Z476⟩,⟨Z1165,(R (R Z4756 u8 8) u72 72),Z1165,Z1165⟩,⟨Z1787,Z5754,Z1787,Z1787⟩,⟨(R u49 Z2531 49),Z6962,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z3982 u8 8) u72 72),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1330,(R (R Z4844 u8 8) u72 72),Z1330,Z1330⟩,⟨Z1946,Z6218,Z1946,Z1946⟩,⟨Z2806,Z7251,Z2806,Z2806⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u127 Z3242 127),(R (R Z7474 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z953,Z4196,Z953,Z953⟩,⟨Z1450,Z5148,Z1450,Z1450⟩,⟨(R Z2238 u108 108),Z6578,(R Z2238 u108 108),(R Z2238 u108 108)⟩⟩,⟨⟨Z283,Z3498,(R Z7622 u64 64),Z283⟩,⟨(R u29 Z1044 29),Z4478,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5422,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6818,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z501,Z3741,Z501,Z501⟩,⟨Z1193,(R (R (R Z4776 u8 8) u72 72) u103 103),Z1193,Z1193⟩,⟨(R u44 Z1823 44),Z6010,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2578 49),(R (R Z7069 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4007 u8 8) u72 72),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1353,(R (R (R Z4876 u8 8) u72 72) u103 103),Z1353,Z1353⟩,⟨Z1975,(R (R Z6298 u16 16) u80 80),Z1975,Z1975⟩,⟨(R u120 Z2872 120),Z7314,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3323,Z7492,(R u65 Z128 65)⟩,⟨Z988,Z4227,Z988,Z988⟩,⟨(R u93 Z1485 93),Z5223,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u44 Z2255 44),(R Z6670 u64 64),(R u44 Z2255 44),(R u44 Z2255 44)⟩⟩,⟨⟨Z320,Z3553,Z7664,Z320⟩,⟨Z1111,Z4595,Z1111,Z1111⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5511,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2490 49),(R Z6847 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z525,Z3816,Z525,Z525⟩,⟨(R u120 Z1231 120),(R (R Z4800 u8 8) u72 72),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z1845,Z6078,Z1845,Z1845⟩,⟨(R u113 Z2616 113),Z7089,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z722,(R (R Z4025 u8 8) u72 72),Z722,Z722⟩,⟨Z1381,Z4942,Z1381,Z1381⟩,⟨Z2035,Z6350,Z2035,Z2035⟩,⟨(R u120 Z2888 120),(R (R Z7408 u16 16) u80 80),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u49 Z2902 49),(R (R Z7414 u16 16) u80 80),(R u1 Z7 1)⟩,⟨(R Z747 u16 16),(R (R Z4031 u8 8) u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1388,Z4955,Z1388,Z1388⟩,⟨(R u120 Z2070 120),Z6378,(R u120 Z2070 120),(R u120 Z2070 120)⟩⟩,⟨⟨Z161,Z3335,Z7499,Z161⟩,⟨Z993,Z4256,Z993,Z993⟩,⟨(R u93 Z1491 93),Z5228,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u60 (R u44 Z2261 44) 60),Z6694,(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩⟩,⟨⟨Z340,Z3566,(R Z7681 u64 64),Z340⟩,⟨Z1119,(R Z4623 u103 103),Z1119,Z1119⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5542,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2497 49),Z6858,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z536,Z3825,Z536,Z536⟩,⟨(R u120 Z1242 120),(R (R (R Z4805 u8 8) u72 72) u103 103),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z1854,(R Z6098 u64 64),Z1854,Z1854⟩,⟨(R u120 Z2661 120),(R Z7106 u64 64),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z2994 u124 124) u126 126),(R (R Z7434 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4083,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1412,Z5005,Z1412,Z1412⟩,⟨(R u44 Z2151 44),(R Z6446 u64 64),(R u44 Z2151 44),(R u44 Z2151 44)⟩⟩,⟨⟨(R Z190 u72 72),Z3384,(R Z7521 u64 64),(R Z190 u72 72)⟩,⟨Z1009,Z4344,Z1009,Z1009⟩,⟨(R u93 Z1527 93),(R Z5286 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2324 109),Z6743,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u65 Z441 65),Z3619,Z7735,(R u65 Z441 65)⟩,⟨Z1145,(R (R Z4741 u8 8) u72 72),Z1145,Z1145⟩,⟨Z1755,Z5633,Z1755,Z1755⟩,⟨(R u113 Z2519 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z560,Z3899,Z560,Z560⟩,⟨Z1309,(R (R Z4829 u8 8) u72 72),Z1309,Z1309⟩,⟨(R u109 Z1906 109),(R Z6165 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2744,(R (R Z7200 u16 16) u80 80),Z2744,Z2744⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u60 Z3061 60),(R (R Z7453 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z924,Z4140,Z924,Z924⟩,⟨(R u60 Z1429 60),Z5066,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u44 Z2191 44),Z6522,(R u44 Z2191 44),(R u44 Z2191 44)⟩⟩,⟨⟨Z255,Z3460,Z7567,Z255⟩,⟨Z1032,Z4402,Z1032,Z1032⟩,⟨(R u93 Z1582 93),Z5363,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2360 109),Z6793,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z486,Z3682,Z486,Z486⟩,⟨Z1172,(R (R Z4761 u8 8) u72 72),Z1172,Z1172⟩,⟨Z1800,Z5958,Z1800,Z1800⟩,⟨(R u113 Z2552 113),Z6995,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z599,(R (R Z3990 u8 8) u72 72),Z599,Z599⟩,⟨Z1341,(R (R Z4853 u8 8) u72 72),Z1341,Z1341⟩,⟨Z1957,Z6246,Z1957,Z1957⟩,⟨(R u120 Z2817 120),(R (R Z7295 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u127 (R Z3260 u125 125) 127),(R (R Z7480 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z962,Z4206,Z962,Z962⟩,⟨(R Z1462 u124 124),Z5197,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u44 Z2244 44),(R Z6598 u64 64),(R u44 Z2244 44),(R u44 Z2244 44)⟩⟩,⟨⟨(R Z294 u72 72),Z3506,(R Z7642 u64 64),(R Z294 u72 72)⟩,⟨(R u93 Z1082 93),Z4514,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1639,(R Z5446 u103 103),Z1639,Z1639⟩,⟨Z2435,Z6824,Z2435,Z2435⟩⟩,⟨⟨Z506,Z3763,Z506,Z506⟩,⟨Z1199,(R (R Z4785 u8 8) u72 72),Z1199,Z1199⟩,⟨Z1828,Z6030,Z1828,Z1828⟩,⟨(R u49 Z2589 49),(R (R Z7074 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4012 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1358,(R (R Z4889 u8 8) u72 72),Z1358,Z1358⟩,⟨Z1990,(R (R Z6310 u16 16) u80 80),Z1990,Z1990⟩,⟨(R u120 Z2877 120),(R Z7342 u64 64),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u113 Z2934 113),(R (R Z7420 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z768,Z4054,Z768,Z768⟩,⟨Z1393,Z4960,Z1393,Z1393⟩,⟨(R u45 Z2084 45),Z6394,(R u45 Z2084 45),(R u45 Z2084 45)⟩⟩,⟨⟨Z165,Z3352,Z7503,Z165⟩,⟨Z997,Z4314,Z997,Z997⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5239 u103 103),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2299 45),Z6714,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3579,Z7688,(R (R Z349 u72 72) u103 103)⟩,⟨Z1127,Z4651,Z1127,Z1127⟩,⟨Z1723,(R Z5560 u103 103),Z1723,Z1723⟩,⟨(R u113 Z2507 113),Z6875,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z543,Z3860,Z543,Z543⟩,⟨(R u29 Z1255 29),(R (R Z4813 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1863,Z6114,Z1863,Z1863⟩,⟨(R u120 Z2673 120),(R Z7151 u64 64),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z2998 u124 124) u126 126),(R (R Z7439 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z894,(R Z4092 u103 103),Z894,Z894⟩,⟨Z1416,(R Z5021 u103 103),Z1416,Z1416⟩,⟨Z2170,Z6462,Z2170,Z2170⟩⟩,⟨⟨Z194,Z3412,Z7529,Z194⟩,⟨Z1020,Z4370,Z1020,Z1020⟩,⟨(R u93 Z1532 93),Z5315,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2331 45),Z6774,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z459,Z3635,(R Z7758 u64 64),Z459⟩,⟨Z1149,(R (R Z4745 u8 8) u72 72),Z1149,Z1149⟩,⟨Z1761,(R Z5709 u103 103),Z1761,Z1761⟩,⟨(R u49 Z2524 49),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z564,(R (R Z3974 u8 8) u72 72),Z564,Z564⟩,⟨Z1317,(R (R Z4833 u8 8) u72 72),Z1317,Z1317⟩,⟨Z1925,Z6182,Z1925,Z1925⟩,⟨(R u120 Z2764 120),Z7206,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u60 (R u44 Z3068 44) 60),(R (R Z7459 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z930,Z4152,Z930,Z930⟩,⟨(R u60 Z1433 60),Z5093,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2209,Z6546,Z2209,Z2209⟩⟩,⟨⟨Z267,Z3465,(R Z7577 u64 64),Z267⟩,⟨Z1036,Z4435,Z1036,Z1036⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5376,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u45 Z2383 45),Z6803,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z492,Z3691,Z492,Z492⟩,⟨Z1181,(R (R Z4769 u8 8) u72 72),Z1181,Z1181⟩,⟨Z1815,Z5978,Z1815,Z1815⟩,⟨(R u113 Z2556 113),Z7022,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z3995 u8 8) u72 72),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1345,(R (R Z4861 u8 8) u72 72),Z1345,Z1345⟩,⟨Z1966,Z6262,Z1966,Z1966⟩,⟨(R u127 Z2828 127),(R (R Z7305 u16 16) u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u127 (R u120 Z3299 120) 127),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u65 Z115 65)⟩,⟨Z972,Z4215,Z972,Z972⟩,⟨(R u29 Z1468 29),Z5210,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 (R u44 Z2248 44) 60),Z6618,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩⟩,⟨⟨Z298,Z3536,Z7649,Z298⟩,⟨Z1096,Z4527,Z1096,Z1096⟩,⟨Z1650,Z5464,Z1650,Z1650⟩,⟨Z2475,Z6833,Z2475,Z2475⟩⟩,⟨⟨Z510,Z3773,Z510,Z510⟩,⟨Z1206,(R (R Z4789 u8 8) u72 72),Z1206,Z1206⟩,⟨(R u44 Z1832 44),Z6046,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2603 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4016 u8 8) u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1363,Z4915,Z1363,Z1363⟩,⟨Z1999,(R (R Z6330 u16 16) u80 80),Z1999,Z1999⟩,⟨(R u120 Z2881 120),(R (R Z7400 u16 16) u80 80),(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u62 (R u60 Z2957 60) 62),(R (R Z7424 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R Z774 u80 80),Z4066,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1401,Z4970,Z1401,Z1401⟩,⟨(R u109 Z2116 109),Z6410,(R u109 Z2116 109),(R u109 Z2116 109)⟩⟩,⟨⟨Z176,Z3359,Z7510,Z176⟩,⟨Z1001,Z4322,Z1001,Z1001⟩,⟨(R u29 Z1503 29),Z5253,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2313 109),Z6725,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z406,Z3594,Z7702,Z406⟩,⟨Z1134,(R (R Z4733 u8 8) u72 72),Z1134,Z1134⟩,⟨Z1735,Z5599,Z1735,Z1735⟩,⟨(R u113 Z2511 113),(R Z6900 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z547,Z3873,Z547,Z547⟩,⟨Z1278,(R (R Z4817 u8 8) u72 72),Z1278,Z1278⟩,⟨(R Z1868 u108 108),Z6130,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2713 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3037 127),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u1 Z40 1)⟩,⟨Z905,Z4098,Z905,Z905⟩,⟨(R u60 Z1420 60),Z5036,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2182,Z6486,Z2182,Z2182⟩⟩,⟨⟨Z218,Z3422,Z7537,Z218⟩,⟨Z1024,Z4385,Z1024,Z1024⟩,⟨(R u29 Z1554 29),(R Z5319 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z6782 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z471,Z3644,Z7833,Z471⟩,⟨Z1154,(R (R Z4753 u8 8) u72 72),Z1154,Z1154⟩,⟨Z1770,(R Z5725 u103 103),Z1770,Z1770⟩,⟨(R u49 Z2528 49),Z6956,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z573,(R (R Z3978 u8 8) u72 72),Z573,Z573⟩,⟨Z1323,(R (R (R Z4841 u8 8) u72 72) u103 103),Z1323,Z1323⟩,⟨Z1940,Z6198,Z1940,Z1940⟩,⟨(R u120 Z2776 120),Z7239,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩⟩,⟨⟨⟨Z87,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z7464 u16 16) u80 80),Z87⟩,⟨Z934,Z4170,Z934,Z934⟩,⟨Z1444,Z5138,Z1444,Z1444⟩,⟨Z2235,Z6562,Z2235,Z2235⟩⟩,⟨⟨(R Z273 u8 8),Z3491,(R Z7587 u64 64),(R Z273 u8 8)⟩,⟨Z1040,Z4446,Z1040,Z1040⟩,⟨Z1606,Z5419,Z1606,Z1606⟩,⟨(R u45 Z2395 45),Z6812,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z498,Z3735,Z498,Z498⟩,⟨Z1190,(R (R Z4773 u8 8) u72 72),Z1190,Z1190⟩,⟨(R u44 Z1820 44),Z5994,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2575,Z7039,Z2575,Z2575⟩⟩,⟨⟨Z618,(R (R Z4000 u8 8) u72 72),Z618,Z618⟩,⟨Z1349,(R (R Z4869 u8 8) u72 72),Z1349,Z1349⟩,⟨Z1972,Z6282,Z1972,Z1972⟩,⟨(R u120 Z2869 120),Z7309,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3318,Z7489,(R u65 Z125 65)⟩,⟨Z984,(R Z4223 u103 103),Z984,Z984⟩,⟨(R u29 Z1477 29),(R Z5214 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u60 (R u44 Z2252 44) 60),Z6658,(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩⟩,⟨⟨Z316,Z3546,(R Z7659 u64 64),Z316⟩,⟨Z1106,Z4556,Z1106,Z1106⟩,⟨(R Z1656 u80 80),Z5475,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2485 u80 80),Z6840,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z519,Z3800,Z519,Z519⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z4793 u8 8) u72 72),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u44 Z1836 44),Z6062,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u113 Z2613 113),Z7084,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4022 u8 8) u72 72),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1374,Z4928,Z1374,Z1374⟩,⟨Z2030,(R (R Z6341 u16 16) u80 80),Z2030,Z2030⟩,⟨(R u120 Z2885 120),(R (R Z7405 u16 16) u80 80),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u62 Z2965 62),(R (R Z7429 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4075,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1408,Z4980,Z1408,Z1408⟩,⟨(R u44 Z2140 44),Z6430,(R u44 Z2140 44),(R u44 Z2140 44)⟩⟩,⟨⟨Z183,Z3373,Z7517,Z183⟩,⟨Z1005,(R Z4339 u103 103),Z1005,Z1005⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5270,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2318 109),(R (R Z6733 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u1 Z421 1),Z3614,Z7721,(R u1 Z421 1)⟩,⟨Z1140,(R (R Z4737 u8 8) u72 72),Z1140,Z1140⟩,⟨Z1750,Z5610,Z1750,Z1750⟩,⟨(R u113 Z2515 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z555,Z3877,Z555,Z555⟩,⟨(R u93 Z1292 93),(R (R Z4821 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z1873 45),Z6150,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2731 u125 125),(R (R Z7191 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 Z3044 127),(R (R Z7448 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z920,Z4130,Z920,Z920⟩,⟨Z1425,Z5061,Z1425,Z1425⟩,⟨(R Z2186 u108 108),Z6502,(R Z2186 u108 108),(R Z2186 u108 108)⟩⟩,⟨⟨(R u65 Z233 65),Z3452,Z7555,(R u65 Z233 65)⟩,⟨Z1028,Z4393,Z1028,Z1028⟩,⟨(R u29 Z1565 29),Z5343,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z6787 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z478,Z3651,(R Z7842 u64 64),Z478⟩,⟨Z1166,(R (R Z4757 u8 8) u72 72),Z1166,Z1166⟩,⟨Z1788,(R Z5762 u103 103),Z1788,Z1788⟩,⟨(R u49 Z2532 49),Z6966,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z3983 u8 8) u72 72),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1333,(R (R Z4849 u8 8) u72 72),Z1333,Z1333⟩,⟨Z1948,(R Z6230 u64 64),Z1948,Z1948⟩,⟨(R (R Z2809 u56 56) u63 63),Z7259,(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u127 Z3244 127),(R (R Z7475 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z954,Z4198,Z954,Z954⟩,⟨Z1451,(R Z5157 u103 103),Z1451,Z1451⟩,⟨(R Z2239 u108 108),Z6582,(R Z2239 u108 108),(R Z2239 u108 108)⟩⟩,⟨⟨Z290,Z3500,(R Z7629 u64 64),Z290⟩,⟨Z1065,Z4479,Z1065,Z1065⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5423 u103 103),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u109 Z2412 109),Z6819,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z502,Z3756,Z502,Z502⟩,⟨Z1195,(R (R Z4777 u8 8) u72 72),Z1195,Z1195⟩,⟨Z1824,Z6014,Z1824,Z1824⟩,⟨(R u49 Z2579 49),(R (R Z7070 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4008 u8 8) u72 72),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1354,(R (R (R Z4877 u8 8) u72 72) u103 103),Z1354,Z1354⟩,⟨Z1976,(R (R Z6302 u16 16) u80 80),Z1976,Z1976⟩,⟨(R u120 Z2873 120),Z7316,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3325,Z7495,(R u65 Z129 65)⟩,⟨Z989,Z4228,Z989,Z989⟩,⟨(R u93 Z1486 93),Z5224,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u60 (R u44 Z2256 44) 60),Z6674,(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩⟩,⟨⟨(R Z321 u8 8),Z3555,(R Z7666 u64 64),(R Z321 u8 8)⟩,⟨Z1113,Z4596,Z1113,Z1113⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5522,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2491 49),Z6848,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z528,Z3818,Z528,Z528⟩,⟨(R u120 Z1234 120),(R (R Z4801 u8 8) u72 72),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z1847,Z6082,Z1847,Z1847⟩,⟨(R u113 Z2617 113),Z7091,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z724,(R (R Z4027 u8 8) u72 72),Z724,Z724⟩,⟨Z1382,Z4946,Z1382,Z1382⟩,⟨Z2041,Z6354,Z2041,Z2041⟩,⟨(R u120 Z2889 120),(R (R Z7409 u16 16) u80 80),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z2916 u61 61),(R (R Z7415 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R Z748 u16 16),(R (R Z4032 u8 8) u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1390,Z4957,Z1390,Z1390⟩,⟨(R u120 Z2073 120),Z6382,(R u120 Z2073 120),(R u120 Z2073 120)⟩⟩,⟨⟨(R Z162 u8 8),Z3337,(R Z7500 u64 64),(R Z162 u8 8)⟩,⟨Z994,Z4262,Z994,Z994⟩,⟨(R u93 Z1493 93),Z5229,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u60 (R u44 Z2262 44) 60),(R Z6698 u64 64),(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩⟩,⟨⟨Z343,Z3572,(R Z7684 u64 64),Z343⟩,⟨Z1120,(R Z4626 u103 103),Z1120,Z1120⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5551 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2498 49),Z6869,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z539,Z3830,Z539,Z539⟩,⟨(R u120 Z1245 120),(R (R Z4806 u8 8) u72 72),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z1856,Z6102,Z1856,Z1856⟩,⟨(R u120 Z2666 120),Z7110,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z2995 u124 124) u126 126),(R (R Z7435 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4087,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1413,(R Z5013 u103 103),Z1413,Z1413⟩,⟨(R u44 Z2152 44),Z6450,(R u44 Z2152 44),(R u44 Z2152 44)⟩⟩,⟨⟨Z191,Z3385,Z7522,Z191⟩,⟨Z1017,Z4347,Z1017,Z1017⟩,⟨(R u93 Z1528 93),Z5292,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2326 109),(R (R Z6749 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z446 65),Z3620,(R Z7740 u64 64),(R u65 Z446 65)⟩,⟨Z1146,(R (R Z4742 u8 8) u72 72),Z1146,Z1146⟩,⟨Z1756,Z5654,Z1756,Z1756⟩,⟨(R u113 Z2521 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z561,Z3907,Z561,Z561⟩,⟨Z1310,(R (R (R Z4830 u8 8) u72 72) u103 103),Z1310,Z1310⟩,⟨(R u109 Z1917 109),(R Z6166 u64 64),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u62 Z2754 62),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u60 (R u44 Z3062 44) 60),(R (R Z7455 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z926,Z4144,Z926,Z926⟩,⟨Z1430,Z5067,Z1430,Z1430⟩,⟨(R u44 Z2197 44),(R Z6530 u64 64),(R u44 Z2197 44),(R u44 Z2197 44)⟩⟩,⟨⟨Z256,Z3462,Z7570,Z256⟩,⟨Z1033,Z4422,Z1033,Z1033⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5368,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u109 Z2362 109),Z6795,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z488,Z3684,Z488,Z488⟩,⟨Z1175,(R (R Z4762 u8 8) u72 72),Z1175,Z1175⟩,⟨(R Z1812 u103 103),Z5962,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2553 113),Z6996,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z605,(R (R Z3991 u8 8) u72 72),Z605,Z605⟩,⟨Z1342,(R (R Z4854 u8 8) u72 72),Z1342,Z1342⟩,⟨Z1960,Z6250,Z1960,Z1960⟩,⟨(R u127 (R u120 Z2818 120) 127),(R (R Z7298 u16 16) u80 80),(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u127 (R Z3261 u125 125) 127),(R (R Z7481 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z967,Z4207,Z967,Z967⟩,⟨(R Z1463 u124 124),Z5198,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u60 (R u44 Z2245 44) 60),Z6606,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩⟩,⟨⟨(R Z295 u72 72),Z3519,Z7643,(R Z295 u72 72)⟩,⟨(R u93 Z1083 93),Z4515,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1641,Z5455,Z1641,Z1641⟩,⟨(R u44 Z2440 44),Z6825,(R u44 Z2440 44),(R u44 Z2440 44)⟩⟩,⟨⟨Z507,Z3764,Z507,Z507⟩,⟨Z1201,(R (R Z4786 u8 8) u72 72),Z1201,Z1201⟩,⟨(R u44 Z1829 44),Z6034,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u49 Z2590 49),(R (R Z7076 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z671,(R (R Z4013 u8 8) u72 72),Z671,Z671⟩,⟨Z1359,Z4906,Z1359,Z1359⟩,⟨Z1995,(R (R Z6314 u16 16) u80 80),Z1995,Z1995⟩,⟨(R u120 Z2878 120),Z7383,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z2942 u125 125),(R (R Z7421 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z771 u80 80),Z4055,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1394,Z4966,Z1394,Z1394⟩,⟨(R u45 Z2090 45),(R Z6398 u64 64),(R u45 Z2090 45),(R u45 Z2090 45)⟩⟩,⟨⟨(R Z166 u8 8),Z3353,Z7506,(R Z166 u8 8)⟩,⟨Z998,Z4316,Z998,Z998⟩,⟨Z1500,Z5247,Z1500,Z1500⟩,⟨(R u45 Z2301 45),Z6719,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3589,Z7694,(R (R Z350 u72 72) u103 103)⟩,⟨Z1128,Z4652,Z1128,Z1128⟩,⟨Z1729,Z5566,Z1729,Z1729⟩,⟨(R u113 Z2508 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z544,Z3861,Z544,Z544⟩,⟨(R u29 Z1260 29),(R (R Z4814 u8 8) u72 72),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z1865 u108 108),Z6118,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2678 u124 124),Z7158,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2999,(R (R Z7440 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z900,Z4094,Z900,Z900⟩,⟨(R u60 Z1417 60),Z5023,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2171,Z6470,Z2171,Z2171⟩⟩,⟨⟨(R u1 Z195 1),Z3413,Z7533,(R u1 Z195 1)⟩,⟨Z1021,Z4374,Z1021,Z1021⟩,⟨(R u93 Z1534 93),Z5316,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z6779 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z460,Z3639,(R Z7767 u64 64),Z460⟩,⟨Z1151,(R (R Z4746 u8 8) u72 72),Z1151,Z1151⟩,⟨Z1762,Z5712,Z1762,Z1762⟩,⟨(R u49 Z2525 49),Z6948,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z565,(R (R Z3975 u8 8) u72 72),Z565,Z565⟩,⟨Z1318,(R (R Z4838 u8 8) u72 72),Z1318,Z1318⟩,⟨Z1931,Z6186,Z1931,Z1931⟩,⟨Z2770,Z7209,Z2770,Z2770⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u60 (R u44 Z3072 44) 60),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z69 65)⟩,⟨Z931,Z4162,Z931,Z931⟩,⟨Z1440,(R Z5094 u103 103),Z1440,Z1440⟩,⟨Z2229,Z6550,Z2229,Z2229⟩⟩,⟨⟨(R Z268 u8 8),Z3467,Z7580,(R Z268 u8 8)⟩,⟨Z1037,Z4442,Z1037,Z1037⟩,⟨(R u93 Z1593 93),Z5377,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2384 45),(R Z6805 u64 64),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z495,Z3726,Z495,Z495⟩,⟨Z1184,(R (R Z4770 u8 8) u72 72),Z1184,Z1184⟩,⟨(R Z1817 u103 103),Z5982,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2557 113),Z7024,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z3996 u8 8) u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1346,(R (R Z4862 u8 8) u72 72),Z1346,Z1346⟩,⟨Z1968,Z6270,Z1968,Z1968⟩,⟨(R u127 Z2831 127),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u127 Z3300 127),(R (R Z7486 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z979,Z4217,Z979,Z979⟩,⟨(R u29 Z1469 29),Z5211,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u44 Z2249 44),Z6622,(R u44 Z2249 44),(R u44 Z2249 44)⟩⟩,⟨⟨(R Z299 u72 72),Z3540,(R Z7651 u64 64),(R Z299 u72 72)⟩,⟨Z1099,Z4530,Z1099,Z1099⟩,⟨(R Z1653 u80 80),(R Z5465 u103 103),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2482 u108 108),Z6834,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z511,Z3793,Z511,Z511⟩,⟨Z1212,(R (R Z4790 u8 8) u72 72),Z1212,Z1212⟩,⟨(R u44 Z1833 44),Z6050,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2604 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z696,(R (R (R Z4018 u8 8) u72 72) u103 103),Z696,Z696⟩,⟨Z1365,Z4922,Z1365,Z1365⟩,⟨Z2000,(R (R Z6334 u16 16) u80 80),Z2000,Z2000⟩,⟨(R u120 Z2882 120),(R (R Z7401 u16 16) u80 80),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u62 (R u60 Z2958 60) 62),(R (R Z7425 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z776,Z4070,Z776,Z776⟩,⟨Z1404,(R Z4971 u103 103),Z1404,Z1404⟩,⟨(R u109 Z2122 109),Z6414,(R u109 Z2122 109),(R u109 Z2122 109)⟩⟩,⟨⟨Z177,Z3363,(R Z7511 u64 64),Z177⟩,⟨Z1002,Z4334,Z1002,Z1002⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5258,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2314 109),Z6726,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u1 Z408 1),Z3595,Z7706,(R u1 Z408 1)⟩,⟨Z1135,(R (R Z4734 u8 8) u72 72),Z1135,Z1135⟩,⟨Z1736,Z5603,Z1736,Z1736⟩,⟨(R u113 Z2512 113),Z6903,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z548,Z3874,Z548,Z548⟩,⟨(R u93 Z1281 93),(R (R (R Z4818 u8 8) u72 72) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z1869 u108 108),Z6134,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2719 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 Z3038 127),(R (R Z7444 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z906,Z4099,Z906,Z906⟩,⟨(R u60 Z1422 60),Z5042,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R Z2183 u108 108),(R Z6490 u64 64),(R Z2183 u108 108),(R Z2183 u108 108)⟩⟩,⟨⟨(R u65 Z221 65),Z3424,(R Z7538 u64 64),(R u65 Z221 65)⟩,⟨Z1025,Z4386,Z1025,Z1025⟩,⟨(R u29 Z1555 29),Z5321,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2336 45),(R (R Z6783 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z472,Z3645,Z7834,Z472⟩,⟨Z1155,(R (R Z4754 u8 8) u72 72),Z1155,Z1155⟩,⟨Z1782,Z5733,Z1782,Z1782⟩,⟨(R u49 Z2529 49),Z6957,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z3979 u8 8) u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1327,(R (R Z4842 u8 8) u72 72),Z1327,Z1327⟩,⟨Z1943,Z6202,Z1943,Z1943⟩,⟨(R Z2785 u126 126),Z7242,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩⟩,⟨⟨⟨Z88,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z7466 u16 16) u80 80),Z88⟩,⟨Z936,Z4194,Z936,Z936⟩,⟨Z1445,(R Z5140 u103 103),Z1445,Z1445⟩,⟨(R Z2236 u108 108),(R Z6566 u64 64),(R Z2236 u108 108),(R Z2236 u108 108)⟩⟩,⟨⟨Z281,Z3495,Z7606,Z281⟩,⟨Z1041,Z4450,Z1041,Z1041⟩,⟨(R Z1627 u16 16),Z5420,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u45 Z2397 45),Z6813,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z499,Z3738,Z499,Z499⟩,⟨Z1191,(R (R Z4774 u8 8) u72 72),Z1191,Z1191⟩,⟨Z1821,Z5998,Z1821,Z1821⟩,⟨(R u49 Z2576 49),Z7054,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4002 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1351,(R (R Z4870 u8 8) u72 72),Z1351,Z1351⟩,⟨Z1973,(R Z6290 u64 64),Z1973,Z1973⟩,⟨(R u120 Z2870 120),Z7310,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3319,Z7490,(R u65 Z126 65)⟩,⟨Z985,(R Z4224 u103 103),Z985,Z985⟩,⟨(R (R u29 Z1483 29) u61 61),Z5215,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u44 Z2253 44),Z6662,(R u44 Z2253 44),(R u44 Z2253 44)⟩⟩,⟨⟨Z317,Z3547,Z7662,Z317⟩,⟨Z1107,(R Z4589 u103 103),Z1107,Z1107⟩,⟨(R Z1657 u80 80),(R Z5481 u103 103),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6842,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z522,Z3811,Z522,Z522⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z4794 u8 8) u72 72),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z1837,Z6066,Z1837,Z1837⟩,⟨(R u113 Z2614 113),Z7085,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4023 u8 8) u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1377,Z4931,Z1377,Z1377⟩,⟨Z2031,(R (R Z6342 u16 16) u80 80),Z2031,Z2031⟩,⟨(R u120 Z2886 120),(R (R Z7406 u16 16) u80 80),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z2982,(R (R Z7431 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4078,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1409,Z4991,Z1409,Z1409⟩,⟨Z2145,Z6434,Z2145,Z2145⟩⟩,⟨⟨Z187,Z3375,Z7518,Z187⟩,⟨Z1006,(R Z4340 u103 103),Z1006,Z1006⟩,⟨(R u29 Z1508 29),Z5278,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2319 109),Z6736,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z429,Z3615,Z7727,Z429⟩,⟨Z1142,(R (R Z4738 u8 8) u72 72),Z1142,Z1142⟩,⟨Z1751,Z5612,Z1751,Z1751⟩,⟨(R u113 Z2516 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z556,Z3878,Z556,Z556⟩,⟨(R u93 Z1293 93),(R (R Z4826 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z1885 45),Z6154,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2734,(R (R Z7192 u16 16) u80 80),Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3049 u124 124),(R (R Z7450 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z921,Z4134,Z921,Z921⟩,⟨(R u60 Z1426 60),Z5062,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2187,Z6510,Z2187,Z2187⟩⟩,⟨⟨(R u65 Z239 65),Z3455,(R Z7556 u64 64),(R u65 Z239 65)⟩,⟨Z1029,Z4395,Z1029,Z1029⟩,⟨(R u29 Z1567 29),Z5347,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2356 109),(R (R Z6788 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z480,Z3675,(R Z7852 u64 64),Z480⟩,⟨Z1167,(R (R Z4758 u8 8) u72 72),Z1167,Z1167⟩,⟨Z1789,Z5797,Z1789,Z1789⟩,⟨(R u113 Z2549 113),(R Z6970 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z3984 u8 8) u72 72),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1335,(R (R Z4850 u8 8) u72 72),Z1335,Z1335⟩,⟨Z1949,(R (R Z6234 u16 16) u80 80),Z1949,Z1949⟩,⟨(R Z2810 u56 56),Z7278,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u127 Z3255 127),(R (R Z7476 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z957,Z4199,Z957,Z957⟩,⟨Z1453,(R Z5165 u103 103),Z1453,Z1453⟩,⟨(R Z2240 u108 108),Z6586,(R Z2240 u108 108),(R Z2240 u108 108)⟩⟩,⟨⟨Z291,Z3501,(R Z7631 u64 64),Z291⟩,⟨(R u93 Z1070 93),Z4486,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5432,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6820,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z503,Z3758,Z503,Z503⟩,⟨Z1196,(R (R Z4778 u8 8) u72 72),Z1196,Z1196⟩,⟨Z1825,Z6018,Z1825,Z1825⟩,⟨(R u49 Z2586 49),(R (R Z7071 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4009 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1355,(R (R (R Z4878 u8 8) u72 72) u103 103),Z1355,Z1355⟩,⟨Z1983,(R (R Z6305 u16 16) u80 80),Z1983,Z1983⟩,⟨(R u120 Z2874 120),Z7317,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3326,Z7496,(R u65 Z130 65)⟩,⟨Z990,Z4231,Z990,Z990⟩,⟨(R u93 Z1487 93),Z5225,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u44 Z2257 44),Z6682,(R u44 Z2257 44),(R u44 Z2257 44)⟩⟩,⟨⟨(R Z322 u8 8),Z3560,Z7673,(R Z322 u8 8)⟩,⟨Z1114,Z4599,Z1114,Z1114⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5523,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2492 49),Z6850,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z530,Z3821,Z530,Z530⟩,⟨(R u120 Z1236 120),(R (R Z4802 u8 8) u72 72),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z1848,Z6086,Z1848,Z1848⟩,⟨Z2628,Z7092,Z2628,Z2628⟩⟩,⟨⟨Z741,(R (R Z4028 u8 8) u72 72),Z741,Z741⟩,⟨Z1383,Z4947,Z1383,Z1383⟩,⟨(R (R Z2053 u8 8) u56 56),Z6358,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u120 Z2890 120),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35295 ok35295)
