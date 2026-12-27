import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def s33870 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70927023611969) (lf 8707908139066776682552) (lf 57349)) (node (lf 30239724199943) (lf 1134992876326379548) (lf 30239724199943) (lf 30239724199943)) (node (lf 4362592311) (lf 7084324430306089467934) (lf 4362592311) (lf 4362592311)) (node (lf 8523603999) (lf 16845946950) (lf 8523603999) (lf 8523603999))) (node (node (lf 9740061028098481635332) (lf 3440941) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11068532865973856010252) (lf 1135023665269669972) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 8486466154191170060422) (lf 9371864822732938641460) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449944167) (lf 9002749773083725561864) (lf 7449944167) (lf 7449944167))) (node (node (lf 46732801187861) (lf 3359063) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973740197) (lf 98967589650476) (lf 101716973740197) (lf 101716973740197)) (node (lf 7449747471) (lf 1130512367516958732) (lf 7449747471) (lf 7449747471)) (node (lf 9298226494919463764140) (lf 8781388847497343172622) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 101715094462613) (lf 10603749406) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416639157) (lf 139654889193596) (lf 12416639157) (lf 12416639157)) (node (lf 135804116164759) (lf 891802896575283236) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577880247) (lf 129752439291926) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1597579) (lf 17249050849) (lf 9076843027138708570180) (lf 1597579)) (node (lf 1384489) (lf 954855490918711336) (lf 1384489) (lf 1384489)) (node (lf 17114325175) (lf 9371864810638310735902) (lf 17114325175) (lf 17114325175)) (node (lf 123709958095056) (lf 16846225512) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 900812294652502150) (lf 3408183) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 61026049777679) (lf 105563317338136) (lf 61026049777679) (lf 61026049777679)) (node (lf 110514274869385) (lf 9298167925027583557696) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781927) (lf 9002893888271801679880) (lf 16577781927) (lf 16577781927))) (node (node (lf 6641530511650192507012) (lf 3490145) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1499191) (lf 117659421818926) (lf 1499191) (lf 1499191)) (node (lf 14027432137) (lf 1130512367651176462) (lf 14027432137) (lf 14027432137)) (node (lf 16040960209) (lf 140747018862606) (lf 16040960209) (lf 16040960209))) (node (node (lf 1946329101) (lf 12886237248) (lf 1946329101) (lf 1946329101)) (node (lf 499755) (lf 7527082313574408159256) (lf 499755) (lf 499755)) (node (lf 104576584825608356753915930) (lf 828753599156125734) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16577798329) (lf 9002893903664964468772) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 10000343173) (lf 3547567) (lf 130855843250256) (lf 10000343173)) (node (lf 101716168335497) (lf 954862082686738484) (lf 101716168335497) (lf 101716168335497)) (node (lf 680003) (lf 7379562412976084877352) (lf 680003) (lf 680003)) (node (lf 1925351) (lf 1130534364192292972) (lf 1925351) (lf 1925351))) (node (node (lf 112710479093893) (lf 3408193) (lf 112710479093893) (lf 112710479093893)) (node (lf 12953444521) (lf 112160655638556) (lf 12953444521) (lf 12953444521)) (node (lf 13758980235) (lf 138004682096667) (lf 13758980235) (lf 13758980235)) (node (lf 1908937) (lf 9003056017858387312648) (lf 1908937) (lf 1908937))) (node (node (lf 118207768879251) (lf 3482023) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717107957927) (lf 116560447045686) (lf 101717107957927) (lf 101717107957927)) (node (lf 8929188018558074372242) (lf 1130494775867523092) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1153052362330144976) (lf 9445480644649884631060) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 8191210140077751713934) (lf 15033172035) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564827) (lf 7084261378811794538524) (lf 1564827) (lf 1564827)) (node (lf 1810525) (lf 1130538757541249062) (lf 1810525) (lf 1810525)) (node (lf 2056435) (lf 101166210285606) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4764917767) (lf 3522845) (lf 9445795942803289505896) (lf 4764917767)) (node (lf 11745468587) (lf 1144021520621748288) (lf 11745468587) (lf 11745468587)) (node (lf 117111478853765) (lf 7084369473998944649260) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693605) (lf 7305577260705321746440) (lf 7315693605) (lf 7315693605))) (node (node (lf 86871016292486) (lf 3457357) (lf 86871016292486) (lf 86871016292486)) (node (lf 1482805) (lf 123155906297886) (lf 1482805) (lf 1482805)) (node (lf 100344827939109294114897932) (lf 9127026696) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13429720636300764741676) (lf 9445615748240659480588) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7896026202252887867526) (lf 3359103) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653868811560468630) (lf 138551887888456) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 990909030104334484) (lf 1130512368188047382) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16443662517) (lf 140747421515796) (lf 16443662517) (lf 16443662517))) (node (node (lf 1466531) (lf 900809545872900120) (lf 1466531) (lf 1466531)) (node (lf 8389107765) (lf 7379508363183486566428) (lf 8389107765) (lf 8389107765)) (node (lf 16980353237) (lf 1130512371275055172) (lf 16980353237) (lf 16980353237)) (node (lf 2089087) (lf 130853024677926) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17249067261) (lf 108864805060676) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 819741998096760862) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4228309039) (lf 8264925058224903012382) (lf 4228309039) (lf 4228309039)) (node (lf 17114587351) (lf 1130533262130511942) (lf 17114587351) (lf 17114587351))) (node (node (lf 9740205152083657170950) (lf 3359023) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 95119232770189) (lf 1135024762163740739) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729259987013) (lf 8265042165009354391606) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927719) (lf 91268592222216) (lf 7449927719) (lf 7449927719))) (node (node (lf 117108257235091) (lf 3490135) (lf 117108257235091) (lf 117108257235091)) (node (lf 103916265447589) (lf 112161729380396) (lf 103916265447589) (lf 103916265447589)) (node (lf 12322848423588385046542) (lf 1130531059214909452) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 8523735143) (lf 9445480641351349747726) (lf 8523735143) (lf 8523735143))) (node (node (lf 84122707067016) (lf 11544059948) (lf 84122707067016) (lf 84122707067016)) (node (lf 101717107875993) (lf 7379400274593406222360) (lf 101717107875993) (lf 101717107875993)) (node (lf 999917328870719638) (lf 16845668388) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577781975) (lf 91270471270436) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1089541) (lf 2105537) (lf 8707800060372300988486) (lf 1089541)) (node (lf 31338833174537) (lf 900814488306475052) (lf 31338833174537) (lf 31338833174537)) (node (lf 9371810785588483047582) (lf 9371954882630858309662) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 140752589652176) (lf 16375832692) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 11476770955) (lf 3522871) (lf 11476770955) (lf 11476770955)) (node (lf 11142328850567594852366) (lf 117657945423896) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 114912455598217) (lf 9371864833728054919240) (lf 114912455598217) (lf 114912455598217)) (node (lf 1621353597059760200) (lf 8560181037701221892104) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7822230220957683957892) (lf 3309923) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 65424767508519) (lf 100067638165556) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728595) (lf 16845488142) (lf 1728595) (lf 1728595)) (node (lf 2105583) (lf 7305586274501646270484) (lf 2105583) (lf 2105583))) (node (node (lf 990878240020267148) (lf 13422362691) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 516123) (lf 7379562404179991855128) (lf 516123) (lf 516123)) (node (lf 2056413) (lf 891803993939427366) (lf 2056413) (lf 2056413)) (node (lf 17248886969) (lf 114360215797796) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 11074117765) (lf 3326217) (lf 9445795929609149972560) (lf 11074117765)) (node (lf 11342749833) (lf 1144013269854871604) (lf 11342749833) (lf 11342749833)) (node (lf 1728707) (lf 8265042157312772997160) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 1153052356893474926) (lf 1925315) (lf 1925315))) (node (node (lf 918828891447050372) (lf 3178821) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1417385) (lf 138548935098396) (lf 1417385) (lf 1417385)) (node (lf 44535388921925) (lf 1130481580922486792) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449960491) (lf 7231790286609372577804) (lf 7449960491) (lf 7449960491))) (node (node (lf 100615582834823) (lf 3277175) (lf 100615582834823) (lf 100615582834823)) (node (lf 101717107859607) (lf 139650191573046) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327135043605) (lf 16845537300) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896691) (lf 7674728321559367811092) (lf 16577896691) (lf 16577896691))) (node (node (lf 4362330137) (lf 16913031292) (lf 4362330137) (lf 4362330137)) (node (lf 2056371) (lf 7527028272577902870556) (lf 2056371) (lf 2056371)) (node (lf 6510321693) (lf 12348489755) (lf 6510321693) (lf 6510321693)) (node (lf 114852675792889672658419804) (lf 107763280150566) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 11208302727) (lf 3473695) (lf 11208302727) (lf 11208302727)) (node (lf 15772016811) (lf 1135017068199903304) (lf 15772016811) (lf 15772016811)) (node (lf 7822338331541218279556) (lf 9371846803936382615596) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906709733) (lf 9002677715489687502856) (lf 15906709733) (lf 15906709733))) (node (node (lf 783713206178758790) (lf 3408207) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 29140480991253) (lf 95668786282536) (lf 29140480991253) (lf 29140480991253)) (node (lf 130306155323533) (lf 1130531058946473992) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127639757) (lf 114358605185036) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1677910037) (lf 3473791) (lf 1677910037) (lf 1677910037)) (node (lf 31339772813337) (lf 123158993305676) (lf 31339772813337) (lf 31339772813337)) (node (lf 1098999269653250196) (lf 1130531059885998102) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16443547861) (lf 7305658333195195957270) (lf 16443547861) (lf 16443547861))) (node (node (lf 88255274414894044227608610) (lf 954846689523949592) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12953559221) (lf 7527091322972686172188) (lf 12953559221) (lf 12953559221)) (node (lf 16980353181) (lf 13154345028) (lf 16980353181) (lf 16980353181)) (node (lf 115457138711704186634747966) (lf 9003056034351061729318) (lf 115457138711704186634747966) (lf 115457138711704186634747966))))) (node (node (node (node (lf 1335429) (lf 17249067233) (lf 8560226106682844512324) (lf 1335429)) (node (lf 127005875314855) (lf 954849988058832926) (lf 127005875314855) (lf 127005875314855)) (node (lf 8523341871) (lf 8264961087021922041886) (lf 8523341871) (lf 8523341871)) (node (lf 1843297) (lf 1153059506604736582) (lf 1843297) (lf 1843297))) (node (node (lf 92919001325701) (lf 3522863) (lf 92919001325701) (lf 92919001325701)) (node (lf 15906218149) (lf 1144052856904466556) (lf 15906218149) (lf 15906218149)) (node (lf 57729259986953) (lf 7527172407557188288576) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927463) (lf 9445480638052814864392) (lf 16040927463) (lf 16040927463))) (node (node (lf 99516339658901) (lf 3440987) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702591025301) (lf 138550008840236) (lf 134702591025301) (lf 134702591025301)) (node (lf 12322920488879004368910) (lf 1130537656284774412) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 16040943791) (lf 107761669537806) (lf 16040943791) (lf 16040943791))) (node (node (lf 101165338624136) (lf 11678277678) (lf 101165338624136) (lf 101165338624136)) (node (lf 12953526453) (lf 7379409281792660979736) (lf 12953526453) (lf 12953526453)) (node (lf 761939) (lf 1130534359360454692) (lf 761939) (lf 761939)) (node (lf 140204310192311) (lf 9445480653445977653284) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 4630585349) (lf 3195139) (lf 129755660517446) (lf 4630585349)) (node (lf 57728185999397) (lf 1144008871808360492) (lf 57728185999397) (lf 57728185999397)) (node (lf 11806492703664705601592) (lf 7379481348182792060968) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 942183) (lf 17180917883) (lf 942183) (lf 942183))) (node (node (lf 7453250302387237781643) (lf 3359035) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11745419407) (lf 86871887822876) (lf 11745419407) (lf 11745419407)) (node (lf 936859236700815496) (lf 9298113888429124780108) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1621353597059530792) (lf 9002947931467330224136) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 30238247673875) (lf 3260777) (lf 30238247673875) (lf 30238247673875)) (node (lf 65425170161703) (lf 116560312827956) (lf 65425170161703) (lf 65425170161703)) (node (lf 7718232147) (lf 1071941932995690510) (lf 7718232147) (lf 7718232147)) (node (lf 1941737) (lf 6789140490831622602772) (lf 1941737) (lf 1941737))) (node (node (lf 1302559) (lf 13691805772) (lf 1302559) (lf 1302559)) (node (lf 94905178124558540946620442) (lf 9298023787849274884120) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056415) (lf 11141341222) (lf 2056415) (lf 2056415)) (node (lf 135256306679992) (lf 135250937036836) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 13221798021) (lf 3277079) (lf 135255500439656) (lf 13221798021)) (node (lf 128104447385737) (lf 900825483422752832) (lf 128104447385737) (lf 128104447385737)) (node (lf 42336097181701) (lf 9298167911833444024360) (lf 42336097181701) (lf 42336097181701)) (node (lf 8929278100447367282850) (lf 5534662808028219293704) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 2080497675) (lf 3342661) (lf 2080497675) (lf 2080497675)) (node (lf 1466419) (lf 95668115193886) (lf 1466419) (lf 1466419)) (node (lf 44535388872717) (lf 1130493675550572552) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943787) (lf 90169349013516) (lf 16040943787) (lf 16040943787))) (node (node (lf 118208171532435) (lf 3219847) (lf 118208171532435) (lf 118208171532435)) (node (lf 135801968418967) (lf 117660629778496) (lf 135801968418967) (lf 135801968418967)) (node (lf 12544308434414017740820) (lf 1130537656821645332) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16577880243) (lf 108861583835156) (lf 16577880243) (lf 16577880243))) (node (node (lf 6509797401) (lf 734172511369134104) (lf 6509797401) (lf 6509797401)) (node (lf 9224227824150015983770) (lf 6715389547731715719196) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369933) (lf 1130531062167699512) (lf 8389369933) (lf 8389369933)) (node (lf 114852565098911132447113276) (lf 108862791794726) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13355835527) (lf 3195173) (lf 13355835527) (lf 13355835527)) (node (lf 24741897609229) (lf 1144024269602144328) (lf 24741897609229) (lf 24741897609229)) (node (lf 1630279) (lf 8265042160611307880494) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 7305586267904576503816) (lf 16443613413) (lf 16443613413))) (node (node (lf 12013707411) (lf 3244369) (lf 12013707411) (lf 12013707411)) (node (lf 64325255864357) (lf 109962437656616) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707800064226900869260) (lf 1130537656016338952) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906676941) (lf 140746884644876) (lf 15906676941) (lf 15906676941))) (node (node (lf 3825410071) (lf 10200834072) (lf 3825410071) (lf 3825410071)) (node (lf 35737953542185) (lf 123159530176596) (lf 35737953542185) (lf 35737953542185)) (node (lf 12618104422856248672326) (lf 1153003976569085974) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9298262528114529304756) (lf 9445561710542689075222) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 125906229502117) (lf 711654507528044572) (lf 125906229502117) (lf 125906229502117)) (node (lf 12685058221) (lf 9298023790048298139676) (lf 12685058221) (lf 12685058221)) (node (lf 794719) (lf 1130534361507938372) (lf 794719) (lf 794719)) (node (lf 9445881521099734106334) (lf 9445615772429915291704) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1335431) (lf 141304358772929) (lf 129755526299716) (lf 1335431)) (node (lf 8486322024707362447522) (lf 819747495654899752) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12953575583) (lf 7822284265248361283614) (lf 12953575583) (lf 12953575583)) (node (lf 12987084341976450695248) (lf 1130533262801600592) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 756688309476966532) (lf 3473717) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 8707709974640019669132) (lf 94568200896536) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729796874249) (lf 7822338327135587500096) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577847527) (lf 9445561702846107680776) (lf 16577847527) (lf 16577847527))) (node (node (lf 117110136316053) (lf 3318163) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857885867424759972) (lf 105564793733166) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510223433) (lf 1130494775464869902) (lf 6510223433) (lf 6510223433)) (node (lf 140203773485231) (lf 8707800029585975410702) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1302683) (lf 13087703092) (lf 1302683) (lf 1302683)) (node (lf 12953526441) (lf 9371702677753190219800) (lf 12953526441) (lf 12953526441)) (node (lf 778315) (lf 1153011673150554139) (lf 778315) (lf 778315)) (node (lf 16577896681) (lf 9076626836764408348708) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 9445795924111591833670) (lf 2483200005)) (node (lf 101716168335525) (lf 954858784151855150) (lf 101716168335525) (lf 101716168335525)) (node (lf 1153027620231151800) (lf 7527082322370501181480) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925349) (lf 1130534363923857512) (lf 1925349) (lf 1925349))) (node (node (lf 42334217805837) (lf 3506491) (lf 42334217805837) (lf 42334217805837)) (node (lf 131403384938639) (lf 98966515908636) (lf 131403384938639) (lf 131403384938639)) (node (lf 1044949476249731208) (lf 9372081013107238862932) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15638257865) (lf 130851011411976) (lf 15638257865) (lf 15638257865))) (node (node (lf 47832447049751) (lf 3244397) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730989123407855638) (lf 139650057355316) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16309199059) (lf 1153059502846640142) (lf 16309199059) (lf 16309199059)) (node (lf 17248886993) (lf 9445471637450629873684) (lf 17248886993) (lf 17248886993))) (node (node (lf 855771350710796430) (lf 14362632278) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1548443) (lf 7822338305145354944536) (lf 1548443) (lf 1548443)) (node (lf 1728667) (lf 1130533259983028262) (lf 1728667) (lf 1728667)) (node (lf 1024123) (lf 9445777891021384646692) (lf 1024123) (lf 1024123)))) (node (node (node (lf 2617319431) (lf 3391773) (lf 135255768875116) (lf 2617319431)) (node (lf 8560118005452542083208) (lf 1008911876090257472) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 97926681079912863791333380) (lf 7084360466799689891884) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 78074452492296) (lf 7047258181) (lf 7047258181))) (node (node (lf 9961448981879698046982) (lf 3408201) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 16308936883) (lf 109961766567966) (lf 16308936883) (lf 16308936883)) (node (lf 100344237589254090412032012) (lf 1130511267736879112) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68726792478765) (lf 7231952416195958210572) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 118209782145159) (lf 3441021) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076653869361651925158) (lf 112163608428616) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134705007206597) (lf 747682760361295894) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727329169461) (lf 127553281785876) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 319523) (lf 810737553325326360) (lf 319523) (lf 319523)) (node (lf 4362575901) (lf 7084333436405832597532) (lf 4362575901) (lf 4362575901)) (node (lf 15101305037) (lf 1153022668266995739) (lf 15101305037) (lf 15101305037)) (node (lf 9445872513900345131196) (lf 8560226090190170095654) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1122313) (lf 3309863) (lf 1122313) (lf 1122313)) (node (lf 11068532865973856059428) (lf 1135019264605519939) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 118210990497927) (lf 9298113871936450363438) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443547813) (lf 7305649318299359805448) (lf 16443547813) (lf 16443547813))) (node (node (lf 1220629) (lf 3424597) (lf 1220629) (lf 1220629)) (node (lf 93091568025198314593337380) (lf 123156577386536) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5436432455) (lf 738675560435449868) (lf 5436432455) (lf 5436432455)) (node (lf 15906480301) (lf 82472901722126) (lf 15906480301) (lf 15906480301))) (node (node (lf 31337759285257) (lf 10940022812) (lf 31337759285257) (lf 31337759285257)) (node (lf 11511025036863824265240) (lf 138552827412566) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12618104422856248573974) (lf 828752495148040219) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13798732086116386390070) (lf 9445624760937472376854) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 8412526037914533249156) (lf 918820090991370268) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 16980091053) (lf 6715371534432717832222) (lf 16980091053) (lf 16980091053)) (node (lf 8523604055) (lf 1130517868967493702) (lf 8523604055) (lf 8523604055)) (node (lf 9408965512754617893054) (lf 8560226100085774745656) (lf 9408965512754617893054) (lf 9408965512754617893054)))))) (node (node (node (node (node (lf 155653) (lf 70926889394241) (lf 9445777902016500924472) (lf 155653)) (node (lf 56628540203047) (lf 1144000075715338268) (lf 56628540203047) (lf 56628540203047)) (node (lf 4362592303) (lf 7822194193255813709854) (lf 4362592303) (lf 4362592303)) (node (lf 15101321431) (lf 1044943975603830854) (lf 15101321431) (lf 15101321431))) (node (node (lf 9740205143286557491204) (lf 3457325) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11611234469) (lf 1135023662652096579) (lf 11611234469) (lf 11611234469)) (node (lf 1035945575395639430) (lf 7379562420672666271798) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986815079) (lf 9445471630853560107016) (lf 7986815079) (lf 7986815079))) (node (node (lf 83418980840614172431630340) (lf 3408215) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101716973740181) (lf 100067101294636) (lf 101716973740181) (lf 101716973740181)) (node (lf 7449698375) (lf 1130517865075179532) (lf 7449698375) (lf 7449698375)) (node (lf 1957999) (lf 9445471634152094990350) (lf 1957999) (lf 1957999))) (node (node (lf 101715094462601) (lf 13087522846) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288719529) (lf 5829873772398985314328) (lf 106115288719529) (lf 106115288719529)) (node (lf 135804653068487) (lf 891802894427799588) (lf 135804653068487) (lf 135804653068487)) (node (lf 17114783975) (lf 140747555733526) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1335443) (lf 17249050817) (lf 9445777908613570691140) (lf 1335443)) (node (lf 31338833174565) (lf 954870334661230632) (lf 31338833174565) (lf 31338833174565)) (node (lf 12819226783) (lf 8265096195010743402526) (lf 12819226783) (lf 12819226783)) (node (lf 140752589668572) (lf 15838961772) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 900812294652502148) (lf 3424567) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11142112669538808283150) (lf 109961363914776) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 114912455614601) (lf 9371954901322555981888) (lf 114912455614601) (lf 114912455614601)) (node (lf 15503777959) (lf 9445615746041636225032) (lf 15503777959) (lf 15503777959))) (node (node (lf 7822122132367603810436) (lf 3514795) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 31339772796967) (lf 123156980039726) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101206733) (lf 1130517865209397262) (lf 15101206733) (lf 15101206733)) (node (lf 1958125) (lf 8781695092272004923406) (lf 1958125) (lf 1958125))) (node (node (lf 85837127663780156267462668) (lf 12885450816) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 499739) (lf 7822230218754297856024) (lf 499739) (lf 499739)) (node (lf 1827037) (lf 1130504672680280102) (lf 1827037) (lf 1827037)) (node (lf 17248985321) (lf 108862657576996) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 11074084997) (lf 3178761) (lf 140751448047696) (lf 11074084997)) (node (lf 128105521160359) (lf 963869282075697204) (lf 128105521160359) (lf 128105521160359)) (node (lf 1614019) (lf 7527172394363048755240) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 1130537662727225452) (lf 1990887) (lf 1990887))) (node (node (lf 112711552966797) (lf 3440961) (lf 112711552966797) (lf 112711552966797)) (node (lf 1433769) (lf 116558702215196) (lf 1433769) (lf 1433769)) (node (lf 15772246155) (lf 138005084799003) (lf 15772246155) (lf 15772246155)) (node (lf 1908905) (lf 9445777875628221857800) (lf 1908905) (lf 1908905))) (node (node (lf 87421443301511) (lf 3277173) (lf 87421443301511) (lf 87421443301511)) (node (lf 101717107957911) (lf 117659958689846) (lf 101717107957911) (lf 101717107957911)) (node (lf 1744981) (lf 1130504671472320532) (lf 1744981) (lf 1744981)) (node (lf 7986913395) (lf 7674674278363839266836) (lf 7986913395) (lf 7986913395))) (node (node (lf 2080612377) (lf 15033983072) (lf 2080612377) (lf 2080612377)) (node (lf 2056383) (lf 9297870667660967264284) (lf 2056383) (lf 2056383)) (node (lf 6510321749) (lf 1130511270958104632) (lf 6510321749) (lf 6510321749)) (node (lf 2056427) (lf 8560118003799113007142) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4765048839) (lf 3359007) (lf 4765048839) (lf 4765048839)) (node (lf 11611234443) (lf 918844288233209928) (lf 11611234443) (lf 11611234443)) (node (lf 125908377247941) (lf 9371765739143089799212) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564549) (lf 7674512142180183867400) (lf 7852564549) (lf 7852564549))) (node (node (lf 95667109314694) (lf 3490125) (lf 95667109314694) (lf 95667109314694)) (node (lf 31339638579237) (lf 138549069316126) (lf 31339638579237) (lf 31339638579237)) (node (lf 114912724082885) (lf 10402988040) (lf 114912724082885) (lf 114912724082885)) (node (lf 16980484331) (lf 7674737324360576057356) (lf 16980484331) (lf 16980484331))) (node (node (lf 7896026205551489900678) (lf 3383707) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1515577) (lf 139651399532616) (lf 1515577) (lf 1515577)) (node (lf 1098999269653364884) (lf 10403102742) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16980549861) (lf 9076843000750429503508) (lf 16980549861) (lf 16980549861))) (node (node (lf 1351717) (lf 918823944382414872) (lf 1351717) (lf 1351717)) (node (lf 4094009373) (lf 7822230220953321111580) (lf 4094009373) (lf 4094009373)) (node (lf 14832803997) (lf 1130517868833275972) (lf 14832803997) (lf 14832803997)) (node (lf 70927023792239) (lf 134151559610406) (lf 70927023792239) (lf 70927023792239))))) (node (node (node (node (lf 1106053) (lf 141304359002337) (lf 8560181070686570725444) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 864777994370547742) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4228309023) (lf 6715425577628246376478) (lf 4228309023) (lf 4228309023)) (node (lf 14967038111) (lf 1130534361642156102) (lf 14967038111) (lf 14967038111))) (node (node (lf 9740205152083657170948) (lf 3408175) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 130303739125901) (lf 1144031966183538774) (lf 130303739125901) (lf 130303739125901)) (node (lf 40136939708425) (lf 9371846809433940754486) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798663) (lf 8560036922513145774088) (lf 7986798663) (lf 7986798663))) (node (node (lf 99516339626131) (lf 3539287) (lf 99516339626131) (lf 99516339626131)) (node (lf 103916265447573) (lf 116559775957036) (lf 103916265447573) (lf 103916265447573)) (node (lf 12322920481182422974478) (lf 1130533258238197772) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 8523735087) (lf 8781478919489890746382) (lf 8523735087) (lf 8523735087))) (node (node (lf 101165338640532) (lf 11543273516) (lf 101165338640532) (lf 101165338640532)) (node (lf 12416639145) (lf 7526974227183351070744) (lf 12416639145) (lf 12416639145)) (node (lf 1108007568553951382) (lf 1044925283906158628) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577781943) (lf 8560036937906308562980) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 872488965) (lf 17248821441) (lf 9002947965552190685254) (lf 872488965)) (node (lf 57728185999399) (lf 900827139401121836) (lf 57728185999399) (lf 57728185999399)) (node (lf 1581121) (lf 9372080983420424912926) (lf 1581121) (lf 1581121)) (node (lf 843877) (lf 16846323828) (lf 843877) (lf 843877))) (node (node (lf 13624254603) (lf 3178809) (lf 13624254603) (lf 13624254603)) (node (lf 11142328850567594819598) (lf 123155503644696) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 128106595131529) (lf 8265096218100487585864) (lf 128106595131529) (lf 128106595131529)) (node (lf 1621353597059760168) (lf 114358336749576) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 7822230220957885309060) (lf 3178857) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 65424767508503) (lf 105565196386356) (lf 65424767508503) (lf 65424767508503)) (node (lf 5839167571) (lf 1044920335231418382) (lf 5839167571) (lf 5839167571)) (node (lf 1958097) (lf 82473304375316) (lf 1958097) (lf 1958097))) (node (node (lf 990895282651873428) (lf 13423370312) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 417835) (lf 7527136356769936703512) (lf 417835) (lf 417835)) (node (lf 1810587) (lf 1130512369261789222) (lf 1810587) (lf 1810587)) (node (lf 140753999134952) (lf 127554355527716) (lf 140753999134952) (lf 140753999134952)))) (node (node (node (lf 13221601413) (lf 3211535) (lf 9445831958406169002064) (lf 13221601413)) (node (lf 15637749925) (lf 954863182198366262) (lf 15637749925) (lf 15637749925)) (node (lf 1613893) (lf 9298059825442386935848) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 1153059509289091182) (lf 1925283) (lf 1925283))) (node (node (lf 918828892453707914) (lf 3195205) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1581229) (lf 139648446742556) (lf 1581229) (lf 1581229)) (node (lf 59928551710789) (lf 1130484879457419272) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040960235) (lf 81373255860236) (lf 16040960235) (lf 16040960235))) (node (node (lf 118207768879239) (lf 3342711) (lf 118207768879239) (lf 118207768879239)) (node (lf 135802102669479) (lf 109964048269376) (lf 135802102669479) (lf 135802102669479)) (node (lf 12544308438262509879364) (lf 1130531059751780372) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16443662547) (lf 107762072190996) (lf 16443662547) (lf 16443662547))) (node (node (lf 6509813785) (lf 17046986878) (lf 6509813785) (lf 6509813785)) (node (lf 1400987) (lf 7822176177757792567324) (lf 1400987) (lf 1400987)) (node (lf 6241820749) (lf 12349300792) (lf 6241820749) (lf 6241820749)) (node (lf 114852675792889672658419772) (lf 8560172046994641551398) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 13355786375) (lf 3490079) (lf 13355786375) (lf 13355786375)) (node (lf 15771984011) (lf 1135017065582231619) (lf 15771984011) (lf 15771984011)) (node (lf 8412634141899923931268) (lf 9298113870836938735660) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443580645) (lf 9445399573259522048008) (lf 16443580645) (lf 16443580645))) (node (node (lf 1543675923) (lf 3457359) (lf 1543675923) (lf 1543675923)) (node (lf 64324987412517) (lf 98967321215016) (lf 64324987412517) (lf 64324987412517)) (node (lf 130305886822541) (lf 1130533257969762312) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127639725) (lf 9445669791436188024844) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13745439023113) (lf 3506559) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953558569) (lf 138552156323916) (lf 35737953558569) (lf 35737953558569)) (node (lf 1761367) (lf 1071941933532561430) (lf 1761367) (lf 1761367)) (node (lf 16443547829) (lf 7674593214670058078230) (lf 16443547829) (lf 16443547829))) (node (node (lf 88255274378863047984037892) (lf 963853888912908312) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953559213) (lf 9297978754052024352796) (lf 12953559213) (lf 12953559213)) (node (lf 9298167940976408625308) (lf 16845930564) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 115457138711704186634616894) (lf 9445777892120896274470) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 1597573) (lf 17249067201) (lf 8707800059272789360708) (lf 1597573)) (node (lf 100617059360903) (lf 963857187447791646) (lf 100617059360903) (lf 100617059360903)) (node (lf 8523341855) (lf 9297978755151535980574) (lf 8523341855) (lf 8523341855)) (node (lf 8657838175) (lf 16846028880) (lf 8657838175) (lf 8657838175))) (node (node (lf 110511187370117) (lf 3375413) (lf 110511187370117) (lf 110511187370117)) (node (lf 12684992653) (lf 85772107743256) (lf 12684992653) (lf 12684992653)) (node (lf 57729796874309) (lf 7822320312737077985344) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577798375) (lf 101164197019656) (lf 16577798375) (lf 16577798375))) (node (node (lf 117108525703317) (lf 3473755) (lf 117108525703317) (lf 117108525703317)) (node (lf 103915996881045) (lf 139649520484396) (lf 103915996881045) (lf 103915996881045)) (node (lf 1712209) (lf 698140415144149006) (lf 1712209) (lf 1712209)) (node (lf 17114718439) (lf 108861181181966) (lf 17114718439) (lf 17114718439))) (node (node (lf 237595) (lf 11677491246) (lf 237595) (lf 237595)) (node (lf 101716973658265) (lf 6715371531134182948888) (lf 101716973658265) (lf 101716973658265)) (node (lf 761931) (lf 1098968479434702884) (lf 761931) (lf 761931)) (node (lf 135805189939383) (lf 101166076067876) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 134153707094086) (lf 1409392645)) (node (lf 57727112224777) (lf 864786790463569966) (lf 57727112224777) (lf 57727112224777)) (node (lf 12953575609) (lf 8264925063722461151272) (lf 12953575609) (lf 12953575609)) (node (lf 843843) (lf 17181925504) (lf 843843) (lf 843843))) (node (node (lf 1155085) (lf 3391803) (lf 1155085) (lf 1155085)) (node (lf 16040452263) (lf 92369446043676) (lf 16040452263) (lf 16040452263)) (node (lf 8560226109437932765320) (lf 9371900864724097204300) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1621353596925313064) (lf 9445669789237164769288) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 30238650343447) (lf 3309929) (lf 30238650343447) (lf 30238650343447)) (node (lf 65424633159703) (lf 117659824472116) (lf 65424633159703) (lf 65424633159703)) (node (lf 5839151123) (lf 1130534357884059662) (lf 5839151123) (lf 5839151123)) (node (lf 17248919761) (lf 7305649324896429572116) (lf 17248919761) (lf 17248919761))) (node (node (lf 2080563215) (lf 14228414548) (lf 2080563215) (lf 2080563215)) (node (lf 1564861) (lf 9371810764144247308312) (lf 1564861) (lf 1564861)) (node (lf 1826971) (lf 16845684774) (lf 1826971) (lf 1826971)) (node (lf 140753999036600) (lf 140748495257636) (lf 140753999036600) (lf 140753999036600)))) (node (node (node (lf 1105927) (lf 3490073) (lf 140753058660456) (lf 1105927)) (node (lf 12416524425) (lf 918839882200670272) (lf 12416524425) (lf 12416524425)) (node (lf 55531042086981) (lf 9371954888128416448552) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876069) (lf 6051171642093026263048) (lf 1876069) (lf 1876069))) (node (node (lf 2080497671) (lf 3162439) (lf 2080497671) (lf 2080497671)) (node (lf 3691421747) (lf 98966650126366) (lf 3691421747) (lf 3691421747)) (node (lf 59928820162573) (lf 747682759421771784) (lf 59928820162573) (lf 59928820162573)) (node (lf 9224444023324234301610) (lf 9445471633052583362572) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 100615985488007) (lf 3375485) (lf 100615985488007) (lf 100615985488007)) (node (lf 105015642742935) (lf 123158187999296) (lf 105015642742935) (lf 105015642742935)) (node (lf 12544308438262509764628) (lf 1153002877058244628) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 9224480056519836713138) (lf 8560181044298291658772) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 6510092317) (lf 702645109250031640) (lf 6510092317) (lf 6510092317)) (node (lf 1548349) (lf 9297933718055750565916) (lf 1548349) (lf 1548349)) (node (lf 6241755165) (lf 1130533261190987832) (lf 6241755165) (lf 6241755165)) (node (lf 139104664527037) (lf 8560181054193896308774) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 11208417415) (lf 3162407) (lf 11208417415) (lf 11208417415)) (node (lf 59926403964941) (lf 954875276826345539) (lf 59926403964941) (lf 59926403964941)) (node (lf 5839069255) (lf 9298059828740921819182) (lf 5839069255) (lf 5839069255)) (node (lf 15906676933) (lf 82472499068936) (lf 15906676933) (lf 15906676933))) (node (node (lf 12013723795) (lf 3293523) (lf 12013723795) (lf 12013723795)) (node (lf 64325255864341) (lf 112161460944936) (lf 64325255864341) (lf 64325255864341)) (node (lf 8707854109071898132620) (lf 1130538755527983112) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906676909) (lf 8781713105571002810380) (lf 15906676909) (lf 15906676909))) (node (node (lf 31337759301641) (lf 10939990040) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953542169) (lf 138552693194836) (lf 35737953542169) (lf 35737953542169)) (node (lf 12617996332616565440534) (lf 747687708499165220) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2023543) (lf 107762206408726) (lf 2023543) (lf 2023543))) (node (node (lf 6641602578041397330052) (lf 774704902311346204) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12685058205) (lf 7822320292945868685340) (lf 12685058205) (lf 12685058205)) (node (lf 8523620447) (lf 1130537660042870852) (lf 8523620447) (lf 8523620447)) (node (lf 9445881521099734106302) (lf 108863999754296) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 1597575) (lf 2105597) (lf 130855037943876) (lf 1597575)) (node (lf 8486285992611741450374) (lf 900812295390167080) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17114341567) (lf 7896071241543333707806) (lf 17114341567) (lf 17114341567)) (node (lf 141302345490641) (lf 1130534362313244752) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 900803497552822404) (lf 3506485) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1433647) (lf 95667712540696) (lf 1433647) (lf 1433647)) (node (lf 12101424440460528091144) (lf 9371864829330008408128) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16040911047) (lf 7674728314962298044424) (lf 16040911047) (lf 16040911047))) (node (node (lf 99516339626117) (lf 3375457) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857885867424759956) (lf 109962840309806) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53331750395977) (lf 828747553117241358) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773452463) (lf 127552879132686) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1269907) (lf 12215148598) (lf 1269907) (lf 1269907)) (node (lf 12953526425) (lf 7084324427007554584600) (lf 12953526425) (lf 12953526425)) (node (lf 778267) (lf 1153011674963247140) (lf 778267) (lf 778267)) (node (lf 16577896633) (lf 9445561718239270469668) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 4630683653) (lf 3449251) (lf 9445831952908610863174) (lf 4630683653)) (node (lf 12416524455) (lf 963865983540813870) (lf 12416524455) (lf 12416524455)) (node (lf 565315) (lf 7379517376979811090472) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 1130537662458789992) (lf 1990885) (lf 1990885))) (node (node (lf 95118293049483) (lf 3522875) (lf 95118293049483) (lf 95118293049483)) (node (lf 8781505959233624260750) (lf 100066027552796) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1663051) (lf 9372081019704308629600) (lf 1663051) (lf 1663051)) (node (lf 15638257833) (lf 135249057988616) (lf 15638257833) (lf 15638257833))) (node (node (lf 84023517546404981246148614) (lf 3260781) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104703966975552176150) (lf 105565330604086) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14295916691) (lf 738671705165357076) (lf 14295916691) (lf 14295916691)) (node (lf 2105577) (lf 91269397528596) (lf 2105577) (lf 2105577))) (node (node (lf 999886538786652302) (lf 14362001475) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 2056381) (lf 9298077831044803428376) (lf 2056381) (lf 2056381)) (node (lf 2056395) (lf 1071947981182058534) (lf 2056395) (lf 2056395)) (node (lf 1040507) (lf 9445795905419894161444) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4764803079) (lf 3440925) (lf 140753461313646) (lf 4764803079)) (node (lf 3154485291) (lf 1135012667535679552) (lf 3154485291) (lf 3154485291)) (node (lf 97926681115941660810297348) (lf 7822230229749414133804) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 5534689829625983565832) (lf 7047258149) (lf 7047258149))) (node (node (lf 96217938911371) (lf 3375437) (lf 96217938911371) (lf 96217938911371)) (node (lf 12282388627) (lf 112160789856286) (lf 12282388627) (lf 12282388627)) (node (lf 100344827885064449117683724) (lf 1130512367248523272) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68726792429645) (lf 101164465455116) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 6715326495144419672198) (lf 3473789) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651925142) (lf 116561655005256) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510330671253) (lf 1130494776001740822) (lf 121510330671253) (lf 121510330671253)) (node (lf 13724904574675183108148) (lf 129752305074196) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1351843) (lf 810731500307120152) (lf 1351843) (lf 1351843)) (node (lf 8389140541) (lf 7379481341585722294300) (lf 8389140541) (lf 8389140541)) (node (lf 16980386013) (lf 1153059505665212472) (lf 16980386013) (lf 16980386013)) (node (lf 9445872513900345000124) (lf 9445669805729839185958) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 40133852209159) (lf 3326247) (lf 40133852209159) (lf 40133852209159)) (node (lf 11068532857727317475340) (lf 1144026463994478659) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1035945575462789314) (lf 9298023803242437673012) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15369543845) (lf 90169080578056) (lf 15369543845) (lf 15369543845))) (node (node (lf 29139004497941) (lf 3473749) (lf 29139004497941) (lf 29139004497941)) (node (lf 93091568025198314593337364) (lf 138549740404776) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7449747531) (lf 1130493675819008012) (lf 7449747531) (lf 7449747531)) (node (lf 139104127590605) (lf 9445408583757311688718) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3825410057) (lf 10469531676) (lf 3825410057) (lf 3825410057)) (node (lf 11511056563710483300376) (lf 139652339056726) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 103367511432038389123694614) (lf 828752501791981604) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13798700558169410289718) (lf 114359276273686) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 8412526040113556504708) (lf 954852741669879836) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16980091037) (lf 8264898036627138740254) (lf 16980091037) (lf 16980091037)) (node (lf 6376054815) (lf 13288128539) (lf 6376054815) (lf 6376054815)) (node (lf 2105473) (lf 9445669815625443835960) (lf 2105473) (lf 2105473)))))) (node (node (node (node (node (lf 286725) (lf 1729453183866994752) (lf 9445840952411284226104) (lf 286725)) (node (lf 88859811120685952419553314) (lf 774706001822973982) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4362592287) (lf 8264916051025648255006) (lf 4362592287) (lf 4362592287)) (node (lf 17114603743) (lf 1044943973456347206) (lf 17114603743) (lf 17114603743))) (node (node (lf 9740205152082650513412) (lf 3506477) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11611234445) (lf 1144030862041055299) (lf 11611234445) (lf 11611234445)) (node (lf 1646665) (lf 7527136373262611120182) (lf 1646665) (lf 1646665)) (node (lf 7047274567) (lf 6789149491433807593480) (lf 7047274567) (lf 7047274567))) (node (node (lf 86321931657363) (lf 3424599) (lf 86321931657363) (lf 86321931657363)) (node (lf 99517816152213) (lf 105564659515436) (lf 99517816152213) (lf 99517816152213)) (node (lf 7449665551) (lf 10403020812) (lf 7449665551) (lf 7449665551)) (node (lf 8523735147) (lf 6789149494732342476814) (lf 8523735147) (lf 8523735147))) (node (node (lf 101715094446217) (lf 11275624488) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288719513) (lf 6641530511643681980440) (lf 106115288719513) (lf 106115288719513)) (node (lf 135804116066455) (lf 1130512369127571492) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783959) (lf 6789149506826970382372) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1597587) (lf 141304224555201) (lf 114362497499206) (lf 1597587)) (node (lf 22542605918217) (lf 963862685005930536) (lf 22542605918217) (lf 22542605918217)) (node (lf 17114325167) (lf 9298113863140357341214) (lf 17114325167) (lf 17114325167)) (node (lf 1153045214564942032) (lf 16846258284) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1006739467) (lf 3473719) (lf 1006739467) (lf 1006739467)) (node (lf 11142328850567594852390) (lf 112160387203096) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 128106595147913) (lf 9372081002112122585152) (lf 128106595147913) (lf 128106595147913)) (node (lf 9076870068535266164902) (lf 7674737322161552801800) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7822230220957885309074) (lf 3162467) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 65424767508531) (lf 138550143057966) (lf 65424767508531) (lf 65424767508531)) (node (lf 15101206729) (lf 10403037198) (lf 15101206729) (lf 15101206729)) (node (lf 16040927441) (lf 8781713106670514438158) (lf 16040927441) (lf 16040927441))) (node (node (lf 103914386137229) (lf 13087801408) (lf 103914386137229) (lf 103914386137229)) (node (lf 516147) (lf 7084369463003828371480) (lf 516147) (lf 516147)) (node (lf 1810643) (lf 1130511269750145062) (lf 1810643) (lf 1810643)) (node (lf 17248985273) (lf 8560181053094384680996) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 13221568645) (lf 3211529) (lf 9003056057440805912656) (lf 13221568645)) (node (lf 128104447402121) (lf 1008905279020490804) (lf 128104447402121) (lf 128104447402121)) (node (lf 1630403) (lf 7822320299542938452008) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 1130537662861443182) (lf 1892547) (lf 1892547))) (node (node (lf 774704907278172292) (lf 3522881) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1581231) (lf 117658213859356) (lf 1581231) (lf 1581231)) (node (lf 1053954476615417994) (lf 1130480481410842632) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15638012073) (lf 9445795890026731372552) (lf 15638012073) (lf 15638012073))) (node (node (lf 100615985504407) (lf 3309941) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802102669491) (lf 123157516910646) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327135158341) (lf 1130512368053829652) (lf 64327135158341) (lf 64327135158341)) (node (lf 7852679251) (lf 101165002326036) (lf 7852679251) (lf 7852679251))) (node (node (lf 4362330141) (lf 16912769148) (lf 4362330141) (lf 4362330141)) (node (lf 1466539) (lf 6715371533333206204444) (lf 1466539) (lf 1466539)) (node (lf 6510321741) (lf 1130512370469748792) (lf 6510321741) (lf 6510321741)) (node (lf 2072701) (lf 8707691956389057855526) (lf 2072701) (lf 2072701)))) (node (node (node (lf 9597689991) (lf 3408159) (lf 9597689991) (lf 9597689991)) (node (lf 15772000427) (lf 954873083104755784) (lf 15772000427) (lf 15772000427)) (node (lf 117111747289221) (lf 9298023798844391161900) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564517) (lf 81372987424776) (lf 7852564517) (lf 7852564517))) (node (node (lf 95668115988618) (lf 3539277) (lf 95668115988618) (lf 95668115988618)) (node (lf 31339638579221) (lf 139648580960286) (lf 31339638579221) (lf 31339638579221)) (node (lf 130306155323589) (lf 16845438984) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726093) (lf 108861046964236) (lf 15906726093) (lf 15906726093))) (node (node (lf 7896026205551422750854) (lf 3408255) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35737953558581) (lf 116561923440716) (lf 35737953558581) (lf 35737953558581)) (node (lf 1098995421161226388) (lf 16845553686) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16980549845) (lf 90170020102166) (lf 16980549845) (lf 16980549845))) (node (node (lf 29140078370853) (lf 918817891968114712) (lf 29140078370853) (lf 29140078370853)) (node (lf 8389107757) (lf 9371756723147742019612) (lf 8389107757) (lf 8389107757)) (node (lf 16980353229) (lf 13153894427) (lf 16980353229) (lf 16980353229)) (node (lf 69826975227967) (lf 140748629475366) (lf 69826975227967) (lf 69826975227967))))) (node (node (node (node (lf 1138821) (lf 141304359002305) (lf 9445624786226239815748) (lf 1138821)) (node (lf 100617059377319) (lf 900806791725080606) (lf 100617059377319) (lf 100617059377319)) (node (lf 8523341879) (lf 7084369466302363254814) (lf 8523341879) (lf 8523341879)) (node (lf 17114587295) (lf 1130537660177088582) (lf 17114587295) (lf 17114587295))) (node (node (lf 92919001325703) (lf 3457327) (lf 92919001325703) (lf 92919001325703)) (node (lf 12684992677) (lf 1144037459110920259) (lf 12684992677) (lf 12684992677)) (node (lf 57729796874311) (lf 9298113876334496874550) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986798631) (lf 8707610875103090622472) (lf 7986798631) (lf 7986798631))) (node (node (lf 117108525670547) (lf 3359067) (lf 117108525670547) (lf 117108525670547)) (node (lf 101716973625493) (lf 117659287601196) (lf 101716973625493) (lf 101716973625493)) (node (lf 12322920488879407054862) (lf 1071941932861472780) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 13503584176538450182190) (lf 9076626824669780443150) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 828746454143238280) (lf 13087637548) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416639129) (lf 6641539518842936737816) (lf 12416639129) (lf 12416639129)) (node (lf 1108003719927611542) (lf 1130531060825522212) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16577650871) (lf 8707610890496253411364) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1409359877) (lf 17248821441) (lf 9445669823322025230406) (lf 1409359877)) (node (lf 57727112241161) (lf 954857684640227372) (lf 57727112241161) (lf 57727112241161)) (node (lf 8657575999) (lf 6641602578033813061672) (lf 8657575999) (lf 8657575999)) (node (lf 942181) (lf 16846340214) (lf 942181) (lf 942181))) (node (node (lf 11476787339) (lf 3211577) (lf 11476787339) (lf 11476787339)) (node (lf 11745452199) (lf 138548666662936) (lf 11745452199) (lf 11745452199)) (node (lf 128107132035209) (lf 9298167929425630068808) (lf 128107132035209) (lf 128107132035209)) (node (lf 13282128667113555558440) (lf 8560226073697495678984) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1237015) (lf 3211625) (lf 1237015) (lf 1237015)) (node (lf 65424633258023) (lf 109963242962996) (lf 65424633258023) (lf 65424633258023)) (node (lf 7718215763) (lf 1130531059349127182) (lf 7718215763) (lf 7718215763)) (node (lf 17248919785) (lf 8781325800401094754324) (lf 17248919785) (lf 17248919785))) (node (node (lf 990895282651873420) (lf 13691543628) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 417819) (lf 7822284261949826400280) (lf 417819) (lf 417819)) (node (lf 1827027) (lf 936839992360697894) (lf 1827027) (lf 1827027)) (node (lf 1153056760913526968) (lf 129753378816036) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 11074183301) (lf 3244303) (lf 129757942218856) (lf 11074183301)) (node (lf 101716168319113) (lf 963870381587324982) (lf 101716168319113) (lf 101716168319113)) (node (lf 46734412161093) (lf 9371846801737359360040) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990851) (lf 1130538762775740532) (lf 1990851) (lf 1990851))) (node (node (lf 918828892453707908) (lf 3227973) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1581225) (lf 92369580261406) (lf 1581225) (lf 1581225)) (node (lf 42336231399437) (lf 1130485978969063432) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726059) (lf 7231799293808627335180) (lf 15906726059) (lf 15906726059))) (node (node (lf 118209782161559) (lf 3449251) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802102669463) (lf 112163071557696) (lf 135802102669463) (lf 135802102669463)) (node (lf 12544200348022960848916) (lf 1130533258775068692) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16443662515) (lf 8560172037099036901396) (lf 16443662515) (lf 16443662515))) (node (node (lf 6510092319) (lf 17046683715) (lf 6510092319) (lf 6510092319)) (node (lf 2056363) (lf 9297915703657241051164) (lf 2056363) (lf 2056363)) (node (lf 8389369941) (lf 16845832248) (lf 8389369941) (lf 8389369941)) (node (lf 114852675792889672658288700) (lf 9002893904764476096550) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 10134610055) (lf 3522847) (lf 10134610055) (lf 10134610055)) (node (lf 8633859947400709554314) (lf 1135017070347386952) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8412670170696942895236) (lf 7084369475098456277038) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241477) (lf 6124994647185017716744) (lf 15638241477) (lf 15638241477))) (node (node (lf 5570207763) (lf 3490127) (lf 5570207763) (lf 5570207763)) (node (lf 64324987412501) (lf 100066832859176) (lf 64324987412501) (lf 64324987412501)) (node (lf 8707854109071898132676) (lf 1071941932593037320) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307900154029) (lf 127552744914956) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 31337759301653) (lf 3539327) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953558553) (lf 139651667968076) (lf 35737953558553) (lf 35737953558553)) (node (lf 65426781003799) (lf 1130534358420930582) (lf 65426781003799) (lf 65426781003799)) (node (lf 16443416757) (lf 9445480645749396258838) (lf 16443416757) (lf 16443416757))) (node (node (lf 88255274414891845003001860) (lf 1134996726496591896) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953559197) (lf 9371765730346996776988) (lf 12953559197) (lf 12953559197)) (node (lf 1826911) (lf 1130531062973005892) (lf 1826911) (lf 1826911)) (node (lf 115457138711704186097745982) (lf 9445795906519405789222) (lf 115457138711704186097745982) (lf 115457138711704186097745982))))) (node (node (node (node (lf 1138823) (lf 17249067233) (lf 9445669822222513602628) (lf 1138823)) (node (lf 127005875364007) (lf 1008893184392585246) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953575607) (lf 9371765731446508404766) (lf 12953575607) (lf 12953575607)) (node (lf 8657838173) (lf 1044949473161969744) (lf 8657838173) (lf 8657838173))) (node (node (lf 110512261111941) (lf 3391797) (lf 110512261111941) (lf 110512261111941)) (node (lf 15906218125) (lf 86871619387416) (lf 15906218125) (lf 15906218125)) (node (lf 44535120437257) (lf 8265042170506912530496) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257863) (lf 8560117987306438590472) (lf 15638257863) (lf 15638257863))) (node (node (lf 99516071190661) (lf 3490139) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702322458773) (lf 98967723868206) (lf 134702322458773) (lf 134702322458773)) (node (lf 5436448841) (lf 738675560569667598) (lf 5436448841) (lf 5436448841)) (node (lf 16040911023) (lf 9445624756539425865742) (lf 16040911023) (lf 16040911023))) (node (node (lf 253979) (lf 12080930868) (lf 253979) (lf 253979)) (node (lf 12416622761) (lf 7379454317788934766616) (lf 12416622761) (lf 12416622761)) (node (lf 761883) (lf 1130537657895387172) (lf 761883) (lf 761883)) (node (lf 9372058511608756486326) (lf 8560118002699601379364) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 2483134469) (lf 3260675) (lf 140750776959046) (lf 2483134469)) (node (lf 57728185999369) (lf 900827139535339566) (lf 57728185999369) (lf 57728185999369)) (node (lf 12953559225) (lf 6715425583125804515368) (lf 12953559225) (lf 12953559225)) (node (lf 106994141370981130044981282) (lf 1130533264412213352) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 42333143932939) (lf 3440955) (lf 42333143932939) (lf 42333143932939)) (node (lf 16040452239) (lf 94568469331996) (lf 16040452239) (lf 16040452239)) (node (lf 1044945627757707400) (lf 9371909871923351961676) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1908967) (lf 127552476479496) (lf 1908967) (lf 1908967))) (node (node (lf 47830836387863) (lf 3342697) (lf 47830836387863) (lf 47830836387863)) (node (lf 93694038668630720082395158) (lf 123157382692916) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102158438002440724053245970) (lf 1130537656418992142) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2105581) (lf 90169885884436) (lf 2105581) (lf 2105581))) (node (node (lf 86441664369572064459407374) (lf 14227767363) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1548467) (lf 7822320290746845429784) (lf 1548467) (lf 1548467)) (node (lf 1728715) (lf 1044926383417786406) (lf 1728715) (lf 1728715)) (node (lf 140753864818872) (lf 8707908128071660404772) (lf 140753864818872) (lf 140753864818872)))) (node (node (node (lf 1006706695) (lf 3522841) (lf 130857722298476) (lf 1006706695)) (node (lf 15637881001) (lf 954868679756505152) (lf 15637881001) (lf 15637881001)) (node (lf 46734412128261) (lf 9372080988917983051816) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315726437) (lf 6124958618387998687240) (lf 7315726437) (lf 7315726437))) (node (node (lf 3154239495) (lf 3293511) (lf 3154239495) (lf 3154239495)) (node (lf 12282405043) (lf 100066161770526) (lf 12282405043) (lf 12282405043)) (node (lf 59928551661581) (lf 1130494775062216712) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 91268860657676) (lf 1941613) (lf 1941613))) (node (node (lf 118208171532423) (lf 3391869) (lf 118208171532423) (lf 118208171532423)) (node (lf 135801968320663) (lf 138551351017536) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704470319301) (lf 738675561106538518) (lf 134704470319301) (lf 134704470319301)) (node (lf 2007157) (lf 8707754996888236507156) (lf 2007157) (lf 2007157))) (node (node (lf 6510092313) (lf 711652308504789016) (lf 6510092313) (lf 6510092313)) (node (lf 4362575925) (lf 9371720694350722990108) (lf 4362575925) (lf 4362575925)) (node (lf 8389369885) (lf 1071957876786708536) (lf 8389369885) (lf 8389369885)) (node (lf 139104664395965) (lf 9445624769733565399078) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 13355901063) (lf 3227943) (lf 13355901063) (lf 13355901063)) (node (lf 59926403915789) (lf 963882476215304259) (lf 59926403915789) (lf 59926403915789)) (node (lf 98531217821732469624815622) (lf 7822338317239982850094) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676901) (lf 6125057697579801018376) (lf 15906676901) (lf 15906676901))) (node (node (lf 14161207443) (lf 3375445) (lf 14161207443) (lf 14161207443)) (node (lf 64324987297813) (lf 116559507521576) (lf 64324987297813) (lf 64324987297813)) (node (lf 8707854107422429315212) (lf 1130481581190922252) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980484301) (lf 9445795892225754628108) (lf 16980484301) (lf 16980484301))) (node (node (lf 1677893641) (lf 10201096216) (lf 1677893641) (lf 1677893641)) (node (lf 31339638497305) (lf 139652204838996) (lf 31339638497305) (lf 31339638497305)) (node (lf 12618104422856248672278) (lf 747687706351681572) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 69826975260727) (lf 9076680872263355498518) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 8412526040113757855906) (lf 819740898585133084) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 16980091061) (lf 7822338307344378200092) (lf 16980091061) (lf 16980091061)) (node (lf 6510338079) (lf 1130538759554515012) (lf 6510338079) (lf 6510338079)) (node (lf 9445881521099733975230) (lf 9445624779629170049080) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1204363) (lf 17249050849) (lf 140750642741316) (lf 1204363)) (node (lf 8486322021408760414342) (lf 900827139132686376) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12819292335) (lf 9298023791147809767454) (lf 12819292335) (lf 12819292335)) (node (lf 141302345474257) (lf 1130537660848177232) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 900812293645844612) (lf 3522869) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 25841409253391) (lf 98966247473176) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912455614661) (lf 9298113881832055013440) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911015) (lf 107761266884616) (lf 16040911015) (lf 16040911015))) (node (node (lf 117108525670533) (lf 3408225) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002839869819446395028) (lf 112161863598126) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1513262256791060552) (lf 1130504671069667342) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1144045712696983726) (lf 129751902421006) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1269899) (lf 12214362166) (lf 1269899) (lf 1269899)) (node (lf 12416524441) (lf 9371729699350954491928) (lf 12416524441) (lf 12416524441)) (node (lf 680011) (lf 1153059504323035172) (lf 680011) (lf 680011)) (node (lf 17249001705) (lf 7305793448880598712356) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 4630814725) (lf 3482023) (lf 127557308317776) (lf 4630814725)) (node (lf 11342766217) (lf 864790088998453300) (lf 11342766217) (lf 11342766217)) (node (lf 581699) (lf 7527091329569755938856) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 1130538761970434152) (lf 1876163) (lf 1876163))) (node (node (lf 112710479093899) (lf 3350935) (lf 112710479093899) (lf 112710479093899)) (node (lf 12953444525) (lf 105563585773596) (lf 12953444525) (lf 12953444525)) (node (lf 630859) (lf 137997836312584) (lf 630859) (lf 630859)) (node (lf 1908965) (lf 140746616209416) (lf 1908965) (lf 1908965))) (node (node (lf 87421443301523) (lf 3162479) (lf 87421443301523) (lf 87421443301523)) (node (lf 93696104730989123407757334) (lf 109963377180726) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16309215443) (lf 738675560972320788) (lf 16309215443) (lf 16309215443)) (node (lf 1908945) (lf 8560036929110215540756) (lf 1908945) (lf 1908945))) (node (node (lf 999903581552459926) (lf 14362894422) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1564851) (lf 9371864807339775852568) (lf 1564851) (lf 1564851)) (node (lf 1663131) (lf 1130534359494672422) (lf 1663131) (lf 1663131)) (node (lf 2072827) (lf 9445831934216913190948) (lf 2072827) (lf 2072827)))) (node (node (node (lf 2617368583) (lf 3473693) (lf 140753863966836) (lf 2617368583)) (node (lf 7181017131) (lf 1135014321366990912) (lf 7181017131) (lf 7181017131)) (node (lf 117111747322053) (lf 9297969755648862617644) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852630117) (lf 6789068426640514777096) (lf 7852630117) (lf 7852630117))) (node (node (lf 96217938911367) (lf 3391821) (lf 96217938911367) (lf 96217938911367)) (node (lf 16308953267) (lf 116558836432926) (lf 16308953267) (lf 16308953267)) (node (lf 100344827939109294114947084) (lf 936833943771676680) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792233005) (lf 107761535320076) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7895918115861830975622) (lf 3506557) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076626847213796245654) (lf 117661166649416) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704470204565) (lf 1130511268676403222) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980549875) (lf 134150351650836) (lf 16980549875) (lf 16980549875))) (node (node (lf 1368227) (lf 819738699561877528) (lf 1368227) (lf 1368227)) (node (lf 4094074925) (lf 9297942725255005323292) (lf 4094074925) (lf 4094074925)) (node (lf 15101304989) (lf 891820483057057819) (lf 15101304989) (lf 15101304989)) (node (lf 9445872513899808129212) (lf 127554489745446) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 40133852209157) (lf 3375405) (lf 40133852209157) (lf 40133852209157)) (node (lf 11068532865973856059404) (lf 963886874261880899) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 963880284776317062) (lf 7822320306140008218676) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9003074085041038983332) (lf 8560027915313891016712) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 46731190542357) (lf 3490133) (lf 46731190542357) (lf 46731190542357)) (node (lf 93091568025196665124454420) (lf 139649252048936) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 7449747527) (lf 1130494775330652172) (lf 7449747527) (lf 7449747527)) (node (lf 139104127590573) (lf 6789140487533087719438) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10330428896601853558792) (lf 13087506460) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115288719541) (lf 138553498501216) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804116164807) (lf 828752499644497956) (lf 135804116164807) (lf 135804116164807)) (node (lf 17114783987) (lf 9445669796933746163734) (lf 17114783987) (lf 17114783987))) (node (node (lf 1368103) (lf 954848888547205148) (lf 1368103) (lf 1368103)) (node (lf 9298023808193998979228) (lf 9297915704756752678942) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1040479) (lf 13288824902) (lf 1040479) (lf 1040479)) (node (lf 70927023841377) (lf 127555697705016) (lf 70927023841377) (lf 70927023841377)))))) (node (node (node (node (node (lf 548871) (lf 17249067261) (lf 7674737355146901635140) (lf 548871)) (node (lf 88859811084653856798556166) (lf 810734798842003486) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8523358271) (lf 9371720695450234617886) (lf 8523358271) (lf 8523358271)) (node (lf 15101321375) (lf 1130531063107223622) (lf 15101321375) (lf 15101321375))) (node (node (lf 79791760605869319544422404) (lf 3522861) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 15906218155) (lf 1008923970718318659) (lf 15906218155) (lf 15906218155)) (node (lf 44535120453701) (lf 9298023804341949300790) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274535) (lf 7305658325498614562824) (lf 7047274535) (lf 7047274535))) (node (node (lf 99516071190675) (lf 3473751) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702322573461) (lf 109962706092076) (lf 134702322573461) (lf 134702322573461)) (node (lf 12322920488879407054918) (lf 16845471756) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 69826438324271) (lf 8781397854696597929998) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 828746454143238280) (lf 13087604776) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953526455) (lf 7084252369413516525592) (lf 12953526455) (lf 12953526455)) (node (lf 1108007568553951430) (lf 11007123492) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17114783927) (lf 7305658340891777351716) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 7158066364012550996100) (lf 2105569) (lf 8560226107782356140102) (lf 7158066364012550996100)) (node (lf 57727112241189) (lf 1144006672785104936) (lf 57727112241189) (lf 57727112241189)) (node (lf 17114325151) (lf 9371909846634584522782) (lf 17114325151) (lf 17114325151)) (node (lf 140752589668560) (lf 16846274670) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 9597722763) (lf 3506487) (lf 9597722763) (lf 9597722763)) (node (lf 11142328842320922066958) (lf 116558433779736) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 128107132035269) (lf 9298077857433082495048) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 108860778528776) (lf 1908841) (lf 1908841))) (node (node (lf 7822230218758660702340) (lf 3195235) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339772698647) (lf 139649654702126) (lf 31339772698647) (lf 31339772698647)) (node (lf 123159329734856) (lf 9530466318) (lf 123159329734856) (lf 123159329734856)) (node (lf 1958121) (lf 6789077440436839301140) (lf 1958121) (lf 1958121))) (node (node (lf 846763051944411276) (lf 13423108168) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 516139) (lf 9371765728147973521432) (lf 516139) (lf 516139)) (node (lf 1810635) (lf 891803996086911014) (lf 1810635) (lf 1810635)) (node (lf 16443580601) (lf 9445624768634053771300) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 10000375941) (lf 3293449) (lf 9445777915210640457808) (lf 10000375941)) (node (lf 12416524453) (lf 1135006070465912884) (lf 12416524453) (lf 12416524453)) (node (lf 1663171) (lf 7896107275837910876200) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 1108016360619688046) (lf 1892515) (lf 1892515))) (node (node (lf 918820095354028164) (lf 3547567) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12953428137) (lf 123155772080156) (lf 12953428137) (lf 12953428137)) (node (lf 1679437) (lf 698136016694919176) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 8781289767206029213708) (lf 7449976939) (lf 7449976939))) (node (node (lf 118208171548823) (lf 3252619) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802505339063) (lf 138550679928886) (lf 135802505339063) (lf 135802505339063)) (node (lf 64327135158293) (lf 10403086356) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986896947) (lf 7305793440084505690132) (lf 7986896947) (lf 7986896947))) (node (node (lf 6509813789) (lf 16912449603) (lf 6509813789) (lf 6509813789)) (node (lf 1466523) (lf 7379454319987958022172) (lf 1466523) (lf 1466523)) (node (lf 8389402717) (lf 936849887965347896) (lf 8389402717) (lf 8389402717)) (node (lf 70926889558125) (lf 9445561719338782097446) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 10134560903) (lf 3440927) (lf 10134560903) (lf 10134560903)) (node (lf 11745452171) (lf 954873077803057219) (lf 11745452171) (lf 11745452171)) (node (lf 8412670172896167502018) (lf 9298059827641410191404) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6778560549) (lf 8707529810309797806088) (lf 6778560549) (lf 6778560549))) (node (node (lf 95668115988614) (lf 3359055) (lf 95668115988614) (lf 95668115988614)) (node (lf 64325255864371) (lf 94569274638376) (lf 64325255864371) (lf 64325255864371)) (node (lf 114912724033677) (lf 1044920334828765192) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726061) (lf 9445624755439914237964) (lf 15906726061) (lf 15906726061))) (node (node (lf 1253401) (lf 3441023) (lf 1253401) (lf 1253401)) (node (lf 31339772813353) (lf 117661435084876) (lf 31339772813353) (lf 31339772813353)) (node (lf 9003002017000365523092) (lf 1044920335768289302) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980549813) (lf 9445471638550141501462) (lf 16980549813) (lf 16980549813))) (node (node (lf 55528357437477) (lf 954852741401444376) (lf 55528357437477) (lf 55528357437477)) (node (lf 8389107741) (lf 7379517370382741323804) (lf 8389107741) (lf 8389107741)) (node (lf 14832738461) (lf 13154607172) (lf 14832738461) (lf 14832738461)) (node (lf 115457138711704186634747998) (lf 8707908129171172032550) (lf 115457138711704186634747998) (lf 115457138711704186634747998))))) (node (node (node (node (lf 1204357) (lf 2105599) (lf 114362363281476) (lf 1204357)) (node (lf 100616656707719) (lf 918821190502998046) (lf 100616656707719) (lf 100616656707719)) (node (lf 4228243487) (lf 7896026205547059920926) (lf 4228243487) (lf 4228243487)) (node (lf 1144037465621446814) (lf 1130538759688732742) (lf 1144037465621446814) (lf 1144037465621446814))) (node (node (lf 110511187370119) (lf 3506479) (lf 110511187370119) (lf 110511187370119)) (node (lf 11611185293) (lf 1144052852273938499) (lf 11611185293) (lf 11611185293)) (node (lf 44535120453641) (lf 9372080996614564446262) (lf 44535120453641) (lf 44535120453641)) (node (lf 6912794663) (lf 9002758780282980319240) (lf 6912794663) (lf 6912794663))) (node (node (lf 86321931657349) (lf 3391835) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702591025317) (lf 123156845821996) (lf 134702591025317) (lf 134702591025317)) (node (lf 12322920488879407022094) (lf 1130534357749841932) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 17114718443) (lf 7674728318260832927758) (lf 17114718443) (lf 17114718443))) (node (node (lf 101165338640520) (lf 11677319203) (lf 101165338640520) (lf 101165338640520)) (node (lf 106115288703129) (lf 7084261376612771282968) (lf 106115288703129) (lf 106115288703129)) (node (lf 1108007568553853078) (lf 1071946881670430756) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 135805995245751) (lf 9002758795676143108132) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 2483101701) (lf 3187075) (lf 127556637229126) (lf 2483101701)) (node (lf 31338833158153) (lf 963864884029186092) (lf 31338833158153) (lf 31338833158153)) (node (lf 8657575993) (lf 7379472340983537303592) (lf 8657575993) (lf 8657575993)) (node (lf 827459) (lf 17180917787) (lf 827459) (lf 827459))) (node (node (lf 13624270987) (lf 3277113) (lf 13624270987) (lf 13624270987)) (node (lf 11745452175) (lf 139648178307096) (lf 11745452175) (lf 11745452175)) (node (lf 1044949476249747652) (lf 9372081006510169096264) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 13282128667113555558440) (lf 8707800026287440527368) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 17044108140563) (lf 3228009) (lf 17044108140563) (lf 17044108140563)) (node (lf 65424633258007) (lf 112162266251316) (lf 65424633258007) (lf 65424633258007)) (node (lf 5704933395) (lf 1130533258372415502) (lf 5704933395) (lf 5704933395)) (node (lf 15906709713) (lf 6125057704176870785044) (lf 15906709713) (lf 15906709713))) (node (node (lf 8117414155484147122316) (lf 13690830915) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 352283) (lf 7896071238244798824472) (lf 352283) (lf 352283)) (node (lf 1827019) (lf 1130517866820010022) (lf 1827019) (lf 1827019)) (node (lf 140753999134904) (lf 130852890460196) (lf 140753999134904) (lf 140753999134904)))) (node (node (node (lf 13221666949) (lf 3277077) (lf 130857453863016) (lf 13221666949)) (node (lf 128105521160357) (lf 1135007169977540662) (lf 128105521160357) (lf 128105521160357)) (node (lf 55530505183301) (lf 7822338313941447966760) (lf 55530505183301) (lf 55530505183301)) (node (lf 1990819) (lf 76974940848136) (lf 1990819) (lf 1990819))) (node (node (lf 1171471) (lf 3293509) (lf 1171471) (lf 1171471)) (node (lf 105564794618024) (lf 94568603549726) (lf 105564794618024) (lf 105564794618024)) (node (lf 59928820162629) (lf 738675560167014408) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943819) (lf 6789140486433576091660) (lf 16040943819) (lf 16040943819))) (node (node (lf 100615985488019) (lf 3187075) (lf 100615985488019) (lf 100615985488019)) (node (lf 100617327796375) (lf 116561118134336) (lf 100617327796375) (lf 100617327796375)) (node (lf 12544308438262509879316) (lf 1071941933398343700) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577880275) (lf 7674737328758622568468) (lf 16577880275) (lf 16577880275))) (node (node (lf 4362313753) (lf 17047249022) (lf 4362313753) (lf 4362313753)) (node (lf 2056347) (lf 9371702679952213475356) (lf 2056347) (lf 2056347)) (node (lf 6241820701) (lf 1044936279022436408) (lf 6241820701) (lf 6241820701)) (node (lf 114852675792889672121417788) (lf 9445615762534310641702) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 11208351879) (lf 3178789) (lf 11208351879) (lf 11208351879)) (node (lf 1417261) (lf 1144024264971190339) (lf 1417261) (lf 1417261)) (node (lf 8412670172895966150788) (lf 8264961095818015064110) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241445) (lf 6789077433839769534472) (lf 15638241445) (lf 15638241445))) (node (node (lf 10134659219) (lf 3539279) (lf 10134659219) (lf 10134659219)) (node (lf 31339638464533) (lf 105564391079976) (lf 31339638464533) (lf 31339638464533)) (node (lf 8117504253868195217548) (lf 1130534357481406472) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980484325) (lf 129751768203276) (lf 16980484325) (lf 16980484325))) (node (node (lf 1677910025) (lf 3244417) (lf 1677910025) (lf 1677910025)) (node (lf 31339772715033) (lf 117661971955796) (lf 31339772715033) (lf 31339772715033)) (node (lf 65426780905495) (lf 1130538756467507222) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664330421) (lf 101165136543766) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 99517145063557) (lf 1134990677303123992) (lf 99517145063557) (lf 99517145063557)) (node (lf 16980123837) (lf 7896071240443822080028) (lf 16980123837) (lf 16980123837)) (node (lf 6510338135) (lf 1130533261996294212) (lf 6510338135) (lf 6510338135)) (node (lf 115457101795695841518534718) (lf 107764488110136) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1204359) (lf 17249067201) (lf 127556503011396) (lf 1204359)) (node (lf 6715398561535624495238) (lf 1134993975838007326) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12953575599) (lf 7527136360068471586846) (lf 12953575599) (lf 12953575599)) (node (lf 8657838161) (lf 1130531063778312272) (lf 8657838161) (lf 8657838161))) (node (node (lf 110512261243017) (lf 3424565) (lf 110512261243017) (lf 110512261243017)) (node (lf 130303739076749) (lf 92369177608216) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259970569) (lf 9371846814931498893376) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257831) (lf 8707691939896383438856) (lf 15638257831) (lf 15638257831))) (node (node (lf 117108257235077) (lf 3539291) (lf 117108257235077) (lf 117108257235077)) (node (lf 6936804533563976614036) (lf 100067235512366) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510223437) (lf 747682759824424974) (lf 6510223437) (lf 6510223437)) (node (lf 17114718383) (lf 114358739402766) (lf 17114718383) (lf 17114718383))) (node (node (lf 1286299) (lf 12080144436) (lf 1286299) (lf 1286299)) (node (lf 12416622745) (lf 7527028270378879615000) (lf 12416622745) (lf 12416622745)) (node (lf 778323) (lf 1130538757407031332) (lf 778323) (lf 778323)) (node (lf 17249001717) (lf 8781478931584518651940) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 4630618117) (lf 3293443) (lf 9003056051943247773766) (lf 4630618117)) (node (lf 11342766245) (lf 918829986596020270) (lf 11342766245) (lf 11342766245)) (node (lf 17248559289) (lf 7379508369780556333096) (lf 17248559289) (lf 17248559289)) (node (lf 1892581) (lf 1071984265065775208) (lf 1892581) (lf 1892581))) (node (node (lf 42333143932933) (lf 3473723) (lf 42333143932933) (lf 42333143932933)) (node (lf 131403384971407) (lf 95667980976156) (lf 131403384971407) (lf 131403384971407)) (node (lf 1044949476249747592) (lf 9372081008709192351820) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15638257865) (lf 129751499767816) (lf 15638257865) (lf 15638257865))) (node (node (lf 47832447000599) (lf 3195245) (lf 47832447000599) (lf 47832447000599)) (node (lf 93696104730989123407855654) (lf 138550545711156) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430150867) (lf 1152999578523361294) (lf 14430150867) (lf 14430150867)) (node (lf 1941713) (lf 9002749779680795328532) (lf 1941713) (lf 1941713))) (node (node (lf 105014031999119) (lf 14228676692) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548459) (lf 9371846792941266337816) (lf 1548459) (lf 1548459)) (node (lf 2056403) (lf 1130531060959739942) (lf 2056403) (lf 2056403)) (node (lf 2056315) (lf 9003056033251550101540) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1543577607) (lf 3375389) (lf 134156257230956) (lf 1543577607)) (node (lf 15637749897) (lf 963875879145463872) (lf 15637749897) (lf 15637749897)) (node (lf 97926681115943860034904130) (lf 8264925065921484406828) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852597349) (lf 6789041405042750504968) (lf 7852597349) (lf 7852597349))) (node (node (lf 3154370575) (lf 3375433) (lf 3154370575) (lf 3154370575)) (node (lf 12148170899) (lf 105563719991326) (lf 12148170899) (lf 12148170899)) (node (lf 100344827939109294114947140) (lf 828747552714588168) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68726792478797) (lf 9445480640251838119948) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 118209782210711) (lf 3416479) (lf 118209782210711) (lf 118209782210711)) (node (lf 7010591510958326464662) (lf 139650862661696) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 117112149942421) (lf 747680004065943574) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727329415253) (lf 9445624759837960749076) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 303139) (lf 756694357796782104) (lf 303139) (lf 303139)) (node (lf 4362575917) (lf 6715398554930970476572) (lf 4362575917) (lf 4362575917)) (node (lf 15101305045) (lf 1130537659237564472) (lf 15101305045) (lf 15101305045)) (node (lf 9445872513900345131228) (lf 114360350015526) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13356032135) (lf 3260711) (lf 13356032135) (lf 13356032135)) (node (lf 11068316684945203691532) (lf 1008918473160097859) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 127008023060679) (lf 9298077843139431333934) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443547845) (lf 6789140484234552836104) (lf 16443547845) (lf 16443547845))) (node (node (lf 7748434236364146507923) (lf 3391829) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93089501971846011145191444) (lf 117659019165736) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8707854109071898083468) (lf 1130484879725854732) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980484269) (lf 5534689832924518449166) (lf 16980484269) (lf 16980484269))) (node (node (lf 3825410069) (lf 13087473688) (lf 3825410069) (lf 3825410069)) (node (lf 35737953443865) (lf 123159664394326) (lf 35737953443865) (lf 35737953443865)) (node (lf 12618104419007622332438) (lf 1130494776941264932) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 69826975031351) (lf 108861718052886) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 8412490009117514285188) (lf 864776894858919964) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12684992669) (lf 9298077833243826683932) (lf 12684992669) (lf 12684992669)) (node (lf 778327) (lf 1153059506470518852) (lf 778327) (lf 778327)) (node (lf 9445881521099197104318) (lf 114361557975096) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 1335435) (lf 17249050817) (lf 8707908145663846449220) (lf 1335435)) (node (lf 8486322024707295297670) (lf 918841537642201128) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12819292319) (lf 7822338308443889827870) (lf 12819292319) (lf 12819292319)) (node (lf 1153045214564942032) (lf 15570526312) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 7379454317793297612932) (lf 3359031) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 61026049810471) (lf 100065759117336) (lf 61026049810471) (lf 61026049810471)) (node (lf 128106595147973) (lf 9371909865326282195008) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781959) (lf 8707745983091911983112) (lf 16577781959) (lf 16577781959))) (node (node (lf 117110136348821) (lf 3473761) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857885867424645268) (lf 116559910174766) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709085556937) (lf 1130511268139532302) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040960233) (lf 135249460641806) (lf 16040960233) (lf 16040960233))) (node (node (lf 1286173) (lf 13087719478) (lf 1286173) (lf 1286173)) (node (lf 7084382990303170461848) (lf 7379508360984463310872) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 679963) (lf 828753601303609382) (lf 679963) (lf 679963)) (node (lf 17249001657) (lf 107763145932836) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 9463472261) (lf 3514795) (lf 129756331606096) (lf 9463472261)) (node (lf 15637749927) (lf 954862087988478004) (lf 15637749927) (lf 15637749927)) (node (lf 614467) (lf 9371765736944066543656) (lf 614467) (lf 614467)) (node (lf 1876131) (lf 1153059508886437992) (lf 1876131) (lf 1876131))) (node (node (lf 95118293049477) (lf 3375425) (lf 95118293049477) (lf 95118293049477)) (node (lf 1433773) (lf 109961632350236) (lf 1433773) (lf 1433773)) (node (lf 15772262603) (lf 2056219) (lf 15772262603) (lf 15772262603)) (node (lf 15638241481) (lf 8707908112678497615880) (lf 15638241481) (lf 15638241481))) (node (node (lf 100615582834835) (lf 3285391) (lf 100615582834835) (lf 100615582834835)) (node (lf 93696104730988573316399126) (lf 112162400469046) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14430134419) (lf 1130493676355878932) (lf 14430134419) (lf 14430134419)) (node (lf 2105553) (lf 9002758786880050085908) (lf 2105553) (lf 2105553))) (node (node (lf 999903581552459918) (lf 15033720928) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1564843) (lf 6346391615862070296604) (lf 1564843) (lf 1564843)) (node (lf 9224371956932425629850) (lf 1130537658029604902) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2089211) (lf 7674674288259443916838) (lf 2089211) (lf 2089211)))) (node (node (node (lf 2617434119) (lf 3490077) (lf 140753998184566) (lf 2617434119)) (node (lf 7181033515) (lf 1144019866924638272) (lf 7181033515) (lf 7181033515)) (node (lf 125907840344261) (lf 9371756731943835041836) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693637) (lf 7231790284410349322248) (lf 7315693637) (lf 7315693637))) (node (node (lf 783713206178758790) (lf 3440973) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8929043885775664726162) (lf 117658348077086) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100344827939107644646129676) (lf 1130517864806744072) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13429788191944845590604) (lf 8560172032700990390284) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 7896026205551489900690) (lf 3539325) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9076653869361651826838) (lf 123158724870216) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098999269653364932) (lf 891797948437413910) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443662549) (lf 135249863294996) (lf 16443662549) (lf 16443662549))) (node (node (lf 1400995) (lf 864774695835664408) (lf 1400995) (lf 1400995)) (node (lf 4094074909) (lf 9371729701549977747484) (lf 4094074909) (lf 4094074909)) (node (lf 14832804045) (lf 891820486613844036) (lf 14832804045) (lf 14832804045)) (node (lf 9335178535360133824700) (lf 129753513033766) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 40134926082057) (lf 3391789) (lf 40134926082057) (lf 40134926082057)) (node (lf 90673421238057828838834188) (lf 1008922871206674499) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1035937878814244998) (lf 7822338320538517733428) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1892455) (lf 8707601867903835865096) (lf 1892455) (lf 1892455))) (node (node (lf 46732801155093) (lf 3539285) (lf 46732801155093) (lf 46732801155093)) (node (lf 93091568025198314593222676) (lf 95669054717996) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5436399631) (lf 1130511268005314572) (lf 5436399631) (lf 5436399631)) (node (lf 139104127393965) (lf 90169483231246) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 84122774184073) (lf 10940039198) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107974297) (lf 139653010145376) (lf 101717107974297) (lf 101717107974297)) (node (lf 118211661586583) (lf 1130504672546062372) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880279) (lf 127553416003606) (lf 16577880279) (lf 16577880279))) (node (node (lf 30239724216359) (lf 963856087936163868) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564735) (lf 9371702681051725103134) (lf 1564735) (lf 1564735)) (node (lf 778271) (lf 13288562758) (lf 778271) (lf 778271)) (node (lf 70927023841345) (lf 140749837434936) (lf 70927023841345) (lf 70927023841345)))))))
set_option maxRecDepth 524288 in
private def p33870 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10ec018845aa1d30604874513184d20f42465d1311195466e0ec868d066608228ccc1d90d1e0822121c6970485465e12980a0a32b109c30681bc926b24d443d519385260a141e848d591aa463e8c786a8a32316bc276518f923224ca891c94f125531466288aee8b1f111425091228b1b16342d6858ea31b01dc86a518b8a6e162a8c4c7490cee194283fc44320fd000e02b813b0006021a49ac8bd126a1aaa8c3c68b0ade11d28c2d16d00b6460e499808706bf2464423435d86ba0ef41af5181807e4552886c1d7221921d60ec83290456082489786b0909b036443a8947109945fe007800b02b511ee222847a82db0764075816d064e082409d887710a324fc428431f80e211fa18ec31f076a0c728bec5d722f7180c31050bf80ee42fa63dc1470c16162a62ec1130bc6158a62ccc5318f60f9462c4c5387b60f541eb8c5c98a33144401880118a9314662887ff18a545e62d485a308421fd20b1c03f01320054064415f82c6005c0af45598f0e15628bbc1db009207ca8bac52522c5422600e80bd211145ce13e917192b6220e4a08882910f231c443516f8586038a8b6c6850d5d45ae12d82a8a2d319ec0fd45578aae16fa1a3c0a7018906fe1dc83b30c0e06fa1a2c347068a0f428b3c41d06ad4596077815ca2c7209c31351618e16143446e895711d141f615487bb20f9457e45e8934a2bb1ca43da41eb83ae00d413a81eaa2b703bc0935159814e038a8abc0a701bd455605380c8a2a7029c0135151a1460f443a882dea2370b4c1d8911b12a5087e350821ea29f20ac313514d81c6098c05382988c53110c2eb85d908dd189e31485a30c4d452e4b688bb8762231c45d51498672451e4b388a3929a228a8a2c4430cee11bc2f1855d20cd06b60cb81aca287029c06351418a721d4a89fc1df04c6009a89eca951526071c555513b83422b1a89cc329041144de00c8650a26b10f40318474928724fc4a1513385aa0f42421c0e7108544c64a88844a25f039c495512d9566071c566512b802e007407051298932123466d4d519bae0bbc6a851278a9644964ac88f9929a23e2891c04508d9448632887c10e9e16fa88fc1c5159944761d888bf2237258c4585119880610c288bc5c70f91116621d84589d9300d401e8ec8929f253c46947cb8f721f2a88ac1a115653c9e0ba816f02f63c9a889ca95038a2a823e4c7b90f9144465548a9f02722a523a5c7c10e95443e21d8659092611623a5c74b0b7d4436177865b007207b2455c37910e6253c455510b8ede1f6a884c4bd0b8a1362066c60d084e1fda065c0cb001a0332840c41f2101440e2ef845d09dd1e463df86090f221fd22c9c3e50dba1f3a0dec19903791386302910289b7136c2c984e0a20f170c30c51058f7a17843b287dea2071efc40c910188361fda3eec83b10cd09362f287dc82571ef43ed87dd0e9219c43284125824a003c09540a383b6010c33c830f049a07e2050c0a30016028287fc067014120ce0278468906300244198830890701d424150fd8f7e1df43fa85ad0ea543ee4b0891a890711142c2869f090543e621287f8a1ef19b4233424383ba0d24121821ca1eb196c0f550f3871a1eca2acc4210fe515562aa85590b7d08fe0ee8697047e086a878c6810d6143be3b687b0a1db0b541ac48ad90e222b2875c94f1255437e0cb90dea1d303bc0b047f98f7e1fe2457c93f115d439e22181db00a2009a4a2c5370b7d127e24f90e2927b253c49e483990722512698cd331a6216fa872c67b00a211aa438c95110e1438e34a90daa1c303c41e840b1833a02c286fc5bf077606ba86ec44508f9436e222847ea1ab111486a50d98a1241ee41e886891d741ec47550d78f7e087c34e86a10ff14356351847ea1a71a8410e50d183ba087a28fc51f0c4141a62ee9068a19f0fdc0d550cd823a043401350cb8212045c01341ab8bc606aa864c5df0ac1431e2228482a18b11143518482a173065c85c50b783ba1a8c10f4939832e42da473c96311cd213e49f884e913b251c49c4841908222724b7c94712dd430e3de87dca183254446550bf8d460872480c963120120f641e88ea90ff255c43f50bd92aa2472484c923121120ee41d8904a177242449188a6a15f065c85750b98bce42de1f681ac8187179c06150af8bd242ba3f9c7bf0fe542d635790b39196254449650b18332067407050af87f606b2856c897129a2562855c83f12b942a64b08952a14f0f1415d50a5818206b2851c1df03c20f42841c7b921054286032809d001a0382842c401210921664ab8858a13f4244218509d81ba06fa44ac9571129426e22384490b7d4266295854ea12f14ac2ba509585aa424e13083f107a142464aa88c0a11f0fcc0889066a11b035c56c508b9546073c55f5089835a06a41f98126a10f0aa41d58338a10b0b4c19c50838baa1f32840c199028a06f283fc67708d9039e4a7887281cb039400a80e6924b25b421888c590822312448c841112120be41789250c6941f683a87eca0f725044b450798292063a83bc2a920eb25a4446c941111922264b18888a0e703bc0135071833206fa837c5370ac525564ab895490c7258c431506d92d621ae491886a92c3258c4b0506b876a0d62061c197018641a61fb81ac907f20fc42f41ab832e044c0d55067832e06aa832c0970321418e36983cb0b7d) (ReplayFast.packedGroup 6 0x48d6438892d0d5548ce02284ab013948061939200a46304441f9922f8bce419a916c2b501c547c632d86aea1a31a1c116820689ef228419c44f189e2169c27b42b985721a7486850d78572435a7b2d1f11ec948ae013814f01bd471e8e39188a43b107c1ad52158cb24852145c28b0d9b1b3490e5229910622ca913c2d5062d4896350821aa44709a432852218aba11ba90fc6d1243b02a4136521b899e443a8eed1dd1dfd484e21083d0a3bb484c8ee52198bb61f5a90bc6550d51484e9098efea42b233c8c4434386860582185c05f0615484e0358fa90a02431c34d8faea42324b4354520f807e0262906c4170871482e34d90c6a413175c2b05207884e48163069070a40724cc31552018cb208228ffc6570d5d462601b91888cc7198c22d51fd883e07028fdc3b306c147e6336846aa3ef16bc31251f587da419a8f9c419037147c62b78fb0a3bb47747d451ef967a04e45ae51ed85ae03da8f5c24523d301a404e51e785b603da8f2c5e70351478e2b085b509dd478611e806921e923c647888cc8d670e341ae46b188d611a433b85628c571acc31586b0a3bf181c0dd51cd80d247328eec4ff1f45476e2ae907ea3b301ac86e508580d642128ebc60d0381475626080b09b0b36046c285bea38f42cc8d451afa352196401d892d2182116a8d4c6590d594626268910e8e931ed43a487b2a30f19cc23551858c0e41c2885c5dd035144262d68562a1eb0acc86bc69d0435429632c916c909f19543554009909e002284ec6a30901421634a84808ab7426c2ad5063892246124b1c059235d255e0ee90d6929b1f0c8314949888647524a3c06f2399250603291c690f70ca443d493f88864622494c43d230d248e03191a89243075c87a45938f72164a48cc7bd2215245e28b9108922b179c85247d18f721f420f4c1d703d107b60eb81ec8347064c0d144578876115a489c365210906d60ca81b4841707641054475887a11d2103c1d9040d08160ec8204918f108c84e47e98f761fa23f7c7bb0fdd1fae3dd87ea8fcf1eec3f347cd8f721f323e7c7b90f9d1fb63dd87ec9153231c454486d918e21b2430c8c710c1215646388549173248c45c48fd92462482476c92311f9238e49188ec917b248c47148539246214a424c8bd109114d648c8534906f246441b48e19282238244bc94d112d22de4ab88b6906b255c41a48dd92ae2372479c96311e5227e4b1889e922324fc4a448f1928e23c231ac9290c69168648b85a0921f24442d0490d92261682479c90d0b4122e648a85a0916f243c2d0453591e614d21d8c8b9076122d645a83b0916722dc1d8483591660ec2004c835001120de41b8008a343065c8d051998d3611ea8b4c06323310c7e222831ea283076c8b446618f8245020f5c66103d53b2601c8ec8849b1ef4126510d84624432419c443106544063df9100a1ef110c87b5069832e41a207bc19b01ed1d4e3e0875284db077c13647f18f7e1fc23fac7bf0fe91fde3df87f68437077410d421983ba0862262c4470989069e0cb81a68353065c0d441af832e06ba0fdc1db03f507e60ed81f883eb076c0fa41f783b607da10bc1dd042d11a6221846888df110c23746d38f861b4a3edc7bd0fb51f663de87d88faf1ef43eb4481888a120216fc1e105bd1506224854083e7076c0f941bb833206ea0e0c199038106e60cc81b88fbf1ef43ef508387ce420a235c44308d5119e221846686ab01cc1aa51b38d3e46ca121c07304850a1e0ef82868f2310843c840cd8f7e033285bc077216d439622190e4a3ab139c23551d3878a0efc1ac51d1804e191410d51cf827a009a8e6c23d013943fe0c1825321fd082634381d9225e08228e5c06903ba08f4158821aa3931e343d851c784a602628e2c06b218d470e2d083b12386245223ec4450ad611f2875c69b21b521ce342887321d645b284ac41d2129217e42f83b12387248c45c430b84560c2a469c5a50b0d21ce0ec843d10e6234c1048475064215ac0b051c1898213ca1a0c34107a1463e39a8298919f463c46751bf82c2007407150f98c1243e2482c5a1120a15d2897d12f0d5d46f604c90d3801a038a1aac1dd06aa434a8cfc1dd06961a8410c50898bce422247bc1dd233d21d64ab88f6908f1a1c43a40899232211c044455b8e9616fc07a85408aaf156c2ab445b8876116a8ddc1d904110c2e0ec868706150a1e3668286a3730a6c8ac421f80e607741aa821ea17f077485f5153808e454a8dbc5a1120b24144a68910a17f0d2485f51b5815616fa8cfc6a1233d457e424915f0d59027e0c2809e855f160c15751b3888a01d42c2848082db017c0b649518d2a11fe222806b08fd21ee11480590d1a21ea49bc951126d46c633185490eb546be114808b865222ac045409f8082027a8d6c8152357181431248b192c622c41d851a9864e46628d3c4450d2a129423f492783ba42fa43dc08b0e861dee3bd892710f546963c6835c8ad305fc04f45658aca16942b451a380820272236c44308d946862f181a886170c9c104430386160c0c1e8408b83b2022a370c6c70dc104ee075813a8afb19143238026855f15f42df4287855e0a1c056826c92971df43284927917a252a465c951124e18d210ec1dd043920e641c88ce8107232c041513983b20164045c68d2271022604480010115467e1a5821ca33b)) (q (ReplayFast.packedGroup 6 0x4e6612d9292a72f1d3c2a05395a28e1fba836c1390fde41b40da53938e061c2c2708b62a35720648d55391916221f413c538f872210e29c6c073042d4e2e1ee82d306ce079417b888105014e2633a81f4a70f1e1c3fa538395b24e0c1f68aa303862afa98ec1ff1167102c0ca88b51166228c446931ca70b228c45a538390524ba41628ad917520b345838aa316362cf4578840f04b604cc0ff908d0bfe0a8c0da938190d6223a9bfc3ed25d14df641492e885d30ba40d1537b8a46189a855d3652156068a9bcc5230bb246b29bbc5d725894dd61f68438a6e7221441f81a2a6e30fbc41192d4a6df19e433a87dea6db1bd4126536b8e161fba9b4c28111020bfa9b3c5e107de208c96753658dba17443e8536387f6430a9b0c6051022188a9afc5d10b254d761fd81aa9103225c440535190fe22549a8535b8eb242b29acc80f0e2e15629abc431074a0bea9aac3d704f94d4e25e84dca6a309f41d582faa69f207496a534d91f2153a9a5c21322cd4d2641b86348dcf1bcc3738650a68f101c3f5534586e244625d4cba915b14d0e28b8618a6830f843ac87cca67b4aec2ba533787d6207c9884ba985962ea45a5532187f24c8299ac2d506354cce2d784f2899313242a54ba9838a2ea455f53278ce611b297bc8b912b92ea60e283f7267e177497a9067267a04449998ba9167a0b4c1b29336975307145d4933f25ea4cf41fb85dd20ce04448678b5b2666030c4d389ab264e10140a4933505a24bd40a48b590b960f540c7808d00d22bc41ab837108422d8c9908b610ffe4bda99ad333031e4d040468af0a6671d5499a933316c14d061b89337a66e4c845b0533f839a2d7a107c149041e0d5a99cc3db25ef427c3e64ba9a5ee07345af92f725ea4bdc0e28ba926720b4c99e839717c14cf61fb85dd20ce04445965339872e4bdc0e29338a67742ec19c5339a6722afc5b083f726414ce61b19335266f2afc59683f70186433c2ee906716b22d6c07c85cb215a1fec3ff86230c0a2d8a99acabf165a433c3ac8b5aa6670fe440e85db0fb54cc695b84d6a65f12f426b532d8232158a995c5dd264d4ca6302880b0c454c9e8349067008e02ec0828026a15b0f8485687cca643176c99053258cee11aa98fc69d04314be64a988e70a192ea616592f917524bd41c68b3c97534c7c5d453238a7603da990c82125fd4c7e1c68c82a63b0cd40d982a2a5f717fc97d531b8836181421c879b0fe94c66046818ea62f0fac98ac39b08714c4e5af81c7157d4c4685785e9052a430a987c11106354c3629b8588a6171fac8a38336a61307fc19b53078bb64b12982c4bd0a194c0e08c831aa603223445252ff8dee430a97ec95d11fa186297dc0d703694be60e492f785962d2a83dd07b0a194bd656c81c915454bce3039080a5e345c413c52ef85a607fc976c8b325d72234152514b8f761ddc169914aa5d310541c38438a5cf1a7c23d52e581ae17fc3dd870b0a1a23a4477883d116e21b44b481b50ada1fba971c5fd097a4b7a970c70b0fd943662ff813908e643640da50ada15a0bea96fc7ed11d6143296ec0b303454b6e22580f90ac14b6608f9066a5af22f44b552d58ece1f6a969c8b912d54b4647c854aa59f1d943ed514ba2961fba966c5dd23e94b2e3bb87eaa59320ac95f52c785a622c2962c6030c454b0e1ee85cb01724b0608081a2a57f175c31152bd912223ba95dc90912d54ae634f847ea56f22f44ae52b58cf207d2959c95b11c213728c3c04f230d3c160d08f4a9dfb01340f94e578cde07d272ac5dd1271394e72b8235046208ac72992b11ca9395e72b8233045a3bf478292b183ea07cc31b800b04354abe2ee81ac9ed301d486e4e71882a0e1421c4341883a0d0415d4e6d9ed239c403180611cd939c67b48e8700be39c27b4c05700b2016c7b452ad9536035c54a50858cde010c0fb44a5894a4212955d26505e222b2839c06d20e54aa607882de8113022443c42b980de0ae2953c60b03794a96343805921a246ec169840925414a8e204825b254320d444582a8a53f18143fa46638a92198a94ec03120c54a6e41e890ca533248c19388aaa1af01bc86b52978d0e1aba94ac56b08f54a4e458887d04f94a4602481f6a4ef19ec93b424f809a093a947c60b20e14a3600581f88e9b1d3416f528b80e60d2410e5289809a19e418a81f8a50f240c2b85285809611a2901c02b24054a0e33d805108dd480e9018084a5031a14248802f22bf196c8af527f8c7209b41e846d18da209b293ec031010d480e1af9202a4f700ac02a8084847308e485f5279848e0c3c0fc527780a211b293ac93306be02128afd15f010949ce15090d0894f19b42538948a3b7013c8ed494980962522938c5cb0a5649be26e926d91c22432127c24f0cde49ae18681f8893f01dc24f526585e24992934c07521c5499e3338458a4cb19940f65263897e1b4a930c2d506b5497e0158080915b22b41bc525d8d46086a85ad0b508b1496e2a7925991f2243a92bc67903f1493601e8489249a07b292ac5a30b15494e31b90daa4a3050407b524f8cde07da926c871125a45b2925c5ad0c410dee177910d115a0dea924c67b03f1491e8a587e8a48b06cc56d5243808a12a404e52418cf607da91fc28f03ed48f60338183013148ee02181f2a47301ac252809ca34f01ac8d35237a21a) (ReplayFast.packedGroup 6 0x13fc6c08da69a2f34ac1138d16a84f16cc2de85ab0b723ea4a138d84a89f387c1138db09b5b36b41138e14a89b088491e544b8442028404c84ad00d24e7e6d8923d1b0e089c70f4d819c06089c6c0523d85224e7a8bfc18322fe48f293cc67924f1512655c8b0101722cbaa23c03f013951160cd819d03ba01dc0135443856a0392a20c071096d03a615880e8a847066c0ce9422a87f49e40fc943d861a158a478c8f108b150ee32a822d0d5903a60ce819900de03a2a18c7370e6a50c2a1cc2271f5150c62d585b30c4a19a60cb8199286219a2a1bcae103862b1a89dc5d507ce1f3a724d40f00d6363a6a7c4971bcd343668681970a0239246a786172275497603b925c9a1b1404686543591ee162aa18d43115620734563543183a6071457046698332065ca1841038032006c3488668801300240815433832e06644be8983038a2692a18d01116a5363e6f38e1f091237f268acd8f0a0a3452a07c673008a12a4a07542f89124292a16c38d029a1e341ad53e181fe4f82a15c19b033a110c0228026a853201c3ed542789fe3452a12cb59157e02e458351c78d0a12348e3542383b6010c01354218eba1f6aa0fc75d0ea550763d0858a8cd319a41e385b90d9619443d387a10ea536ee6dd8da70a0a345aa0dc6631a8d50661c0831a862b013418a484581722bfa040c84501014a0602d9280a82f016c23a54158886111425a54138b16431aa08c6830d5d503e272846a8afb066c0ce857c99531f8c654540d8c821c0261ac3291869502e49684850c5545fe1a4917e8277015c0b5813aa8131a5c10d5407a46a248248cc5e107ea2462a02c30f03e91bc637286f10ca1500e40d83fb0bd24f7c861875d27e9230e45188c2a8031f0c36785bea7ff178c05780a70b7e0eec0d653fda15e011c8f453fb83a6075454953f982a2055401353f78be61eec0c985c9116d0c5618a93daa6a717149a953f58dde1b8c32853f3883e182c0ab81bc993f17bc2f98c9ea7e342bc2f483fb20ce011c23791450dde1f7a9f7c41f028a06e29f6c60b028e06ea9f5c83d120d4fa6305814703794f9e208870b20f94f9605e8026a7c7107c0a981b8a5eb1bd427a50278cee476c23683a1818206ba140c5b50b5e162a13dc281074209ea808cabd038e2b5a756d0111d5a122c8135023892a124c7614ea3a02a3a8c24c90229753178c9f1427397524bd413953e3903a1d949ef427384e62d2a9f0c5cd0eb21f448929098a7bf0fec3ed533f8ba24acc9b24ba984e62b645d4933f16954d8e2f49362a3d317a48f44fb587ae4f4a7c6c5e907f6206c3ed4e7f9cfe3ed41168f8ca7bb17a41fd881b21854f6e33c81faa70717a49c153d9884a4f5e3c286090fe94f5608991a0a7430fcc9d045938b8a4bf42c953d384b609f29e8c6f509d92ea61398ba916954f3629588f2a76708341ae5271902a35f638b93b297532b641398d7d175217749b08b6297532b645d48b0722c6144c30087bb0bba0654291882716b2188c96284bd0b5a2d749388b610ffe1b742e8859312a6256c47988e10a56135c5ad844b277f044c2b0527187f642bc0d590c301662d6c36a9270a76710943fb539b8bba423a9c9c9670fd54e0e08891e8a3df207431351e987f6419a274c3fb215e13a4126508d81ae1c2c1544f25904e188a729c8e110d135f655f81c5169509ce9c1839b17522b649c18d7d04e620b41f482cd058a4f4c57886270e561cf407284e11ca62d8a139c2cd15e24f4c9c18ba915b235f413993bf167909ce190938317522b646be8273211a3c9412d8b06a11b106c40c93ae9e4b07fc56c840f211a0a8c792888f10d62b645b191ef0c0206d2792cad917524e0c6be8b6327264eca791c89f11253c2e2ed939a84e72ea456c93831afa09cc783c41b276d09ce5d48ad927064f346be82cd058a20b41cd93b70c4e0ffc291872b0e6e1cf407280cb0f6617fc3b98b6327a61c2c06b8e531e4a3b1c83b8273185d394e06b870b1e463c2c11582311ca63c1c780804323d141de38590770fdd4f365d48ad9270635f416685dd20ce04140878e55073620ac96286271ce2148c0648015013a4c4e0b2818e9afb4c4c1f68b07059a06549e680b3215e069c85c811115e24f4c596840f04b607941ee8d7d16c22d6443e86dd04f14f3616693d120ce17a40ca93d3081e4f341f28b60a79b2bc40d3839b279a2cb441493af077a4c3c18b876b25214f369e9825b27994f46166819502222bc459693d307ba096c9e853d3858a2c6a9e8c39b279a0ffc9e7c82908714f360f2827710fa35f641493cd1ce22d8459e87b9258d22ce16981ff06ce35f445953cd87da17a4857882320ce02cc73893b501f2044459e86d527162cb29e5c6a104314f2605981a6a78f1d6417d53c58a7e03da9e1c39b2783207c21c531b90320fbc2ed931b0fb54efe20a93b6a77b0fbc4128e70a773105c9dc53bb81723bd29dcc3ed276f0e6c4158438a6eb0e6c9ba53b587de430a9d9c6030c02104c154888f111a21ac4b481b527521fbc09687fb0ee6188c9d8c5a50b1541b630084130eee41b29d7c3e9071e10e29d6c06f042d4eae05c827ca69b4d344ac53a9882618043f653a78c0a188a9d2c89705f14e8e20d880d08714e8608881a6a73f19d40fb52bd85524af4286539d87c64b0c3ac886112be4d929cdc8252185))) (q (q (ReplayFast.packedGroup 6 0x13041365419809612e29f0d06727c206b2911d0a324460f42a08c40508023042a02c049249d4ffe03788f6a7c3011c06453df87e64f0e0d69067008e45529d1c6690ca20084071539f88861114257536580e6255a9a9c1bd20e201b40714ce7925624f46735341809611ba8dfc60d084e358c0de90710f0a01b48df532d803a05828e2c4b9238a12ba995c45d09d90c0618083d08ff3183421387f8a653047c0d753118e3619426e3c5e31b8d4c3e1329262a5eb107c1e852d991063ed291fc049247d4b2e1f98e36a54f16d4276528182321592939c7730f61499e21192a6a49b19449109241842a0d623abc757119548863c0878b0ca122f613e84dd110b22f4442521d85aa4872907c3f320cd1c4638887150ca1436620590d8a3af1a1ca1d51b1832e4ffa8bfc6672499422600690889b6b1db46da4d8b8cee362a6c3c5e31b0d459e2f79096a2831a0490b4cc78cae5042332c665198d44de1f093e0a25f0fbc9e150e78a6e4efa86ac51726a543462f292f4a18b0fcc98750b187f24c4284ec2332501421602c9272868703cc1a14535888214d26d8c6011b61369e2068da69a8f0fd46a349438cf2250a2dec1d50b79409e01e92669e1717349a04e4987de4e8a331c03b0cc5391e1f293649c6f178c96c49298bb64ca2030c061125138a620c9184922b065c48a48c78332231a671c3ed03550cf633a833c860f0c1c6714cd78cee335a70fc051248138561f78f0a9c0717a49ef425184a242126fec0772139379e02891409bab10649f44dcf8c0e188a6e5c1ad27fa03226e3d067035a029c8664dbb823a06ba6dac2d5023e50626d8c4130fd51dbe1fa81190ede0c6a6d6c20d22cd369e2fc92ca9b3f181421087f49b1f1764291861e9b17119c2f390269b0f047c6c0c76d0ac535ee1fb932a9ae7205c8804d6b8f0e0d6a683c7171a0b203c06640339a0e34142df4009814a00cc0044d678c0e20b43124d638c1a109c3fa4d5f897a172c2d04d598b4616b46aac76d2659353e0a2841f06ad351e3b387d89a630fbc20c93c29a5741c41394d258f0a1eba68dc5e703591bfe37f824c9a2f109438b87f292971e0c4a54d15884e183406687f50e26252a689c42723ad343619182a299db010c124923c867b012414b81fa86770cf41d2833a99cf1b1c3864ce381e21d3266ec05921a1335e027922092a312ac4a84cd380ce03bc0bf8160999f070c0e58ac6998f0bd40f64b838016436a4a1c2472809081e897820690730c9c104475b89fe34c2334c01b226d16f60cb81990afb074c0e68b82894b071c5c3449d893a2a7407e8ab8893b040407f8a92878f196422c43b9893a13948724103809215f2041ce230e62020a074c0512479020e71181030106338c70f822d1b61020e71183c70cea088414883b9280a48f4028804d0052040c25280e919c6358c0418d248b73250c3ad408380aa387c6f38d471c52353c0b5808328350f1e0818ce3078e387a252c19b0b6616e40cc807306aa0d2485f858702c90f1e1198d868773040c25283c7077216f21e3ccd7078e339a252c103044248f439b84a50442002c87a80e90cd112962528ce719a608ac66b46698cd2331c41c8dc7046a3852663cdd5046a38da41cc5011a5608d468d466999ba331c2808cec895b20e48d844a5894a12b22decdcf046635ea1dcc235077112b66e7822d1b3d129611a82291b690f1e1188235199d0ee6673822f1b15040e08183b9033209cc39881dd00d250ac86a8d8e878305340c541039a1a0884a13810307810ee66868221284e040c1dc83c1878e1cc425243b99a1a16cc2d583b9088a128ca2286210082024c89e81771a8d0ee68f080691a1a0884a1383b90b7a16cc2d58669078212b431045bd833a066415880de87830f041188d2b1c06141471b43c18b7a16cc2d585b91a2a36121dcc3c10772040c39a84389a1b040c6e54c0f82fe02622bec675052e07da252cd8b044636d21e3c3c7046208ac6b943c79af6089c6cf4103844216cc2dc81991a1a060c08183c703ba23dca15858b094a15f484e8d8f04e515f60ee819b033a024c2be8027043a0e14a1944a58d2e0e3410e43c79a1a060c2d985b9078e303ca0e84a4981f040c1e384452846303a1e3c10321621cc46868221078e024c9cf4c0fa89e361a1e3cd0d030616cc2dc85890206066c0ce819904e6363ca0790e7289e4772081cd0d0332023c1398d0d0306023c032806900d6040c00581850b5616e47248d8f1b024c9c0518562820716cc2dc858907820f1c08187a106c2344c6dd8dfd0b6616f42d585b90332345c7238d31066615bc0d98c0e9a2f14146924d139a2635ac6af4d0d9b4e08840cd8199284e34346aa806702b60e1ca184d0d9b4e08842d985ab033a06646ac920f0e6e1cd439187312862189486282c5289645fc04c80df1b5a01046868d169ab3369c032806900d6019c6898d591abe089c6b381031ad714146b5544b844216cc2dc8d67044e50d46ac50c58442066c0cc815d1ace089c6ac91e11ad643146af944d042e0ac4a25544da3c235ac6af944d2396512aa26cd5f1ad606740cc821501be512e2828d12a84f010c91e4da79b4e509c39b85b30b561882a13c041284e44f2889d1131525509e0b48d46a27b06640cb913c9b4f088404c8941289601ac034944d0e623606a138dad1a2e) (ReplayFast.packedGroup 6 0xe0c18382c1058e1b32175c87f106a0bac13c45958b2a1f3a37fc3f90dfd50861fc9420aaeb0fe41e85573803e006406f550787560b44a8382a2aae3007400b80e2aadf0da419c556d90264ba2ab5c2dd06b14e5616982f8867f10349ca833eaad315842b1876908d5559e3ac85cd01fe42b2ab2c36905ed543e2fc950eaac71e343d952cf8bc24b3aaa5c3ab05a2552aab0c1371175557e16d835aaabb1bd43eb555b8eee244a9d2d3a511691bee2f286faaab31d943d755578e060aea37dc6fb2aab1d8c3eb55538d2a1942aa8c7732a9f0ed41ad554d8eca1ed2914c7650fad343620f8d0c85cb0bbc172922904ed45261ee9148a9332234a4c46d1901e52aa15bc2b70da1452642b885d1162220c8a4554b86b207f4152514987560b8c13b48bb881a1ddc8a48da68f9722ec4af87caa3a7205ca394e85a7de05147428d4e855b19bc0fc42ab855a474a153c2ab074e0a9aaa4c78d029a469492e858ca44714849115547a19216d488153c782024f1aaa2c7690f69550e2ea810126b555063b9858aaa7f04f416f553d8466400a924c051249154ee42d889705ed54e603280e2aa6f0c1c1e85535801e005c04c55338ed21942a98c3671f8d54be0249256aa5b128c2c452d587ea4b52a95c049008e0c5aa71c3f529c610e2a94c80928e54f061fa83912781549e1eb8278a6231c6498854afaa4652bc06455258636013418c5523802a002c06451cd807e4732a90c5df09ea16d42b3551f87e6546aa8ed50100860c5aa8dc11125224e8226dc4db256e4d7aa8cc06b01393a461158e90aa2f099c05e91d4a8db1dcca3655158cde19ac18e55138a6e432622e90c8a9c31ad4a705171a2e21f2aa80c3172a0207daa88d17104fd543e3bb87ee8ec30b543b58761249944c63e19130aa1b14dc2ef845d0abd053e0a9814f004d50a61fa8767285125162ef8944aa17109ca2b55098016038aa71d4e31c051b4605686d0825717a40cb936302561b2c06643a18bce0fcc1d0550783fa0d5aa11d2cb07e6065c2f39231122a4224a11920ea953107ca5455058bf2540e3bb8da70a5604dc99e54f58eda178ca7a5291aa024a4418b54858eaa52129c3c421270d540618b8679063553fe1f9811b063a01240d354fd897a4af2a7dc8dd10ea13642ce854aa9f30f9413e91710fa14bd616a92f4a9ef03e48f454f5823e41ba1d8c86b076153ce18c8675286541de2fe90768d9b1b341e853498bca1bd43ef41ef822a07ba101c20304024d220adc06d02b50cde2048961113e0cdc45854f184b609daa77c813295553b6286859d0ae953ae20d8817275d52fe36087b4a04f133c8134e8b883241c2686c60b02ae0702434c86510d220d44468d0c9d0b52fc1ad4e759d0a39d41188e8aa9d31c4c3f954e78b6e16a42b054e5910609daa71c31123d1538635087aca5bf17f496f54df8bd242bc14a87dea9bb227449754db82924d2a095c7bd1ac6033430686990255536620c8438852f0a5c18c54d7802a085aa6ac5af017602c2a69c6b50f650b6629e877f0ec20b62a68c5a9241d3a962448ea4a99f0b541ab54cd889a4072a65c1bd00da41c2a64c3f1023602fc0d354c792a653164b08da6a98745640dc429d86460a72a60c03f0135527ea4f8e909bb7376c71f82311b3952fe350806f043552f64b28da6a97701948ac5247860a0f4214ec40906520a7492351bd80ca46f2a5ccfc71d2208bc7c854b7a0ea1fbaa5ac1ff06de3a12a59c06702c152c620d8438a63f4c7c9e587f2a95f003c0b054ad80d20872a55c7871ac552a63c6815706b5529e09681bca653178c99454a5917e258497054a38016085aa50d3cb216e085c039858ca93f3a0c1138ec2a91f0b54a3790950f82523aa4ec1370eee0cea4abc60d084e255aa4dc2d701de0c5a843c60d019a358c0de90710e061dcc09680cf210d526606782a8a92f0f6c3e654958ece3e322cdc59b0fd5524e1fa87e990364db219bc3370fd1524618b828f034d523e16a9095083a1f0c926548d828e062aa45c70b054952263b681190639521e40d86f71a8d3456066870f1a2904ae84d812a83df07bc18e548583c60c62a41c6fb0fbd52061df8298a8ff1c0c3b987f8a5c317f49705459884e1834a2c547d80ca01b40c4547b8d8a1ed2a3cc14b08f21632a3bc5a50b6a13d2a3ac11905ae5192a15c1e1285551ce38b80cca8e304b41ad53338b464ccaa2ec25b28b909963e1826507a151be1f881f10ed60c62a36c6c10f61473e0a191cea8d7078c3aa831ca8d3019404e5205884e033c9025467901e1562a32c13d2645518e0c894618316019c04e545f8a6e3172a2ec2d111610cde1d5829f066d424e0cd82d7212550ee06e943a9efb3f6c7be83271ff50e8608d83a0a8b7078c18b5459a742515e83880a726a551561f886f303e20a62a29c073043551463069080a89f02b49a9544d8216046c013544b8bbe4caa911c45d09e1471670f856499cf339c8a051af8a9246ba8dfc4c126a5255e4ab806f2409117e6b18787237d0f2e22f91c4878b0f141db83cb244551161e283b7063150ee06d802685b30b643a944ad895a198aa19c319063650c602681f6a1f31e1487c542b85ae009aa13c76b0f594a9e2ef845d254e157a71bc5e707e638dc48a9067118e4224a11c10b004d50768e2800b008a431c25b541b897e)) (q (ReplayFast.packedGroup 6 0x13f482d56578e7a410ab2ac4f30b6a3552b29c7a10f3a3ffab28c0650135593e35e869309e64b9c87184bf0efe19a2b26c28f1c3d50161479404a26b46dc2bd468f8d1e44d27a1c2f51e855906b208ebcac9740d48d989271f060c9c7f255a787da569ab24c6032619591e2eb855f0b5a187a8d1d533234559162ef855e9ff73ea482582f11ff5590e6fe878d124d3f8e7f287c71fc559067d9822f1ffd58fe2eb855f0b5a188ab1ec3ef0fb158ee41287daac7317740d756378bae41bab1ac39b105252faab0c2d32ac14c0e16a837f260558ce40f93b48fbf1d9c3ef56018dea20243eb55fb8b92170c56196012bf658c637a95feac5f0fbc411936cac5b0d942184425884a1fcab15c1e51f5158a634a847aac4f206c3eb55ff90363e62374c6e924c54d367858759269906d620981b4a51b086410b86372519537e1fc94dea77f178c9df5089832e4222ad2c3d92bfd48a61fc95a48727102c91441ef872607bab12c3ed29b151960849464a5c310449704db587e636d2332c5d71b9d00e601c8664a9a300bc7d452a5845a4a92439c06310e54bbe20492eea6a30f749a8514b881a452a972c41325c948ae036922a8603065c18694d1060131b62068c6c8afb57c42be96239d3a124c75a562187ca1f328e2c1190eda4714a4455ff87c657faa44c397291147460ee91d0a4a3041c9284c278be617d42f78c26ac3f19dc237561d8be617d4572561ba6be2c12b0cc42907a1585e00a800b018958563518650ac27012c2354f8b89d63e2ab08c3550b0d09ae13586d2abe757c474e95f31d69583e31b8480ac1b16d42d385628fbf0fd43ef560b877a41c2b04c3bd07660c62b03c01d001e0322b02c97703aa2692b01c5e90fbd02b605683d0ac03171c2e48ac8abff0f9c632532987e64ca2667c611199d57f61a384f2abf717242e28ac0abf307444be55f7892e403a97ac19925e95136a269066abe357c480b848b205d57d6af88e9d2be7122475355f18922125c8044c998b8a170c64c52518a7e4942af7c5c50b862d92af6c1d316995736ae68ace863b439423388330cee0c72af5c5e9215e029c6e5466b8cd619bc18c55e98be6164aaeed5dd08d1579e336846cabcb171c2e18c9ca17b42f43e64bf58b9217142e18bf4999f333c54a95e383a22ac2667cccf038e2a4aaf0cae503962abaaefca9703962b32aeec3f30236012c0d355db8dde1bd4237542b87e650ac18d831903b65132aecc5e709d9575e10f8586a81b11ac0088650a6831b7412d94f8a4a30b5c92852138c6e50325fbc5c70b9217145fb4fc38b8e17145b54bc19696074c55f4b8f95de074c559457da04a40f42488eaa894b15f4252857d171e07445e0457d83aa15f2252c1cb09493e5633984669f1719cc9a04e9587b20f5c1ed8bd29cfb01ac021809c8613010ca34430186120c0273bc7bf05aa484a73ace7d1d2a39dc11382331ce93a5673e8235045639d273bce77045a3e1273ece7d1d2a088c1178e749d2b3f0c1128e949cfb3e547c582291cf95756aea95d7044e08cc74455d79cf608b47c455d59f563ad41128fdca7f74fec55e81d11541574e0a38588a99f01b403794cea02340440e981cd15615616ac28560aba32bbc0e68accab9b4d7c571530988124c22658c5c70b8a170c65855cbab9a572aae7c5a501ed57360e581d515ad572e54a81cd154157261eb83db1621571e2f78570a65b0054996533f8dba0f9499f5533802e002c09452298bf604e40da475f8ebe54ca7ccc5e124513e5e7cb87e31f3130a620384051851571643f8278ab87096c15255c19c3e4e248bb84f0ab7f432c0c855bda1521f3aaddc2d32af156e60a4821306b956de8bb8efd034d220644082f6a1cf178c87355a78bc606b2a58c3ed296155ceab995a70ca156d6036815c82b719d40fd40f381e60f4206fc0df02b5454615b9150a1d3178c2b0412b884e065c3df83fb214604aa1a8c0bf021e069a079c35101e50d366b183ed29b2109c30681bd069a532c90380cd032e1efc07983d1056e464c0d393d721d156ce0ff82a726020ceaad8c2d3254154260069508ab5f060c0de55ad801a002c07055abaa6a52caad4c0430131037e00e801701bd569e334802101bd569637e950f8ec61f62079c0f30ea31d4416f5147881a1ddca87914726114b061ef92c0ab470e740c75401a3d20414a0093eea583173c960536983ca4da2ad0c3dd05a64a4a9b4c3dd26d1567e06793eea94b529421855898bce043cac44925924a369a848c3db06ca3c2c8489118a5ef3c2c29592f6ab3b4c041535075a0ea0a9aacdc76d2605566609c88baab2f052c032818ea29300fc0c342e58326452417281a29b77178c1fb80bf1b75565620c9314aa431034a8747cb8c16462a171d2b5271245dc6f38efd2a4109c61ee827105e20b8c3e55593a56a4e243ec5591816642baac7c017024d563615893eeab170f5417d5589818206a26d6c2db1b5950069fe943a929b05140c5459ba802253219bc9610f76166c19b558787b61f3aac2c04b22a955fe3bf957eab071dfc3c486e6ab03548ca60557f8f121bc2890c69f224155f6295844d0a9546fe2d791beaaf703fc84c557984b60f7441a557787c21f426d6c38b1b591b361b482fa8c1f183c2df4383a3d24ff409342c7a6c6380c1fd87bd032e1064a6c90af23d2) (q (ReplayFast.packedGroup 6 0x18ac89082e10d36131c2a183791b4637046de92790dc236fc49d87430b710ee66f58fa70d36389c7d3867f0d56439426380031c3e09bc49689370dc2000c1dc80e91c310ee61dc8e2488fb1d5c23884850caa11f46f187371bdd11f6001924924ee1db423e47578dbe125c2428ce5000639f236fce210d07076c337808888eb015c0b984748ca712e486d462d8062486a315c7c30f821114b0a4247926e1d5c36f4003846e091c00144eb8912198a23ec6550cae390c70e83b91c190cae3e187bf2075000e00186c31c4102263e187c1088a554a001c003011105e6263816d80920a3c8aa411f82f6418a001c0031bd6088424b8659023e0d7c49992971b65047e1108dcd1b660164016c17b08e900ae3e185bb079e16c42d48df51bc2111489040039b9a05b40448179000600b407782211b66047c01583158cae38aa015c02b09224a5c831893302ce0d7c439927b00da34a20bcc02d0aba0caa08fc11f1f4e1ef432a86571a22390c14784eb2425047e6e686a702da02240168db30922000c3da82c91bce03bc238867b00a21a9c12482210b7616a439a873f096e49dc2358119023e13ccb0b8872805b05e4248805b04420c540168d48865711c433d80510d4e092423792770a4212da0bcc1791a910c568c1862a84971cfc3da416d849233947d382210f7a05b41258dab1c12016414892130e6e13ac6fc8d010932480a125c16d0d4e19ec22187c30b760f3c2d885a903b6448471287350f6505b61108dcd1c023e9c2d8867b03b6110c2d487c30b760f3c89086550cfe38b46d989352271000e0018dcc810f135422c400384960924110800301120c546db8d6900b21a3489c817310f20d7c1958ded0062021c24288f112c60b840b682c927b607ec71d8637252a21ea0b6c00b009a352c23e816c8657092c6db81730592379c1708962862b000c18a868301120884164832b0c561aac24c8497092218b432a8379065244e443b89110ef21f8c3298de30e7e37da329cde705c2258c0b98d6486f336bc6d28dab077236e2195c92b126224cc07388af06be44e46ad8057065605cc1bc847505c2379c6d2431580061a0c04487730496088416486531ab636f402b81730e561ca43918daf1b72126432a86ad0f5a24cc18a835f1a8200b4043465380b2211c24b84911c0237ac713869b1f4d02261248ce48007092c1248221000633946d980890d3e38b223ac49724f9022622287c30f82076c7d386510ca60224710805910723592044ce21092e37aa001c24b07920f0c1ab8249044202247d3920d1cda11d40018ce919aa480466c400388ea000c6b644758f821efc6b48d6f1ac235747be87950ad611d4891942e80070c9c0b9800312460c2c70340038f821efc43b887910a20d7c00180870ad600c43ca8df49adb36dc6ad8dab1b4a05cc32c929c811336cc124824b044235b434c8e3d19e635bc7078491061605cc0444d6d849239b46b683271ac935b670082210cfe46ec073892b10f20d7c43b88af0c6e092c1248d6d059248cc12482210c5633a40b98379010e0b8401481fa9adb33346b48d6d092243c2919ce2109223392906cce51c02122c6f551eb9bd6124c709505d835a416e8088ae116a60714563504ba09612342498de0a09737e42448de2a08738042448deaa0771a6c38e503982fe456a7d3c7c30f82076c221867b0ca13df634286871b553de6712940f1c2523c67038ded091633a228ec4cf0cbe23c428e4f6187de58ea120c069048202727abc6772c6d3c5699693528247048c9d781289dcf20049a34b9390520e449064a1987da069a4a8c305255122b61869176840f1a1c10348ab837a09ca3ccc3f50bb64d3a392c607083206f232ed5d115f1160e187952e8ad3019c020856880a7014c81a40098d8600220f4c58325cd063645591688013121435e87990d261e740048013001600440f4804f008a0634b21821b043a22b4910872f0e4a09a493186d32c1a43da0c6c79d2ca600240f4804f008a1e84028800b0d26127c39e865d090a22b423891b3090206343c6964b172522b675e9035091e410a32ecebd02f23d8224fd4b90452088c74141e98012002c34984850f3a1cf486d81e9206900263ce8009093e1cf475e901d092a410a24fc79d0f321af4b2980090cba1214236846b0bbe3af482e9035093e46cc7f28f83045205cc1938731115a144cb27964d1f6600bc95548ad8d7a11b423585df2ca61e843cc879d0e7a1cc4816904b2c9e46cc24f964d1efa3f6ca688fa904524aaa32ecebd091e595a029cebd09164072004c79d0012014c39e81e9a03a121c82140538f3a40d4349848508fd0026242905b03d21af4235846d2ca61e643ce923923d648cc05094691faa3c5481d8ee700a6019c0b38f79064e00241288951006a088c9554009aca60c9c0ec879d1dce177c35e87990df200241118951055a1cf4b2a400982ce40ec00481f912a200d4955400982ce150c17083f102324c0c7ab8a1901d600220f4d05b0f3a07a4b26895083d3121482d8fa70d7a11ac27596530f321e74b2c826f247247ac91980a11faa40ec81c806702ce19741788f7903d20c9c4565659890a416c7d386bd08da594c3cc879d2472028481d91c505e22baa7d3d6530f3a59624a8c9511f4d596691c91eb1faa088cb268fa6a0b71e7439e90430e4e) (ReplayFast.packedGroup 6 0x16c00185b1078613f427f8df11a3e435c6d2822b045a370c66c8043128256bca2140a38e3a37c202dc06100b624443e187bd0146114c6f740a380c2016c6f18911031a000c3de80a31896310c36e84d3185e0a3c67f40a381461a3a08fc4fd1be1028e337818d0006076c127405b80c224440c680030f861f040ed811f00b619bc22a84cf0146310a22ac0611c25016e08f805b007603e40308911031a000c2d485b708aa19e42b384eb0d0a15248d78e1c8a93486c85990a489d7385c71d84cf0a92313a22ac11f00b600ec030891108e20634001923f08aa385c26784af1885115632f86850d5a24b4860921b006e340a08fc06112221f0c3de811f1c32114e33a8452849f1f0c3e08454823f063400181db023e19e412787c30f82388422ac6b50d822874328424f800616ec2d885a90b6e471c71281030065047e02d80f929ce0184238818d0006047c35384af188a1524715411f80b603e4a738061122206340018455023e15246228a231c4a000c3e187c103b6040c33a824f1a11115607c8003077616a405984d1035e313c5e48549020203f471d8c39172e0e5c345445385221c0202dc0030b5216dc6a492890abe016a08fc0031c86040c688405b80c2016c70940a3943e093a043c6c1095d00de01b808680b7352427584cf09a2016c001866f247e342c38f84fd1a1d016e26884cf00060634051868f188a114c22a8569023e3424662805b24ea50ba08fc0030206374c71a811f19d515a6001818d0b620f0c2b488aa8d1f018423884ae82c70a3c0b140a380064a240308471031a1ef4478830d0cea390c051892309651a2e6eb8003143e1f0c3e083c30792076c33786510d2e1a4c1ac8dbf1c9a0ca461e44eb800601844888a1f031a310c23887c30f82076c257866f049d11d600184cf09a235340818cf686ab1b049cf43218cf24a2418794e70ee1027e001892280c71cfc3d540618e7a06340018061013e1a2c4828deb1b9a38b40318235045633946d986a123c2472c71385051a51018e6e68e2d197e195c34287550f6e47fc496892b12664304073894f06be13ac23a8d4919ca018c6d983550f6a144c3de87bf104e24d42d883c30a4a20a40de865c80c7018c18582090d1e3594190856b19a524d63fd8c4b189a31242e385f30c32246c4b08ee710523102482c73d1c411a2e39e8e210d1619646f5468b8d1624b4860893488eb1a14018919d08ea505c22c852b0bee12f42e58904926b06340018deb1c5619e49448d49007611641bcc0030b7616c42d485b70e6e0de2345c68511a9027e030873d08e2388471686850f3638ac6f58e21031a24d4345809f1a9233940c680030b521ef42db9289061a3bf42af8e2b014608b46d982bf233d028e6258c450eb230da04fcdeb031a000c2d485b70086028c2af8e2b0d16352404f830d030a563a345c6590d1524d66f58e210cb2063400185a90b6e12d4051855f1c56248c3458d489247010c18681852a6a049a030c73d08e224d40308e21124612d246ac18d0d511a2e4678662869316c41e188aa80c31a2c39e818d1c4237ac32c83491aca235403043499bd61cf47108935124633940188659031a000c1a4893b08b21cdc39590c11c4a389c4969140869316c423887730b6e161c34587bf23523134623892b0eee039c8b48c3b069236ca49dc0030b7616c42d485b7045a36cc94587370c6e0de6712923f06f124d63b9873d0e7e1eca498c7751195140e28188f29247010c6f586590d1606342d485b70146157c71586a9125a24ac860894f09d601846a48d65061a40e2478c04d24d5047e11a8031023d22be114913886f31354019424f8d7219420c6c18d090a093c8728379115e23c4247848b1bc523c666f848719b122be39e88ae86f30634242824f21ca0de44578cdb1bc2125439e8df8849f22bc4918fa70d261a5c001924905c2121493b818d11e2093c7168ce51b9a36cc0bd8962924722bc48880030b7616a439b940509e9244600185bb0b5213bc08184ec91e316a42db8d80915f22bc0c683792466381a457c379031a33942488e008ef3333ca1b8aaa8b73572c5558b5303922b821dcd3fb15562d4c0e78ac6855b44a466f84911bf106361bc80030086063415692490772410c70343b986f2000c0c6924900860ab40fc867503e60f0c3bc80650b62019c0e085bb0b520a3c27a83b9091238d46968d691a12135492243b9a08637b20c6c77900ca0de4242818d077221ec2dc8727115e121c69185051c3522be68f85051be121ee07490e48b73412c2dc43b9831a0de41dc866f0cf6412c70343b986f233b40c68043090a000c2dd85a903ee0a3c27990e5077121ce69085011c1520e627e8d32831b121400180a106f2063441c88478e7a381a41cc77900ce0de46b080691b56000c1e183c9108e0d8c115832706ae2bb20c6c77902ce0b8403380691072211c6d98d65064e08ac0c6484786f212142d485b72086373493b80a3287920e63bc80650e7a1cac69685051c711de60218485000602723abce070b7337b42438e1688fb3804710848d1ef10ee66f58e01090e384a1bcc48500060de473e8ce481d3000c2dd85a901d2593427943798dbe1d5c242849908fa0ee411a822d06f246346d24379888a11c400187c30b760f3c2d885a903b6014470f867b24923e9c872927704de))))) (q (q (q (ReplayFast.packedGroup 6 0x16c42d48621006e000c00292492c9a144c0749283265221ec7d383bb0b620f0c1e4802d096e566c877878b0f1256a4ad5806503821de201bc0050a2603a49418003249219ec22187c30b760f3c2d885a903b600da01dc513000a3e9c00192490cf6110c3e185bb079e16c42d481db00f221ec07486b7250612dc01bc02d224243ba016c0050cf6014400185a90b6e50fa015ce0709fa38e2002c02b0a26001403c80370d0600b425c918c805b00ec01b8683000a01e40158513122206340168ded1b6e00c432f84cf03b2016422c88c911a2212404282291ba20c8471d80a31c72027c344805a81471ef43948b6b0f8e38fa04fcd2d0a0238e202dcded0cbe10ec289807100b638e4363882f0e8638f434f865280b70ad4195402d8076001401585131222063400187c30f7e195402d8da5045a475c016892b0536039c04f84d319fe48fc0b686371a3e4214051409f806e1a0c00280790056144c488818d000612e4621405b805600ec002818d0c5a430449691d71b6500ee1808e24806f00ac289891100b600dc2298e08806f016c6f080371c0e00ac289800500f212cc488818d00061f0c3df84cf0c5a310c860822d125a36ac15991411c1500de002805b1bc200c40158513122206340ed866f006e382432f84cf08b2233444e809f04de1b8401d8e0a813f016c6f0802b006e382426780050062063432f84591192039c337843b00061f0c3e081db1cae493c00986510d261a5c1278e0f1b563834457830f1b8900ee3e187c10d220c24328403780b61a0c6f0866f0056144c488818d00061f0c3e087bf03b6040c38f8d010e5a382c2688e110612194434986b71952383a002c00500b61a0c66d825104de3784337802b0a2624440c6800308a648fc7048d010cbe133c01b88cd113a1b843938e0a800b016c700802b0a262444002809f0076114c675403b8472091c18081791a16076c3e087c3088a390434d86510cf2390c32c806b008600ac2898911031a000c87a8163051e36e40f980cb00760b84088811f08e905e611c8247060219640159189218224b4035818d0d521a1c0bc8db8860300ac289851c848f11143e187c103b637bc6f886750d36194211cc02b0a26244411c84531bdd08e60c6868100561964354892d218246240358043088a144c488800303b6114c1dd85a91a16091c2808d2e813f001401585131222114c71a4005800a33947108deb013e01ac0bcc1db0c5619e400189270d46431c8e480030b6216dc11c9434813f389c01584cf0caa36cc01dc1db0f821f0c222869b0ca219e4343803b06c6457201dc02b031a00ec467910e8077063401d88cf031a115c2a18dcd013e3522002c02b031a00146748cd90d020c04662817923110c060158513122205b42808cc8848f029c8a18099004e041483340059bd60c0433c8e210056133c3408655031a38ac002845702f343040bc4005899e10ec34086550d8e06348a0892d2182091c002921a86033884021800303ee0a3c021800303ee09bc32a802b031a0c0467f84d32282537437043018086000c0fb826f0d021954015818d099e1b8449b8179925a485a015c02b1c26016c0bc8846849f19fc34886930d2e382c7078dab0d8e1d0c0ec882e82f300ac36f406380ce303a016c22d00b2081a015c02b1c261cac713402b9c26018c016824f0d020c04672817921820c34180865500b606340ed8dcd046a1ab449580e706f237cc33c862b005622bc6d24379831a00c41e38e2b0cf20de2186ce1300c61d54353824a82f31a0432a818d2421018e016824f0d020c0432a818d00060c34496892b2182039c190845500c6336467880370cc633140bc8cca80c70c8486083010caa06340018063210a36946df80370cc633f46a08179851e22b2031c3010e0643040bc83210caa063400184ad09d608b40318cdc89d7369468c803700e2456467e41798caa06341e683c305360aec66e8da5006e00c467e8179078d12b632a8dbf095a0a6c66e432180061f043de8320895b37cc69a803700e2456468840638f7a1efc031879f1c661f1c3858c5480c71d543538062861b0c0432a88d4805b093c34083010caa016c0c68de119b600b4467818d000600dc680828f0b0645dc706830d0cc63512016c0310d0219540c68dc5046a46a4496893321820d7c01b83c71a02131c0b68d2100aa00b2127c05b1c02000c1274455800616c42db86a3124e01dc11c834b28250c0639b8e24849f128c73e411f8cb2198c25690c10c62484202dc05b08a901862828d2280b7093c393811f049e016c030891108e2000c3e187bf0566152427f830102da33f411684eb19890c0600183cd0786346467a822b051e34748bb8301019515266848049051e455427f8d2c823f388408f818d0a910ace159869d0e3914764888452849f047c0308911031a000c3e187bd03b613f41278e41020619d43808d0f09a2147471c85498d0a485228ec7c106121ad437343098d82298a127c4fd023e063432f84cf049e33bc0188459218224b41848031031a1cec72586170a390c2671c8685242d093e27e85bb0b6216a42db83090eb6093c71c430980061f0c3e081db0cde094427f8d33057e4e8c35b8308849f1a9c0308471000613aa08fc0611bc6047c12787271bd9114e3e187bd08a513ae0218065095e0272127c0611bc6) (ReplayFast.packedGroup 6 0x1864840891b298a267a31ec63d0dce19144db80130fb203840b68449137a14ac22285c3139e1c74785934d12a603e44b08ee71b4e1dcc4cf841f071a42040a285a306b60ed483347018dce0384918871e8dcf004c1e389c311aa25f2347c8f911bd198e8f480f90c9b153c324c7551f19191633180e08a0717e43dd852b0b86186448d896112021fac3f385710752140a31ec0131349038607080132c090d561fc86f72209047e4b092e0806318143f8401b882a006a009c2cb0026047c1e389c32bf225da012c7fd26bd008640f8d4680370df493040138c8a047c009801b06aa148404d85e700620fb431e80250042192416282cd23a207dc4c38e750722049c83346498e7a0d52322c829078e270c018811f00260084064889d07da00940098475024e2862018c829006109b6a4f822504663faa018c5e31272065c018909b023e0f1c4e1864900360084162826d113a0fb40cb84190c165894a61834386860f420b1c23504623a0a08fc2cd0c8a006c08f81630436563410e4163823e058c1c28d4f076a093e4148e7082c7047c6ea81630c8a19343ca839b049e26ac276c8290d821eca229c8292c49111e0c284b4823f058c1e389c311921a3c223811f078e270c464868f19c627244c6863d0c9a1dc400982cd03ee261c4db899903ca1d644148fbc888f004c01086e6888b17cc2f78a8a8887106c3f9435586aa1cb20b1c3c7115d047e4e787fd1391021e75982251fb500c61e389c3088a110c1278031023e021c32487bd0c7a1c044788a2b14da298c36e8e18823f0f1c4e18031049e16a4221844709da047c3df8a710f7a114c53685c70daa28ac1f287cf12a6258497082c51469047e39881628063047c41484450062093c3de87bf078e270c49a8453124524d639e801b00265054166809907760f0c98a49239a7238442828e4a922316c41e18d2a823f192431e86450c9a0084162811e91a3209c312465f8b9a14ac07f934c806300c4070c3c7138500c638180e100622344488865f0be626c438e89a50b8a101c22a87ec923f52541c148f18a2e23c2488c0310e3d23c628c8a6291a303844e7465f81c2197a38ec9a51002273a018c72b0061114e53687fd14e100c60708453006223c432fc6490c8a0ace162871c80631cac39480e112221c8c22184f1098e192431e8445202a4124816865f0e4e411c4688685006242d411082b3247e50e47ed4031806200f47598fa9049248fa488c4470886144c39195d909e2004c01080c512fa0b2c46a4905ab7a4ea2478c8f11522200c53048f190021ff452e416d82da22ba46ac1d3134923462228443202a40b42449046919f408c75147d98fb22692466c81f25d123264be81c7130522be07089c2915b0e2c9d9489d9306072c4bb44598836116243dc4911d351166409937481c3038422c87d89093238448f484788e6141a41cc0b321a920be40194968fb307344c1475b884e4f5a345c73d1ce918ae37a936288b3008431540e1934a0b34070801b00260264127868b1355038640b87e1073611640e3898301c2481a396c24f13551c7e28b89b08d1f58bc2f483fb0d1d1b9e91880c927411b863b3881f1c051b7e20f814524c11ab63b692808cc7044c331462b8c1a18aa354c6f727b9152637a93dc8893111422485488d2317a41fd936326da1a42351c3f90dee1f6234ec3f925fd114e2f284528d231bdc6e5468f8042372a345c6c128291a2627a873709dd1a0e411866f8dee4ed2333c3e9105211d2331c443089243a232cc3fb035d13fe1f484fe8ca7109c9f4463187ea0c6a316c2d5084235aa315cd070b07109c9a9456987c2427c78545498c16574a28ec5a3210113fe16a837d063513ae20a835689a717c4256c5170b2511d620c938e88b71cac066445992fa52c44e744578be63b9a22ad0fb0c31114e223844327a1038600d802101c248b4066416d832e17740b643c7904e189c127852513550de6311860704e50cae3b887b48643180c2c4430d88324a3a180c39d01390ad630382518bba188a127c443049e0c0412886c305690c0615a86c306420c0478d824f0e560c32190c24f0912110c1808f110e56141480d430d8a0a413a184c42327d10c0600d82b5004245ba12bc5a320cd093e222824f056a095c11e8fd084af111415a824f04ae094c7f94257888a110c80483011f46199c15a8221049e121400d80130136095c81784930d0e0c24812873f20690c260b3842f0d560dec4958f5101ce05fc1858f7686030ad4124824e856b004c00d8485013a093a128c251201e122481e4251891a121c80b424f849e094422184450e7a57c2128c445088657d475a873d049f1114221824f1d3a3a9c2438eaa849f1114221824f091e1254804424f888a110c807848b2049092e24b8ea4848f0fa45c942398baa4cc489d418d897a4cc20bcc8611abd05b63df86052135058e290939e823f19a40714103807e5062042c05509320212074c1832965028e39f8fb280b70fb46e340518766069a016c03d08b500162ed8f608007000c0168e128007028c0018005249201443b6805a81470144001800524921db493b405180060014028867b11e216a42db8563013f49dc02dc5212505014639e824a80771ddc82c403789fe20e2016c03b0a2600147d3887b005a12ac341869119b613f4677402d8a26)) (q (ReplayFast.packedGroup 6 0x48d470086a72466000c6c485bb0b6216a42db81eb239a00ca01bcdcd1c5600dc02cd18d208500de00980031b1208c432d81dd0f861f0433b91db0ca2352433f92368057055c35380011c66000c10281ed04b200ac01b8db31b9a01646728003079a16ec1dd85b10b520f242db84971b1238ac6f5867723b61ccc4a483171a92389414c803305de09d4616405980061a9c12c8ce500060f241dd8755063208142488d891c0200bc042926500b221bc8d980e706163592100c4e5230d03be8548db0805700ac0ab86a70002000c0f68259040a38cc4138829189231040e98bc701de30dc08881d5172903be009802b02ae1a9c000800303da09641028a1b077616c41e185a90792080461d835701de09cc69581ad2996454a100c00106ca3732015c1570d4e000400181ed04b21efc1028c4d0f7a312c71983bb07860f2418b8c3700561d543cb8359187610344138829189231042e38365267107b60ab80011c66000c2dd85b10b5216dc39a873f040e0b2410082090482097c86f84f303da509467d41ed8b5216ec719873f0e6a081c16182c9041200040ab820100ca090412f84f30b6e16c486f8729048a1a1c16682050f7a0f2432d91f1125a21c4310829f01361ac42b08ec904e62f040f68d4f195a32546388c89212232aa14fc0910771097e1dd85a9007e419c1a342458006368c6bb8db91b7a45044968871221a3504120c64506910826719800102ae081c488820180260b3416482c30e7e1cd41dd85b1078616a48f580450c420824838905b035a419c32291db0402026c0d5810508da20cc31f93e4841316a42d88621008a0eec1e18065041219140de915920b908262dd83bb0b52419cafe86b0840f38cc39f800102ae08141038af0840b000c10482051afd08260018231045635da103d1eb008a081c32291db013a080600185b10b6e01ac032858904024772103c04528c20282102c231044e368a100cdcd046202146d98e011aca05c494c41579c661cec71040859b9a0bc4715405987920f0c1ac8dcd1b660164716405d98b62f8c05c8c7e80b3088c61a402b800600ac6bf8d9505e634fa015cd5105e20bd46a140078d2e0914a5640019c661cfc71982ad00021e9418a40019c6600043cf8e2c80030ab4719802b0e520904000805d000e18f402c8157055a38cc015872904820004003868703b221c404288ca80b338cc015872904820ab4000805d00b2001c198868706c61ef43df8a6f14d610dc3578a5112560f6c21880e7117e047c66e41579c6600ac3948241055a000402e8059000e0cb4198868706c61edc3de87bf0e861dd43578caf189a24ac3d2839901ce330c7228c9719ba0a7c1ed911d08610216719802b0e520904156800100ba0164003832d06620d8c3db87bd0f7e02146578c4d086e325c1ed8431117e23044aa8157059231a20abc25d0db2165445840858d0e000c3db86af125624cc073835f19ba1c1c12f8e1b1b22330401781ed124202141ee92a4800f01740018d771b7a075c32d82010d0247c4003892d0f3e37040ab88cb0d8e081a0abc7430f4a36fa02ec003045a08cc6bb405980020ab41208e3300561ca4001805d1b2236f432d80590411017600082ad048238cc001820500b2055c02e879f1b2d08161568681000209040158e33000635dc6d7802f23e224b4499887106be021410080571ab6081467e81eb040f1cd46dc4205802600ac68c8e33086e09041dd85a9014e09cc5788b3d134e2d2c1c4814f2116011c8334201800635dc017868122bd055e340800300b246ec073892b198e01743d28d9480bb196c10440018026123415682411c6600ac394836300061edc66f8cd519de334465e843703b21a1c32d822723e213f4496892b19b6430443880e7127a017466480710dce02cc0538207000e000402f81ed124233341ee91b319e60804102829f0d920a6c8ab81570e6a12046758647204e48ac0258cd88d931edc3df8c8b19061f943838431119622fc3a388b084030f7400381d904020cc416986c912621c32364c6c90d8e4a4a103c00319a2089c34391f1125a21c437380710cb646e410346e78006334466281eb0e6a33aa246c24109190176150805d040d12362d883c321fe22aa156c6e71c4109063738e211c26123401b91eb1c02094c022951880c355e4460403799ca1264709402b9c661ca4373918d00561b9c8c6823b0482000c01b8fa91bf2386c38f823319be0ab4030471f8f7e3134385850518620ac469140378dce463411d8241006e1c7c00184fd1b224274677471f800616ec2d885a90f7e16dc66d8d851c1608cc626870b0a0230c41588d20806f0ab401b8872855b01a44a382b121a50906120918d20961d5a120d18d055a011412042ad855a385c674848f1c0d1c7634392348d6316a42db86b0805700ac70b4701830a419a373c7a91c651916020806702fe026a31ec92d252d112629b855e888b0f9c05c90aa878f079413d416d9e4e39740b48e6e81c3060c3d94013878e270c373864501c2004c0b687d9136e1c7422485c3088a26f42958701133218f44e483fb23d203e4396896512d621d447e854f0c321d549a4871e8e5b1b9c1fd85e901c205b422489bd139e369c4cf93ef0d524f7437a93c28e03004c3ec80e10dce05b422489bd0c8a11144db85c3139e1c7484787010b46) (ReplayFast.packedGroup 6 0x1e524d2c979134a0d8c4e281c50ffe17541ec897f25e6266c4dc8da712ca25543e68755104e1eba4d2c9c512f228740e289a5143f4bcc4bf49a58856269450e839713961ffc323864f0f2a26e44cd8777104e401250ec979039e25ca50dc60524e127ee4138d8e93db10044f3c3650ad1278e4b981d5137d27861699566905f171c41749c9833227224ecc12d0ae5275e2f2960093a3180c30f47ed8be61fb24e4c7bf084e428a32cc5e90cb1270e2e387fd2c4125de38580d720d9217e4b292e0890f217c96141218a424caa029c41907de428a011c63f0022008c327897700a626940908771024e270c8ba82cd090e27444e4899493a32694008802300a6048409392cd12ee20ac31f864f0ee2270c8ba82cd090e2a0451f8a2114ca27ec03f80fb1cd239ac3e38e67139f1cdc31349c981fe2724732807f130927260ee81db14d2286c3ac89c91cd1121e31f801108da008c093864f0ee207740ed89d913da279c4f089d70eb2121c4f1844d1d423f341128fa0890f278432380190bb2148c8fa90db090e04044e849c99e6e089479f49c38022006404c882b002200641cc947b013505de0bb8e5a82f705ec74981771cc905ee0bd81751e8926c64d8816f02ea3caa4d8ce6502d239ca090d17500a6008c4d2882b259216b431385d70c96191c31f80110c9e26c409085610a461ac24dec17b02de3dba4d8c9a51056189c0ef92c90b6616c40f083ed07a24ddc32385d726c2193c49b879508661cf43d949a5933e26944d081c9136126de36e9136936325fc4d5c827056926964cf89a1039e25e24cfc05312e5261e3038019003e477c0de842301c5258e39582ba8d1704b445d405380a61a2c4d082cd13091a2e008801904421a2c8ba809c8d17014c4d0914f073607740ed868a80a725dc02989c486031dd488c4053860225fc029848b8ffe272c245920680a70c044bf860712c618fc0088019104e45d431392bf134e0274236898700a5258e180897f0c0e25dc31f864f073a209c36192bf06550c06215830106c626544b18371130a25dc31f80110c9e007c41386c30c4e1ed429182c90ee203249ea4301933e10ac4b185dd104e191c00c92c51372431c313863f002200648ba8523134e11ac239805306023fd24cfc42b0ff61ffc4b18757139526662eb936089d707740f084ea931b20443ad49878c8e006429290da92fb1ddc49a448b8032007c68380e2890f121c2458f4f092a3d1a245c48b091e3d22243ce611cbe121c7314977903a176c4bb83fb12fa06b24a5c1950bfe252a4bec011003e4c849b680c892ef25dc4be8979038625ca4bbc97d12ee4ef44b14977903a176c9628dcf26c225dc1cd896312f9260e7b28fa292fb176c40e8dcf12fd25de32380110032008c32781650f2a062caac812892c726840e28978929f05348d2494b897a49ba4a3c81d260d250640e85db1b9d24f60cb87bd07f6428a49dc011003e031491780c8926f065c49b49398e6e3ea249bc41507da428a49ac2d32add24ce3c1877d041257fa498c6e312621fdc2d185af21860edc369493187660efc86185a70da524b61e492068687145c56d40c7802a002c06342878832181ca6587251c5206643de83ef1c2a209421c82870685248e35690e52911248616a934a92230b541bf831a91e34b243b848d58f72173445b459d89b216742a646e988464612134c2690dd1160e306858291971e0c38d84249193108c00948af90221d5a455c603113b2074311487383663c42437c02b26bd132626488f28fcf00ac78547c387da177495787c320cd1f9683894cb06591f6629f81510b1513f63dd84f909fa22dc4b287e68f871c943998e2885d70bacabb47c1872e062a3dbc6051032106c3fa47a98daa44123bac11f117d004e3039185002606f23b0c5dd25891d7e2ce85728eaf17749d3474b8126023c01345ab8fb6168c2d587f521460c523a3c78d029a1632399c0a7008e004a396d071076606b238fc64107020b54321863705e51c461fc94212452430c37581568e1b1e1c6cf470780e24372365c6cb0d36055a378c74b0aaa1dc202ac05524bd1b9e96795ff076a0ecc87e87f30e26082236cc78721e51b2629585ef0ae51b1e88492be8027004c839405b8026016a358c01328191abe009944c8d2f004ca154685802656fa33fc0130ebd053e009814e8cb7004c8e74651802655fa31ec0132b051656009940089cb004c3b0448d80264c42240c013284511f60098e368793004ca1d43c580260f121a4c0131a290cc6009948e865b004c6e343158026252a185c0131af50bce009924c855b004c388429f8026488212fc01327f1091600990ca8483004ca01420980264fd2103c0130de107b600990cc83d7004c89f415780261942013c013004d021686d86410989016630487850fe100f68458b4a806f14ac019c5cd269900be0228468805b48941ad82168057047c4a94001805a00cc01581570002000c1dd83c91b12373432d8231006e38048b6892d10e244346a491db063238ac0429265186e00bc11e8ce4805b00cc0158157000238cc6f5918d0006362401e8dcd0462196c3e087bd1c0245fc8b682e1010a24b4860802d0a861dc43388e2524361cfc7094037a31a00aa019c02b02ae016400081570056373401b80030cae3624118918d0d4e3804342923308fa))) (q (q (ReplayFast.packedGroup 6 0x4432d46478022194231ec0110c791656008859489270044249448d80221232240c011090111f6008847c879300441e4434980220d22198c01106610cb6008832c862b004418a42f380220bca156c01105590a7e008829e84bf004412f424580220912120c011048108260088208840f004410341ed802207b2185c011061518fe008893e82af00440ab40278022009a02fc05f233518861da87d30ea513ae5a68ac1038a2b6a08cc119099f04842da90c8893f1794aae448b8a4a189a222c7850ff110de208907c886717748bd43119cfe0c447f382251d7d0c4611982271d19021e0438fa884db0fec5c942059d46233c82384971d65078624f8fc71f36089474c41df84463faa0eed0031f8e089c7cd41db8dba45cc9af409987ca4d7c36e92f0810709b4a4f8f91045a3ee2029c60313f5008e2e392fd1e15007e2eb86070cca1cfc310401992b2257c44b88c526ad004602989c503ba00440f081db003e077c16282cd059626444c28989003225e40628083040a26540f280991336105427583591052008c3c389bf13961ff47698f9b0342127c0318f38840b077c41481df059626241f4808303c2076c18c8755003225e402989c5062e03e422289ad059a261416289910c96191c31f81dd0c9e10e420a841b0832266c4e5897f2ae607fc1028f091f8e06cc24f80631ed908163fe937b137d020e0ef82cb0022007c00c80c512f226241668985058a26440298433086a10dc04181e507222652041c9c50c7e193c0ed8205214606642d980831b3633e44bf87c70342071c6c98d3d137e0c44478420583ba30f40ff8387133500660ef82cb13120b344c282c51322014c4e2819707da29ac4e58019132a07941028433086e428c61c87fd004626fa102c1df059626241668985058a264400c899503ca0fb40ee8099133624dc20a820508721cec61d409983ba076c0ff83671f0900661f6898503ba004400c81db003e133c04c897307221a5c73a87a30d824ba44d3899b00fe52d20efc05303be264416182bf09162612267c3f3022224ec9d0448b930e27144d083db099e108c2458d0713961ac453686e90bba008c46893de8d63101c50e93e9133626e41b5892483bf2684029898703be122c26741df80a6261c4e281df0592262412d89a1099e1ac44d685e711a2278c918893c91a3181c29188d0927b100c1ed87b9132a008c4f18a1d073a266c1b282d3223222fc6e488b08d63133c4c4935f14a2254a267c4cf1341077e02989871342077c267c97f147e07244cf939b12e5077e02989a1130e26144e2829b059e030c4d683f7032e192c323863f03ba193c0f089b303be1cc439e86c1127a00043589193083e266c0ff8fed1fb6133c7e741df83be27241b1837106d631044ca92f5133527261ed8a63223126ce029898705360b3c1fb89c9138a030c4d685d103be00640ed873b231e26cc4cd841f298605144138a6c9367272c4c289871342100c4e283db06d6446499c88bf11821d544b08955104e26fc4f1845703561dcc4d987b11e160e5c4ca448b89162712531c8bf14a3258414d8019003e4b840719207139524f60ef81db07ee0a62029c053059a268400f8a51103626fc0e9869112f1014e49e801f00a619bc4bf8979038e298a49eca51127929962118a64927b26fc4d08a3f03a625e449e84230d520b3a638ce1f009a1592634c8011701316e493961086a7209c962434f903a486219ec0dd01b6009c0a78dac861f0d4c1a783d084af581c1c140df84ae06f2056c30f067901b603680ad01bd06de31b846a815b038c0db80ac8cc31e0416e835a8bc317843b2881b2bfe1bbc37187db0f560ed435a866102ad315635e95448b43174425e85a089b71b7426d40098f5e00243da4c4f8a46458a626c3fb2c05312e18792569893003c0058160988f20043fe8bb0988b03e40d149338e261562373c80f28ce0e343c3870f0e2619fc3d744e5900e24cc3b286e689270e0427241218bbe0482222c5d3088911d61f484748497124c1254c4386d25582427c681109d31060018dda93a3175c4e84931901224c24a7c38d129d018e02080628fb3182c3ec44498bae1122316c3810c5906d630081b4878b0efc1e2470d90221c32376c6ed261d30f60018d769877000c6c64c398006367261bc409210d09c613a827085cb0f8c172429d85420a72101c1d9040521a62048868874b0e94a83433788120cda61ac3a52a9511f6918847c85e710741794c31a65a52ba272c41d09c930be2fc914a985b065497246af87e61aba607c3e7278d0cc61c0833097c7104483b4bc7a59657725cbc3972b350f361c69562878b0f341e24349901e0d225cac76528bd2e4e40392ce95231d947c64a8b87f62a06404936c94e3106c40993d694df515c9ea4987934225e44c381d3137d29b64f189a094d7077c0f087bf08360f42534c1ff1e8129963de957494c729444df4a6186ca0b4cac5466f904658bc1f785e90cde4f8252ec7310e764d8a528c7990045014e0cc87bd00a528fe4bf89bf039a268251ace87044e3aa2515c38d2a91288e3fe8da69443203c6b14a1d83ba07841c68d4e930f261c50e49a5902a358a4c3c979144226940a38986934b25e44d28a21838a25fa50fc72b0c4d26964d28a1b084e181400f9352934b28744e589790c8e193c0e289a5143e) (ReplayFast.packedGroup 6 0x10ec21f89dc93e7154414389d3135210ec21f898d11b6277626b84d90dba02cc72a82cb13e5276e4d4843b087e29e45008e550cfe02cc50b84d9032a263446d493f850e274c4d480050eaa385436a85f902e610ec220843d087e152c47a88fb120226344708573032a135c0968725141d154614381730b9a172c2fc89a9087a10fc49f89f914f219fc1628551141e28dc47a80d70e16239c288493f935205cc2e6962f138d2436500937f149d0a1e3dd89d5135205cc49f89db13fe0a1c1f6890d0b96173453a936d1511243649f89a90cfe284c0ca8e55016627544e9843b088210fc48688e109b24dec53a49db8f76274c4d48173127e10f421f81930b9e17f429c88e90a0e1c2c1628a3a93ab20ac4d449d38a26453c4d449cb935205cc21d8441087a47d41f680f91ce2153447a8901131a15c40ca87771411006e4d4817313a62774080801b13b52686381877313952636220843f0f7617e44794173934226340b98a5f133229524d0c1731342273430292c89397110421e843f0bee141c9f58570935b110421e89ca934305cc542893b89c21cac8a7481990321d5a0b9c9a902e620ac49d86070cfe4afc4fe493b91b205cc143882b088210f449d8a1113e24b2c1f68ce3140e4ba44ea8a09026e10344be90bb0ae524ee41591751276453c28989ad0bba0fb4671937525d2268453349ad82e625ea49dc82b0c4e065446c8173050e1eec4bd8975136a148c5488135135e271c2e8899e91b324fc4dd4287927e17e430089ff0cfe284a0b9c93f135205cc2f685f9259229f20b9c1731352453c289882b050e45d449d8a67142223642ed912f277a268620b89ac91b30a1c4d4882b11b124ee415936711b326040c987bb088210fc4e385d5116e24ec1628992850f26a430392c9136905ce4d481930f7624fc0b98a7d13d217e40e18a110e4a0a1c09689a1133d05ce0c987bb127e45d421d8441087a10fc4159367257e189c2f686070a262ed45098a0d13aa285c2ea8b93116e04dc46c88e91206282424d85070ae20e1c0b987e31ffd2ed60e18974973f209c6e74b938f7617e44cf4b898b961a3e26c868f0a9929b647a854c927f180c49f85dd1e4924fe301893f135220b431389cd0e5644024d4c98d134524fe4c689a30f76180c029893f22ea10ec220843d087e26bc4d4897b0a2a22740c985fd138e14e448688e911c2141c26b870b0dba264c15e898a94d7176c4128622927f1704311898d127e20944fb85d314a524fe49f8a010ba629e24cfc441087a267a514c245004e11942b047dd8fba15ca502c04b20fd2636413937b131a26ba000c0010b7d272623d90dd0c6e002c235498d940a27244c68a28947311ac2244a05940a28a651c88af1391287641992852c7100c640a847b25ce00c2502ca05139220548ba89a5056a1dcc97389bb088210f421f89b512f6172c2fb81930ae237fc8db4a05933227224f1c5d71042187c2d687652bfe591c8c38562939327244a089c913c626045488a1c939329ac4e48a6b13c6273451c93d5219e02cc4e3917508761ffc5148a0d140a145426d4a298ba21eec8ba843b088210fc0ca8601117224344ae88e126be136428a8a2894d7181c4f18a638bae3c92374c3f720d202ec83380bf0dd1278e4f1860714c622762ed889c94c7131c8ba882714c6271c3ff89cc94c710ec21e901d206a294623484670016494a525c43b08823c2c3ac9126947f31ec2c48789063d28e64c08a1d838a25ea4f1c9b5139a1eec21d8441087e172c41389e31302065430088f311b623d42a686270a2613640d0897a93c726042ee85cb139a1eec21d8441087e065430089e311e623d44a9854d01f2483c4e389970ffe3c2a4f1c19522ea10ec220843f10420fec70187551b16152c6f488f50bfe23ca4e5c539250d00c63898030939326040e48974938b1ffc97049bfa13e4d7a4dcd2590a9926ce8579607123d26b621f8a4b1472035c86c92c514f912e63dd8441087e17e49698da684ab095412984b8934f0b54a5449a18baa173c541499f8a72240c2b9499b8eaa1f3c36a92a6932b23d42a549919206262643a854c91a3176446849878c0e177431249858a4a47ba4bfd26d09b124f62fd8195088210fc46a893c8af7110421e87770af524f6481893c8a3f176428f4979864e3f424b9c4c1048924fe2ea85d113f1154621d80050eaa154407c92cd2c5e27e2487d2d1121d24f6220843d026a15ca49dc5ff01ae10f421f88e90a12164628986268aa7182c98642ab841a0e2c20e82ab057515462a885910aa50a2614480c8926f400c76182291fd518c616a86308d6f1bdc40493628a7310fc22088b6840f11742ef8113277e133c8f1853b0a72081c05e871f0d6e12e2496c6c10a4212e2478c607029e06f2467c3fb2bd5232636a87fb26c51f9613380b08fa70fdc0d647c385a64d6a3d1c3bd214d110e40984428e97204401840fd81fa1d2c5c4810117691d2e07d80ff17e503f65f08b9f01fa31f219ec03f00ca450c18594c08023004419e45e180221782272c01109c91b9e00886e68e670044399471f80221d2a365c0110d951c4600887108dd3004446440138022004a358c01112591abe008871e8d0b00443f2467f80221f0a02dc01100b5022600880888cb70044357465180221a12327c0110cfd053e008814e8c97)) (q (ReplayFast.packedGroup 6 0x186448d891d11e6237426b86d5189a335c6f249c18a2e24f60ea89e4922f47a44bd455d82e6006c48b87e112f615748f483ac8abb25ec4e089170ff6006c0b985f30f7610ec07c8113021e157452d8a5507f6380c0b4862b228a37922aec97b022603e402d89c1122e1fec00d8173127a17cc3f087bb1baa272c2ae89d3142d272e4e5897a93a706540b449cb873626a249eca8914ae17a41fd91e9215e4e0c9da8e710d520b3407c80b314861b545268a2f2716289248bc9c1003605cc4bd805b137624f448b811301f217cc3dd819502d226d248bc5f30f7610ec220843f23d2296c6ea91f51432285c2e085e70166065453c88f311b6245a4e0c01b02e620044bd805b039a26ec49ec98127d20ecc21181ab138224f44c949c1a3d2271a49ec43b088203e44da85c3127a4b82180c3db0ffe0c024d4c81b04821e24a69498b887611042e6854c921f3e2c626490d8c160c3420c90af23d20e8e39981bc803725ec02d801b07462734486890f13162a1c5388a58931726ec2e387b9088210f421f86090f0a29c44078d7d00b2358c5198703141617c406b819525361442487ca8914e2296a486c01b138207344dd89810d971e145104551887a10fc2f885068a7f051c08887c0821714fc0a8810b23d90e8e40d83a326c6154437a8a7a8aa30e8c2a8862b14e915461fd92cf1c064d8c2a88a8127e115463ae8671087610f402c86cb20110e8e263801b0876110421f93dd15223e34120881b0daa243c3aa83a30a9623ec47084d70a2e2a1c1438a8c874729f454282878e26016202dc97b0036270402d890d074626bc28b91e901f2044c4da9591050d0e8e4e389a9074615440b985ef134626bc401890b8a2e10ec21f86190b2624744c588dd07ee4f2426c4551803627041d18a190166271c4d4843b087e17bc4d7851709b2237422c891d075a18621d1c9c713720444089801b121629fc5228a590af61fec3ff8a8d0aa228540ca85fb0745242e089811101f226a42f7890b136a10ec220843d0a9a23d448095c70ee6272c525899693971fec40187fd1416358c52f49b98222044c00d89c1136a265c2bd8459075926a600d85c70ba229da487c01b121e29fc2e58a76933f152c8928e4693234b5c970490f8b86171453943a3803629fc1d18a44921706540e6890a921b016c2a48173121a338c48781cd1345243e487890c91b3044c46c490f8226260446cc1ab2b122362486c173121a271c4da89812462265c2bd87fb10060eb41a689a2921b05cc4e381950bde48c44da83a3132d242e52a83a3147923669ea83b5017a5194325802707662156a3e81b88b1f108c1e481b88af7173452543a38f7210ec220843f0b9a1d6448741698876110421f85c31371016e02d8974815b0fb49be405b82d205cc0568135026e016c4fe89f113ea0e8c4fb936714021ee42e394ef14061ff41d487730af50ea62f78441087a571c4d6883b07524e4a2bdc9f713e20e1c20f812d06b60ed49be43a383aa05ca0b7c3a311e5016e0b980ad02d22684096813500b647cc4c0405b82de016c4da416f80e201940b7843d1d4d157654187fd15090eb64e387fd139902b60b985ef02d2110421e85731206242c42a81cb12f626443fd89a913021064b128363075a380c9b1812b058e42c4a7191e9215e1d5405686d501f202cc0be86150aba29049a88a2c8abb47a4701843b0aba163c7cf8a271462079452443ad92f61fec0e589812c4a0d8c46c83ad0ffa2a0c48692cb0af6291a1d6c43d088217bc2b98903112a2a3c54287b90b8e178c965899f23ea29241d183ad059a0b2c07c82f7144e079451848d98ff623624d4c173134307544d1499182d205cc4bd81cb087a11042f785731076259c0ea8981134626d446b860d07da26364e68da726fa26724c4c1ed234115ee2fc840d0eee04dc2bd836905a64cea49fc4070ffe0dcc4df48d787da106434246c9829e334a2c7c5f90f7610ec6f2816f133d05a60b48173803627020b4c173087605a46f2817302d2150c2b5843d11ae37ec2c786c919c1235e0b98169087a235c364c5c30876110421e816f02ea2644364493d9312259246bcdfb094233820b4c5c30bf21eec21d844102d1163e035960f0b1d05a64c6899f11ea05a2318c3810c6105ce0b9898111ae15444e648d988ea0d3246bc01b11ae203c54648d791ae27320b4c1690a99235e0ea881313451ede213860d28ae28622a8c0cd0e06358c3b98441087a10fc2fb8571120e20f427fd2050a210cee0ff833a8937465485791e90e66481a0b9c01b0396270200dc8d9003605cc4e642878876110421f8b8882e7274c4d484e113421eda00dc9a902e610ec22087bb050e17e42a881930b9e263447a801b172626b42a6854b025a1ddc07c81010eaa1c9450484ff140d006e8ba81b104e6154414385f90f7605cc2e781930386263447a88d7033e274c4d4843b088210f424d8b93135a153403c812d02721dcc07c801b0736061a2a8c55112f5237e291914e8aa326a433f89811352237c2ec91f501f215441438173087611040ca898d14d9237e2a882870bf227544e989a902e624fc4ed88df13f2177433f89cb141e24f44f248df8aa20a1c2fc89a902e610ec22089f3032a277446d88df120223e44ec85dd23ea03e42a649d99352110421e89f113b21c924eec9d31352) (q (ReplayFast.packedGroup 6 0x2ccc07790cf06162dbc2b4836306ca0dc45a18af702924c62077c80511e22b7c1278b51039a2ddc9cd8b3307b626bc2098b0d01de2d0c1b28431118225549af8c4f16cd03be5868adf049e2d440e68b77135e2014413838d0c4e1cf429187b316ce1dcc077935e849f0b2c1278b43100a23c44d7839b161a0fb441482cd08722bdc1de951b166656dc4dac1e506ce3e6a127c80511e20fb412749af91e2201456f87fd0ffe2ddc5a8939b1caa453c16282cb059a2ccc8bb872b164203945868af703ca1c2c06b8f0091e32b7c56281c516a2071c4788b76935b2c3456287370a462d9c06586dd277523c6562914f058a0b2c39587370a462c845868b6701961b7405c870b1de5016e385805a900b201456f8aa903922d440e18ac507da072c5bb882b25d22d0c0af813315be07245a882c51642039406b8efa900b1fec56f8aa903922d440e18ac507da072c5bb917525d20b1416682731686057c59080e515ee028409980d700fe39423dbc3651009011e2ee92af20ce011c3db411b87e64abc2ee920f02361edc9e18c3123bd1ede20f88f1014e4612399d39d0f6d1cb68f48733215d050e0e68adf03aa2aa430690811686341c5909195027a074c56285c710060f6c3968b0d04b6076c599909106ca2dbc88c93d5028623040598b6710fe1b747da472d8c1a42045a18d07232a481c21383f7219e2dbc3968b33115b1d641698365215a03e4a2b81a68e5b53249d080a70c950be62f98801039a2b7c0e98ac503aa2aa42568b3308460be45a1872d115a2dba396c1ab27aa044c1da80b328ca1cb45b389a38dba4d7c4d0d2b721a922b61b284070ad10be62118145071a0be45b7811312990be61ed8f0b0eb2254c4ac8961112e4d1c3b988ad06b62bdc16881e506e20be2256d231095a2d9a4ced3ef132f033c9f341dba74248c405981db16cd264e0ea8aa903a62b140e68adf1002433c5b789930fce2cca4c9c0c316ce1044a64908f2742168c05d864b03762636067898b8e16145c971498183aa2aa40e98ac526ba2dbc2e188010be6030c5b38975a5c2145c22a496f8e6e453a497c60714d5242e30385dd084e20548d6872b0fed20163868b428f6f2d9c355c5d90a46359a319c80d025518be903860d084e1efc0cc8817059635ccb12834d28e60adc18187b68b5707cc95a8c708aa3209c5bb4539821a432227fc2bf164112e641592e88883204450f80cc887f1a7c4c5443d8a7a055a1d6c0cf27d90ea640385aa82e719dc233401b803605cc0e881d3038e268c4ba89811a6237544e389bb0bde0ea440991951ac604b421e43a98036064c21f844102e617240e989a3038e26040e889751a62271c3dc8dd5137617bc45c896b073610641d689cd097226740a2898d2aa20ea221ec773121510ee377963c875b1fec00d81730b92064c21d8441087e185c0e98613087a27343dd87fd11e6236c47a83ad14b613fc1d992cf26da295452989cb0342136227fc01b02e6074c1d681d113be071c21e89cd1302110421f93f711d21eec30986170b92064c9f48a57135a1f8c2a843ad803605cc0e88975003605cc0e3843d130234c41d6443d803605cc0e389810ff652ac0b9801b03a6184c3f087fb003605cc2e48193087a10fc3ad8d63019a341c1a487830e06255c35e898b0c5e14e447484fe8c5f10ec319862f087a1ee4402896f125e377c702867b0d5636a41138d829317431c24180711a2525ee3c393870b5a24f48bc85590e261c3c104955502ad24f616e941e92470b646a38767072e1ebe10487890f5d16ae3de94291a8e0fd43b385a50b461bbc37185ab062a0ef43a987f10e260822376c3970d5a52243b6867b0f5e52fc3da831512461b0c38786ed1c3d17862f086ef0dc60e163c4877f02ad00b620c838527de05147388187076a0b141668065005a353a48bc3ef101a1f6a487c70f1261242e00d85d50f72064c220843d087e44d242ac9551c8d0e8e20c860b07460c32396d589017a157432588548de305242ae4553834a047408f8733065a01c42a941c18c16097c0e046b1879241c234dc80700b21a6c120457b87f627046c5890f0cb1157605e80c1004d050e8ca920702864f54ac486b122b111e60d583b327d1081e290820688c3029c0c4947d007e009a1ddc3630ad105a630592cb0a6e178c0cb816920de419c2b081a90ed20ecc1dd84610de206f4055825e82d3182c29b810d023a047c8d8825f004e11e42a9411f8c1614dc2f18197037641c4396825f078646d202dc25b086d006e02d897b003605cc0b489bb023e25d43fe855d13024fa41d981ab136a15ec29f89968abb171c3fe87c50be61eec220843f032a073447989a3123626e430c91f50bce145c4d7411f937626843fe81cb0be626043058419061a235c0de89b502a215ec4cb855d01f2046c4c583c911ea047c4c9455d8c161064a6588d7136a15ec4cb8481135e171c485416980b6157448b89eb151205cc00d897b02d2152453a4169898e17cc3dd843b1522525453e93f1148603fc6f28168922f157400d817312f6245c4e3890d0be61eec8f480f9130206540e5816926ce27a2424c8490c31245e2ae8173122e296c0ea89ee922f157400d817312f6245c4d185491279272e21d84410b8615324e0c04f23b64c9c626493d900217cc3dd843b088210fc4e0893d0b8a) (ReplayFast.packedGroup 6 0x4eb44d980e30ff6185c4d6879b1c0627064e0880318d127065ab87fd16a9038e31e8479018626cc3b993ed27e626bc29f80cf27d20ffc32989b9138e02ec07195970f3e1e6c70189c0938f42bc4e0c9c116922c9c5ba8b3921222e024e0c5f30fd625a44b6888d118a270458a8b2915d607fc38582a693830f54218837113770d9457649b996322d5c4c58b4c935b26bc1a893ed028e194c305948d031e565c4d68105004e029c85787d318a216942c49239094640f47fb822b1fad26ce1a893ed028e16343ec8c7b00e2169401380a70fa526be1a893ed028e182c1ce948d031e565c0828097004e029c3e985a50b124ae42c5463d8c2218f421193e9057a0ee2424c84921a918f6164863c933b4ae48c5463d85964fec9f993ed019e194c5c7863d156e2af455d8acb03fe20044ce463d85964fec9f693e907fe0ecc0a38653171e4fcc30581d316762c645ab81ff0be626bc31e8363072e2cac16989b316aa1ff4aa18b4f23161dcc98549b38d461a743cd93b08c7b062cacb89ad0d8252fc3d992890c7a45324d7c65316ae2c649f680cf0ff626724d6c18f03160104a34499d8e1641d4970499b802e002c0934443862a1c4c221499390421a42274c4e90c4d24c61fc92ce8f0720243c1474d87a21d347c647838e2e24c46be85a31a2e1e0c3be8425041255524c0d229062925ce07c8a60899f488c09084cf2c2e25ca212c315084924fe54889b28e9f02fc01345398a7614e237ed517029d03d63a780f50a811bae37e86eb02ad24d63508794925b108c13083f706a2037c2c783c90c96535483840df827a041406f492990524dd2478d523288e4c4a41bc44d09b120c608b818a900b163c2d6810523cd0d461fb835088a70e6c2294757a1523c2a399c8171af91cb627f85508dd3179c85c958923ea02f4082864b0b1d192610c86430c6e1dc4a70428d846a3a42141c283051a0f4231ac6c30f5918ce16180a084071774374401b8036080a2a8c01b0c6913fe00d8836895b006c418444184c6053a1c4d2851066442a023c3f3008d0dde22e892c865b102449a42fb8792545a17cc7031a090b1e060898882c3424c84a816083b70b4c984414381ba0cb208dc99b0f9903be20d8813271d01863aa89c2803f03bc00f806116f64654903872d158a24a45bb811b03a62d4208dc0ef02362aa4698801e823701845bd801f01de07440ea8ac50c662d42030c0ef003e250400f87bd01de06645bb80610236050c5a881d313022b14590938323d242bca6f84230b2a04143a691928287050c08dc06116ee007c55481d103aa2b1499b8b5080c32ddc00f80ef0236050c5a881d3158a4e0c599806106ca2d0c9f78549119d018600f814316a2074c56291e901f24e0c5998b0d07ae101c0308431117e23044b0889508ae1dcc32483d701de0bfc53082fb03ca2d0c1688af7028a107c1c4835a8287007c69880ee82372c345bb801f155207440ea8ac516a2207c00f90af016647a407c80ef08320fec1638e0326c610e4a718af70eaa1b541b193691665018600f80ef0ff6185c4008b51059a11d41f78d3105962bdcac98b3315522c340f281d11f522b1439b9362803f03bc08d8b77003e11045bd401f803e046c2a8401f80c22d442038b790ffe046c5bb801f01de0b2415f8af71642050c55492f30cca2d0c5b7836b0b9a424499c8b330eaa45d41cb800916b9050e00f82bf16420b2457b806116a2101c5bc87ff07b60ddca52411b80c22d4400f8b7902862dec4c984fe80c30b2c00fcb790e662d440308b77104e03bc08d844125e6007c5bd8b4316de1ffc20381db2736279c59941db935a189a08dcb0d07ca03bc55481cf158a261c291872b16ce046c0668b33127e2dea030cb51161a0f9407781d50b8e200c0a181d315522dec56285f3080e12b459982f900c22c84167873b04b626741ce8b4306ca0b4c2189339117e1d54939833680c32d440a18b7b080e17cc0e98ac503aa2aa44018b0d07ca1ee407782f916420b3c12d899d073a076c5a18b3306ca0b4c2188dd900c11cce5bc8b0d01de1d5c5bb86070cfe20ac9648ac508ea2dbc3998b328eaf2c343ab8ac503260744554839b01de10641f287b9058a0b344148b2115ee536423a825b076a2ccc0f28e85168607fc1b392ef0e061edc06687fd16f51ede7e3928d1f351d5e1f68b0d01de0b14166882916422bdc23a92e916660d34adb8b4303ca2dec0ff87fd1f22093e9d6821700e647ca077c0ef15be093c5a881cd16ee07145628417903a273c9b1424f85962c3407783ef100a2b7c0ca881f073644bc9748e4907fe105c5a18b7b1642093c3dd825b16ee071c5629383215e4d8c59980b30daa5682127c0ef12de3852077c80515be2de40778b7b0eae093c4788b51039a07142028b77158a4e6c8678b3316de1edc2b448f1849e2de40778b7b100a2b7c1f58f0716ee071c4d7424f96f203bc5bd8adf049e2d440e681c516ee22bc562424f96f22c340778b7b0836201456f845910262b149d781c7049e2cca3abc0ef16f620143fd875716a2106c98b88f08eaf1fec0778b7b15be07340e28b770eae2b12478cb0d01de2dec40288f1135f116456248f18ff620140778b7b08364ebc5998adf038e093e5bb860525924d845b785d9273a2d9a077c80515be104c47889af049e2d440e68b772736)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e4249ec3d5142924ae2028a08850f203c14347818f0224f248fc80912f503be1f480ee8877208c21d46af883a1aba427c427186d13f62fe84fc84e31ee4138429d8f760a723c8c13712f91b1e2eb86c68eb708c495545e19522247a1bdc23106f511f60cb847c80a301442f081d515491cee28b85191921014604a80508cb315440e58517182d178628b80508aa3145c5d54535990e4d7c63044c3901e1e42243c5350aa1095e2f095fe84430f5c88c4127a5aa581c0934051ab964fcc02882570eb6088412b89c084bf096ca7e4257ab964fcc9fd8051215e0fec2f492d5259e01b412b425391ca221c9e9423d87c6064c1698486846f1154970405180a2033c3fd823716322cec204880f137108de3fd81d5141e2a6c552898b101e2aba028c73f27f60144ae5422180da05a20fdc02b004905a607381d5169a2d545ab95e91609039e5568aaf153257a4552405180a227a40ea80958a2e2d32028c81b00a205a439d87290e6a01b4167860b10361fec0738249047a094c04a8a3b037641c412f81fb044229145958b4d16aa1f4c5a7422184d65822028c06d0c160884ac080510375088639d87290e6a01b416780e7844240f47558f17207e4104427892b01ce42147eb8237216e3ea484e902484d70b643b5815683f7130c13540518c8a0144838404d83f60134024865894933a5450a8c588f3f1e7c2c64a4784ae42ba522c1d515362a7c54e8aad21222a9a521cb630ffa2d82520cb2701ae2b9251fcafd0ffa2bea3a8c40d0ea128b69d68a2c94571c2c58b42dd85ba055a4f0ca2b29411eb64f087ac88df01142374a2d9a1a535c5164a3b88ee1ae451d475188222c5a222c751088928f685b95d694771e243524a3782c63b0a519c5f126090bc61788f429463168c8c84a2f977a072c6104a2d9a1a528c0e04a27808a01042b04a2580ce01ac986458b8b0e162a49bc7b5095e12dc022961e83bb07740efc1df045608c47c8428d926e0a3474c822d1f8d287e7d48a1f0462088c7ec4a1f9ff2089c7df41df83be3ee22c3d2690b0d066e0cd90e0942f031ca6045a78b8e17145dd432b8e920caa0acc21302b24692058c0270e9e02c2131c2630b4d28561f083df17e11b3616980fb0d99284e143890f02ad28463b586bd0f69283e2008403162d28369708ab694172cf428d8b3e8d271a7c34984b69413101c2008c14940f17c425e85170a11280e28c8ad89403146455f49ff8a322cb24fec38d07811f2e2c58587029643aa327c7cb0f12193a22dc73f08b527e651586c3079927de0a3860b147d27d61308a6493e7201c3ad45638ee21eaa070c0e10b1909161228562893b12745618aa701f62cc24ddc9f313762baa4f9c37106d62ca24f8c51716d51b3e36780af09891c4612c928309691bae2f487890dd61c424a7c747231a253a4d3c381134d27be15f8b1893d7145c5b249e98a2e2a924f3cb4f16aa3c2c595478f8f1e439a4f2c5a524a91e4e36981568f1f4c94a2f41f183e25114a2a46698f261e3c33444c1898207b2146c28d126d21ee001924684973ab4125887b200d1e5e203841118d91bae3bf87970dd5278631b87708c9f14dc327838508c65912375c6eb1899277e16d83568283052c0a0474f81761d3a4eec3bf299607aa0a8c60b084641c40de815107910cd62e185c5183d0a461c793c10ece00841489608823f07fc19a406d8c2201b408f82cb20b5276e0ff953093b314dc2ef8d5493ab146c883411f857e047a4e9c71721f105060a08026939b2b440e58a9a93972a940e58ada938f2a744d7c1cb15a5263628b8b6c8d37103c06b898a8c7b0504082818a8aa753242a9444583d60f4208fc2cb00da572c34d811f00da0734401880115c61114572411f8d361fec08f8b5700da2b5c58c861700b2039406b863c8d3701b4ae583510aa61a6a3e9c5f10fa522b65a68b550fa7145c011444586a2111234dc06d2b960fdc0d580c30d521a6c3048785101e4e1c3f887030fa6073456e8ad115a62b8c8488ad48fa72c645a68b55169e2cac56b8f0b0bea035c28b84bd25f11a6e34d8b57039a2b9234dc69b039a2b745688ad30fce2b8a34dcb1916aa2d3c3f38b2a8c7b1cac78b4553822249449d080bb004e052c3e04445a3d242bc08280bb004e052c182c7850d361632036c2bf00d905be59f89ad165d038e208898a80db0b2c31e80e300da1fec0b781d510021d6c557416f8ff6047c3ad8b56823f1f8435489c080db038c31e80c307ee4fcc305819902de075454d8aa5153e171408f80cf0aa62abc3df842709364654a658aad0fa62a7403694570be2145c25e81a7060a453436a958712a6239c286870308891f4e2138685154e126c4568aac823f4fcc54f83f70c1641c40dd811f077e05440aa8aa70b4e009c9fe80bf29922ab40d38a9d0eb203e416983652159154e20180c3131a2a922a2c55320cd05be06183f727e6182c0cc8aa116762d342e287d3135e2d5c3df842709364654a65868516aa2d3c3dc89ad1656515c03681a7060a17c428b84bd229a186436a891b123a23744aa84d7222e1f3c2a2816e935f2a843e980cf16324fcc59d840901861f844dc47d3a7e62cec30590710376047c1df8b4f0b4e097c9fe94c916aa26b459545a7817602c42d387d2935b0da44f0411f9b76047a071c63d27e6184432993ed135e) (ReplayFast.packedGroup 6 0x294c6408667145d294e46b8a4f196a197c65980e711ae28bc16580ad14a528be5278a2e9397039c5278b5d169a199c4e54b5d949e235c00f8b2f18862cfc0568b4c96a3293c4e540e7949e039a4c5cd470ece0fd4a43839127820b344c54b21819e4af2527c1d502c11b2e1f492e882c31b2c22f816088771d8c21d4161ab961b2c3088779122e072c1668acd05962b3c0b087fb058a2b4446b801f15c603bc52786dd138e2b5409b8a5a823f0b4c08f4a4f8f0e519c1c387270f6526de20d878725d20e1caa74981826e04d4606471385aa10843c383811a2e27ca365c7131302293c4db86cb02c12aa609b8777212d296e12d82d307ba079408f95c5114126de0b087fb11ae0fb423a92e9003e24fc5298a79136e04dc2f787fd0eee2cdc5b987912176425a4dbcb3917022c4c4db8b7494a70fb420c85e32b4e4f0c61881b8949f1c4c529898091f7293c47d4a5382c2072c49f8a8293031c4c66793fb02c21fec46b8a5307de4d9c1668667024a564c0e882c5119a2ad4565801f093a2acc55c8abb13021d443dd83dd03ca1e44169825b1a764e12529c161101b074452c463587ea1d9c6a3838105aa1bbc37194f3053e18d2010c98b00411c4e0e882cb0e261aa455e471382c20b2c4e046598eb255ea220c3f10332107c1c082d5266a549418c826528de0c4c14f84408c83243c404869d0d46168c91486410eba1fc4389815682c307540b044a58c1a109ca27920688bf203c683845e865b0fdc5544169826e0cb20b0c16902c2481c46b801f0bde033c2e28b2082c305844068a53094a42bc05988d70396306c2f7816910124d8c36a86590b8a2122529c8d7039605844068c1b0bde196452d480d82d22d44529880d024d294e46b801f0bde072c5294b518396578a599c137026a2b5248bc80d26c617a448b8671088609020b0c1690f7e235c0e582cb16a22ccc0cb8ad7084e18348ca94cb02c24654306842711ae1b4478a4b518596072c0b488d716660fdc00f8b2b15ae109c306849b0d0a2d545a1c65f169d2cce0e885c5094a2fbc90385ef019e2c8628b86191236239c17c887a823f102408f4aa9884e18343424a73901e4e1a0b4c1d502d1291e1338a7294270f5c1ea8c5e8883110490e43ab87aa0794a9382f787560bda0b4ca1316ae284c5548a47127e02540b44aa991ae284c64f8aa913dd18c63b38630948f4fec509ca1305962c4c46b8ac5003e17bcaf08419148e2e044c68592823f0dbc08f4ac583a22b2a509cac514264cdc49f4a138596235c00f83ed0a2e284a586c91b123a25844aa8da716064d7c5a34a138be6171430c891b12c220a46d392e914252b7e3bb933c86fb0df49e74ac5958a2b7c28b81d107de17cc2e28619123625846d388cd15752bde1f788cc95bf0b2c0e88ab509a62b22562c8d7003d2aa62e28974951f369c9708bd695134ff48ad91e894ef1bbc371829e93e71ecc1ad83590d861ad4a2948d780a22a940ea805114fa2d32073c1d11581014603680e70ff601449ec8a7d27f61b2e49f89c081cf235c4f48a770d9629dc3058051084641c403688d713e610ac9fd88cf01cd27ce1628aa091af2a2453b805100da29c44f990f90e0607549038a75019e235a546c3d707aa2c02544c51714ee01440a8806d150e4ff41628168950f184416283b88ce719cc33b963c8a7b14f4a0f4a7794ee0142542cae510022b5a541cae50ffa2b8a093c3fb0bd242bc9fe91e9259e049a540c801157929fe5828801162529f6162805094f72ce43fe8b3694f32d243fe8b46948f4d9c9e08a4694ef0b14ae54a75ac362d52539c41d2265299e55880b9159d2996225932e94bf11349974a5b983a164c6004a5792aa00924dcc1e51e7105be067887a80a30144538816e93431b744d048d79372254a3d7c40914ad05be0b787af16d905be3d7805113962a949f9860b03a22b0448688d716d62d943fe866702dd295e0ff95c2949b035c21b4a2da5ae435250ac0cf01c51ebe02887af142a2a6c4c0890d03962b4250ac7af00a2260454d81cb15a22c9c592860b27e6235c3fe8b17163e26b43338b1493032a6c0e88ab68f5f01443088829142a0fbc9b387af25d201b449f877901960b3420c830d145a564c5268a991302185c54e8a97237a58ac39e95d4949b04940e88ab515722acc24e8a4d1575285652b8a1514ab2ab43fe8aae942b295c028882914aa11d49f9806d142a2ab454c87b904b60f949af8aaf153e2a74549895308220b4c0c988b094af014452a806d03a2295c50a8a5995961ff45644a5780a229540368a1503a2014452a830d019e038c5654a5594ae2ab4af087fd14a9295e03681cb15ca2b8c56780250ffa00aa4c0ca93153e2a5c05c898094ab1a6c54a4a5395c62b3c1a18592949f238486a4a4d83fe079479747af8ece0b6401083910f5d292e12d92c686770dbc19d4a4588221eecadd4a3b83ca09da519ca3317ed0c0e90f830294674d9c5fa4a1587da106430588d71d1654248aa8667037a456c0d34a139606164c5a34a0997024d7c58949b991ce21ea4c5c3bd29e526060ff8ed6908b211455b497d959602e458940b183d602c219ec33d230116863dc85a090f7145c51946cd9012284a1efc3df0d990c4e189887a8c83201c4c044438c82110a4bdc39d20c9248e40d89228ddb203c3764791881a)) (q (ReplayFast.packedGroup 6 0xc9c045829d0b3e15d23b5c99727d91b7e1f883970332107c16a86df28de099414f41f18c1a0e5c1a4876b2a1607c205fc1112742483c05f80bb0b46192c0dd9539030d29de5ba8da7168129b61ce82ce94d746040c8431388560c4c0ea93fb12e252545564a298bca4b52189c5c7100628a40ea897127e62a6c00f87130bde2abc18984418a2608da189c1d51536200c42f93f3003e075421593fb25962a9c29582d507020fcc54d841f07b6200c2e3819910fe21d44aa8adf105e1d54220933506322a6407c831303c6096c36e854d04ee2a9422580b30bce506c2774a299452075454f4a2988be25c421581d527f62a6c5578a2906d62a5c535825b05922a62535c40110064b2c5538a6b003e369c3bb896712d220ec4469167064e522a535c5f311ae182c2408155132e06ea514c3db100628a40368a3d8532007a514c1d510062a644dbc775044125c60ea8a9c81e706643df8427019a358c90380f323290ba62ea87b907ba02e44b8935f12a62574458883f05d113de16984092af213da4c8c40f25f5261e2ef8a2892e31b7405c951126bd1b6e8bb86da927f04fcaaf42eb87c21ee44aa82ea874b033c1d242e78f724e441738925a2e209e2464c8c91d023edc1168f8e921f0ed48fd40f7876a03da15bc00f00160592079c2b701e523ae391873501992326464822704663a3a464cfe9044a3b0211ac813136d08a64648229045608d474642299fce08a475f48c9a0023a5c1168fc4916b588c75547f3809e11aa3f8ceb7209a08b47ef47058e0a30123a9c80f0e821e9c3d086b50d7a1fcc3f883bd077e16b42d787530f25226643692bb2a4121b62fc8aa88a630f7412d85308c7f0e3474243158bca206c37a87d70eba4db41d986fb121e0c54a74815685b70b6c084932289e34ccc278863f0fe9215e37186ef04120e1429e483788224232010c3ef27821d9c0104825948a259211cc38d04711d8643681568e5b17949b84721a5d625a2382c1e517f51b6e6f3938909e901361fd85e926de013236bd52111d6211a31ac9f727d9189696181012a7514ce16987bb25de22d43f188a3261114c63858c2e8a5f298412d8899112a220c460827d11920882296c81b0c69114625e87bb0ba6064c080852b177a22dc42b88f511d24b0428684d10a99113e1c695ff14ee556214cc407124908e60a6818e831b051c0c7411586d656ca083c2d52a3d03464328392810312b404040b5820e0454013401b9556006c55280d10cfe0b2c05a882d26ee06345568239154d06363018a6a81a32a9414c844f155e02d44169377154e180c54980d1155a45d4139818d057a091c54c939d1539063628a882d26ee06341658b6e81a30b149908e1501a203949568a9b01962dbc390870b1d8d113e53880b4853302d4101c82d0ec1063654a8aa7255a2a6c2ff84bd22c220da05acaa5016a2e4c05a85d7097a080c5578a95031a007c2e8917504e6145461682c51535080e270872b2355063605a9367155902d655280b5031a080c55382cb105a08e65498a99273a11d454e4203816a0634553882d22ea09cc22682cb1526032c5b78a99273a2a741f48391063a4ba40af91111d99063600f882d058a0fb433f818d152a2a6c4bb92e9153d063640c8aae816b06341018aad105a4c8470a892f16de1b54553801f0b961eec2c880b484072ab498d8aae831b24fc55640b5952a02d455340d38e162ed2068c5db104a189205bc0f925b902d6295894a8037006c550403d8bba0d4a00dcaab154a45d40689113007a034c556844f003e209c96285a527e62a7c8ba8607257e2a9c226845f155e1ffc1018a93057e12f43ff844d0c4e144c11c86d70db61b540c985fd27e6101c3038a9b031a1c2c97080b3016e02d496f8be112ca033c1d983bf11aa477c14c852d0a5e28f4941801b1f9d113e41391750c0e4afc553844d08be2abc3ff82030b9612f429587bb1526113c0c981a1177a29b2227ca93032614ac2fc87ff0f7623cc46a885711ea2594960854b1b4e2a743aa8441153d080e0658b6f15323b8436e8f951de9034e0688941222503468ba8827127e0344303845f130e4afc2898aad155e1ffc0699069040602cc551818d954e2a6c4c8883681a7174454c8aa715461b749af844d0319034649f88270bba4b1400f917504e6145425e8aad0ba24d8455780d1057e2a6c6168a9481a31ffc1ed85d10f7217dc25e84730a2a25c454c8a950dba4d7c0ca890512a6256c384870511ce23cc47085090a6214cc99780d301a2113c228872c927f4c8449f4bf38dba2fcc9af4b798a562de41544a4d8c0229325fbd4c726bd2fce96c895a97df446445f8889113e213a5f0d185019e4b8a5dec5f7279920de2e584bd0a2a20da5ddc60104b629363858a4c85db0bb494948478bee12f428a884682f3064c961852b02f12ed606b92de9727181c964486d883a08341c5829f2ad5168643685a0971303e41d54b7b876e099c9f04b798aea2dde484888e96df2a4c05c8a9896cf0fdc342474b8f0a1d2a5aed3010f5d2d465278b5103aa2d325a8c0e7024e18bc5a848c39186244a56fc5c72b0d0576b03952302b91c4e407871294a7207c23a49cb9b4e04dc56f4127949e2db44e587fb01ce293c3fe812716d5272e4e580e71036049e3548126945f4cdc09349cb83aa293c4e58c9b196e) (ReplayFast.packedGroup 6 0x22c444182d128b609fa0b0c161175d20be4cb84fd001e235c491882f1382269c4cd81cd11ae248c808806d27422b8c56780b317e5269e46b882f124627044cd8ad7105e1a6c5ab499b969a073456d425384a613724cbc00f0d9120be16c880f0f0a0a1c02c870f04d6055c35e87aa8a6b203c29a47f98b8e17245e1476f81660c4a36bc5c70b863092364d5cb2462404227ecb150233046400786bf05961afc2b884fc8d7f2b440e68b188d5b522435682cd1c3d15c61f48397022224a450c83bd059a4a4229ac397050e349402c870f04d514b658c8801164d13f656881c7156d115605a8190851354ac054828881cf1b8439680e68233003c4e6408b88aa369a030cda70eee259c41d8118801f0184333800f16290186007808b1631003e030808b16560b2c00740d587d6204caca408783320d441fb80df2102542c4ee81a707a20354954400f801e01840458b2b09fa14b404392068a5b34c453d44fd801e01840458b2b083220a41cd94d9059a0ed45758e851652093c0ff8fe4810f5424a2892070ff6033415c839b06921af4166845b15d607cc043400f88be003a21ad15b1336530a186d5092ca10b7e36494bb23e507d62399024801f022c0308b2b0596022c0308b2b1052003cb178a2f01d32a740e88ab8810f185c50f400f811601845958419033213f41c38399049e03a453d8399070e20a45758087001e020a074d1bd2a6a47cc18680e8801f07cc0fa800d001e18ec21a82df0a59021e3608e57014227fc39e808689fb018453d806101162cac41482cd15d613f4127853500de4f8a29acaeb09fa502491287b28a5b000c93f81f489fb13e491d80a10d82077227cc1e11cae0a3219fc43f24161fe2030c061067e0e5c1a4880f14210f2e35f83ca867f117c03041198b92064c295850309fa15c2030c66701162d5c3b7808b0a6a018408c94871381046608c801f0ff60e5c4e0870b105e1d9c2968b4d297e2cec36b8b4a8233248c4e040618be60e5c4cb801f00c20fc436f948716762d5438592e10eee25944b3896b12aa20ec47e90830eaa0b2427c8aef169e07fc6ac8b9705a20ef4a53833e80c317cc1cb85c9160a4b844b2896712d6255441d88fd00c2206c5aa8a752276270c5a686d50eaa13e45a781191696146430c44f98be617240cf852b0c324fdc28c84f9178251b4ae340618be60e5c2e4819f0c32025428c949317822d5403094be932f0e5c0cf806d134e248c5aa8b0516761c2c970896512d22554446913b004a270c3d786d5169a1d5457789d903de4fa49f6818d2c120d1c04b927728ee27da29ac6670a6a2af49c189c08a6b2af45ab853f193e48c41cb9383017e14fc00f8111241e168c840853507e606ac9188c9910df025430c4535923624744b089551b4e14d4642476f8ede022c43787fb08ea022c3b7886f132e2e1c5d99495188d265e045876f10de1fec0938a2901161dbc4e0886f932e294c437499790de265ca4a8b86932f2d44a49886f8cce2a843338b5110de17cc55e89970c1601b44d394f52bca2c1459d870b25c225a44b5888d11fa12043d7861902aa2bbc289851903761b0c5a580652881265e2f98b51003e4b2c2408b4f0a56272c59d841f0702159a437c66716ad16d61d18a7c8acf533c9f143a38bce47d41d181ac816f177c090845d244616d405b85668edf022c3b7482f8ff628a23b7c1d10cce2a823b5ca5712c9160e12d949886270f5ca7842a581ce04ac093408b8626074c04582a5162a4e0c55b42a58116074c18985831572126c9ae8b391662200438592e112ce25a44b6883b111a231415286a916010a9640085f30806096c21b80cf27da4fbc1528221003e2ca4193832922cd167e3bb8da72576459a2c1d4872706074c55a858307522b2a2c1c25b27060e5c20181d30be620043b5801f0e164b8421b896712d225b4067883b111a23149f782a504422aec193832922ce2b0c3b78d592c15022e0e9831301162c9458a8ab710060e5c91880bf03e32c742698afe8117074c1898199011601b400f81f1166e2ae41fb83510b062ce43df84270c1a514406f94cb088a28822c1c0c3165e200c0fdc5c70bde25d20f8c1d3072e02fc0fd81f1159507ee0e98ac907b6200c36f8abb00da007c21581fb05f30b245c741fb86d60a62045c40303a60c4cae481fb166e2c0455c880301162ce490380cf05522cbc9af895311120be48b542a9a32a04f490386530c1a1efc0cc85e711b2160c05785bf0a82035631d83488117096c59b8803011621bc597408b8be62cdc401840302ce1c2c970843712ce25a44b680cf01aa20ec44688c527da4fbc1528431003e2ca40ff83270116459c46c8b3083f70c4c1cb81fb055248c49d0908f1f86168ca2b93a1016648c41de8427218a2e045898b6d0eaa4d02154c40303a62ad4565825b0ca64654903801f025a033c1cb83491a0a1bb440786bd284e1c0c561877305522ddc8b341fb86260e5c0e988010b3e3f0c4cb801f03f604449d0908f0166168c840882f211e168c840801f10022c342f99342905f57245b58b09167e096c511896510fe255413b946b105d07ee0e9880115922ad40fd8ac0932f14fc9f68a151581167e40085f32b92100c0e9816724622ad412d876b003e1c2c970843712ce25a44b680cf01aa20ec44688c527de0a942188abb03fe))) (q (q (ReplayFast.packedGroup 6 0x9a60b090810b5e168c20f814527de1bd4134866b2a1214841a390d120fe589a134c1612102168c20f814527de1bd40f7c66b0a26140c3b9826882c3022c1c785131b4e1ddc4b2896712aa20ec8b3812d0626003c78581ef17ba05845f841ef8dea07bc33543138a260084211866b0daa1bd452487cf159109a61c6866127660d741ad90d7042a0ed413481570ec6520a156c10112ca25ac42c887527ee23f4960854d09761864059844b0a2613ba0b0c96512da25544628f0b02c22fac1b2822084d72914a5e41ef87661fa2064caa703962b72010c0210b92170c2e280c903de2d445c592cb177107be01081ef259657ea0f7c0c90042170c2e395fb02161b845b940c98042170484795fa8043008406495cb27f6042c5a88a9913d217c40f7849b154a164c55641ef8042032408588d7003e0b840738b510be227a454c93fb25962a9c5528aaf0b26140c556877707ea2a7a085d3fb25960b8407395cb08fa196c08583a10bda183400b80dd27c6007c2c7812d03de2a845ab8b3b2a062d3a0f7c1d5154e1a6c557416197a6074c6324107878a1b4a064c16105c207bc9c19231020e2b6c064811900a217bc135891d06861862135c9552b99046691893a12a46581c0888397091a09ac1564107a4624e8484785a3072e0b84007842320e2460422a40c982c200840f7923115b60b84064805102322b942f993a12a46581c059811125960fcc1cb837f020e2444913897b0eaa078c13986ad0c32247443f88752afa300c1898c1886ff15ac15640c983de123491893a12a46581c088839701920ab60b2818a819307bc9d09231072e04442468191007e03241339181211e168c2d283f305b21f04161951b18b60ef415641ef80420b84808800f03de341c1bf41ef8eda47140f786ae86ff00841709011001e108c9f4837f05ae007c1cb838f1b4e1ddc4b3883b0e52459c09681b901b6037405a4729969e074c561408b8bde022c1c74243a17e090c25a46ad8a362b6a335c1bd0cd61cb21c7cb3b03a62aea16bcacb03a62d5a010c2e100422132146cac5155d0086170802103c30b1400740218ae200841c783e902c20b8407782470d5a20a402882cd275e4ba42b5912d077a0a343aa82d712b223e40f080f921322b720f0d51d03c2061a010c66702c20e3c0108ae282c306c40e581cd02c21ca43d88b9b17621b242698baa8f63270c3d881b10e5207344e593a101661b244d18b4c93971ca40e68b0493871ca40b081cd16a91ec63d8872981de05840e681cb03621ca436489c317362eac2698bb09387270c394816113964e8405981b10d9207345aa8b4d160a27364d08024939707345ab49c38f621ca61708729109b091c07347298ae206c466783e9038e0b8412386ad105201445618acb1ce2167c55d4161875207340e581b105c21ca442686c927064b2c0738bab1766235c5d683f502c2167c5d2484d8e521ec60d890108b3f04e42cf47298722008616680208e372efc6718c008e33203c6be42ad85761ca450882ac891b04441f9819705aa1074249891084d70e5c16c878521f21c6c38c848d04d654543d842d7a10658845df41e1856e54040f082d700e60592117c7552179058e0b18a371d31058e0b1953d1f35058e11781631f7106760ce8a468ec34e8491896072a46059222ac0db01ba11521bfc2d5028a0dfca6d93ef01b602d605a818a8d6326346d38a0a800f3ffc7d982310446414c0038fe48d5f108ca3a8d590d6119d635e89c287eb1d9c626819707ea107416a8381063244c433a86af07020b543b383f50ec250ca417d12b2b69196e2f390890cb50a36a19828d0606509a3cacebb1ce615bc753472d837206f41a393328cd74ccc0258a30892744c4249428d8cd650ca0f0c28d249e078236bcaed1b4e2bf219fc84d0415070603a833e8217108c08583a10792545c0e040e780a2003cae580ef07d2039c2b58ccf2bc21b849658aad154e1ff441492e922221a6e2cf8a9e8b4316844c840e78c221de4ae580ef07d2039c0e585ef25962b9456e8a83105214ac97489cb15a90c0e31d86370f2909fe41486ca80a3014400f41df9046262a028c82f09fa077c13f81c7098e0144a75806d06061a6c2b88a588d370fa42638051071e53ac0e3806d06061a6c207819515962c4c08893a104b602cc396427f898e0144a75838f0b8a0fa427e800f00da0c0c36b8ae315ca1ee420887fd1562064c1f38acf2b9a096c05c895d107e311413f499b96221ff4589427f84fe4d7a396cb8114121ee413fc3e50dba09fa36bc06d098e15c40284303898e248c02841df905e13f40ef8303038e1b5c560806d0ae11b5ea7581c7246258bc52c81c7246253ac0368acb17762ad2181c1df11ae20bc1f484fd001e1844036962f03961de485c913d15322ab42f3906706062abc3fe8bba83bf20bc00781df15b629c416c806d071e0fa4918872d15c620a421c8a11059a0ef41df89e1225a270c36b899a93871ad43938731134f498c0ab499b851a0774a18951c8daf1ff457241df905e0fa427e800f11ae0e44538872d0dae20a497482cb059a2b8c57287fd11ae18443bc83a12bbe077c4cbc27303ef17cc28c823683bf1b045088fff294207dc0ef47f98d861ed236bc6d729ea1fe2181c3e90f7e106c40b860922020c0c21c482f905e007a13fc95312b6) (ReplayFast.packedGroup 6 0xcc0f8945101ee0a8c3178b41163e2d3c1f082668547126c63c8c6b07ba18bc15142a983e2008459842a3993a099c64641f1805a00cc329801f0c5e4654a2880f701c604b490380cf093617bc00785c3054607c40c38b6b21222cfa0f8c1f11649099e1b2880f17dd03de683803281c70bec1544033805a038c007803316ea2c2c58f841125c21c2c4b4888d08a62d3c07b916b075a007a07bc41107ba05848b5959f1681038e019802d05f600840328b750612007c5858b6516e600944a98961031a29da032c2fb084606643de91e90bd216541fd810527c2099c3a64033805a0bbc03280f7062600cc00f802d27da4fa41d993c30b4a033c9f98dd50f2e003c2f98c7b0ee61fac4b289551e162c940718b6a8067003c019835d083e27c43ab8336862700b403288cf27da007c9f791e901f203dc177852b0b860c4c19bc7511b4e28ac3f640f780ca0bbc07b802d0612007c2118032831b42040a2838d066e168c0879149035100ce295818d068e27c4785803312a603e44b08da70a2e2cfc1c7c38d12990d1e0c685f30b8618640118b6b161a140c840814527de0e343b985a32a9e4f0a0c6c02116022cbc2698b3681ef00b4184801f0a56019417785f30b8647a49fe93f10b2a198c07b88f510ea04b40bf8961120224742b9861908e2144c25886b080cb00b42f382fb068e4fb49f49571076606b42ae80651baa29b40c64347868e00b4177801f08a60bec007838f0a562d5401980f907410e3e0108c530a560bec00785e70be60e3c1d080f900662c4412d870b02c210dcacf8b4687430becac485e723ca419c05e83b30c9606e4a3e94c2871f003c1ae852b164a3c2c019851912a603e458d896120ce25ec6d383b5076618fc58b435d8be6170c011823716490d1e2a4802c85f7562407b813d05f6192a07bc4230b1e06f408280df0b5a03da177c35d05de37545ab42ef85de00b41a3801e86ff43545b6435d85de00b41bf801f27da0c249f988cf001e0d745c0437f85de0d1c016435d964e42445a443478a5617bc2e1898d0c32247443a83470046198c5c042ef805a179c1778dd527da4fa41849571076606b42ae8a6d2b2d0bbe177835d0a92007c007852b0bce0dfc01980f923ea2d5a1bfc45319490d763748b5685df007c29585f12b12179c0108a130a920d7484083370b5e003c593840316262e042b4825b1e161d64011803305de256c492851311061b543b784f286bb2e041a389ed16910d1e0108b38866f42040a288048627259443a864c84d31dac6d340c591120e92016c02d018a51441898b0b04d2003c19b819303a62d945a08b1f169e096c2048d3105d22dca19bcac3062703148ca812d240e033c329802d17ea09a4007831303a6040400f85ef0a5600cc1518d31030e2daa189c0c5232a04b490380cf0ca600b45fa801f0bde061c56042a38bde061c5a64269818a474ca948268818b0314585802d15862d9405c8b7517ea27ac25e82a316e6009436e92b28547031456181d31a622d3a062c02d17ea0a8c1898dd5003e17bc2958337001e04040198d31170227c40624337854600b45fa82c50627074c01082d7160a2cac5a685f32586216448e886e855b375400f42a3855a003c151802d157a2b0469887d315910ab615182c515790a8e016802108560b5c55c8ac1156a2a343dd8407055a2adc12d831315760b4c1b2909102c20884564801f117e206c9f6814711120cdc4588d71019e0ccc1514313942a4fba156c5f30f7600b4560802108562ae45fa8309003e1f4c28b84bd1592140c30c808b12364fbc0a288e7177a033c40d8a070ade35c20c3c517097a186448d88e712021434a3f916682c30d9414c40c58f76040429580330832064c30c891b123a23cc42c8875258215342668237225e31da016d5fb004203140c981d3005a51440b08b0b16622d3c5a083e31a620b4c5b987b928a22d0490380cf10260334a39870325462c7a0b0c0c5005a194c00f85ef232a04f40969451240e18340e98193004214ac0c381610e66205c00795091ac6040409487730066354c2ba8b11168e2c9448182d3081255e20b0cb2b16aa04040194061948a217a016c0c503a6064c010806116162cc45a78dd5003e0b1458f8161005a4fba0b0cb751682209453b4061818a05841898dd5003e14ac162800f020200cc5c08b250a56040401985ef25c20184156851d168d0c4e0e9819300420b5c4f38b05165656945aa87bb12a60404019852b003e4fcc1848b3b0f2e292c58c416183a600842f2962f0dea0b5c5828b2b02c22c6497085f3032625941568a450a562cec0f7d3f3003d05862f985e508460c2400f806116764fbc0a281ee818b2b0c0629195025a194c306818704d2007c3998817001e358c3b9916702c2240a134c02107fa203c0794187884e465430687bf03321794a9489d7237e156a062cac3004203140c393ef058a00b6a849571025220a401641879baa58bc00f8acb058a003c547896502c325547858ac8818b0b5c062801f27d20ffc1d9814727da008455c85f30fd22b2478587590046254c4ac851312c223e43f5877318f61f644f282810a52152c2a7844b01f2118427740c580422ae416b85f30a56058484093ef028a168c2d782691592008c78587590066144c4ac80f911f2152c22584ef014e031401f838d030d)) (q (ReplayFast.packedGroup 6 0xb6cac485e7004a00842f8820f1656028c5aa822f035a02f41358b4f0226081c139839d0322062c04681411ed2009c0fa801e84d709ac13980970a420e74361897b096e063c08280750ab909ae28c8022835b2d543dc8b2b0bce4f548f281ad13ce2d3c07c83b50766254c01b801f07ba0654a168b3b08160b4c458825b05862c62117c019041e028c5aa85c700422cac1ee80250be20b6cac486110cba07cc0f282ef016602f41358b4f0226081c13985191f52139c117856484d72cac0f28b5507ba1d64785895312b2256c4b08897110653c458c826b003e274c5ab8db10ee600b459d82fd86ce4e52135cf0b12a625842e387b9032a2ef401184fb275209ac5ab42ef965607945aa83dd0bce4f548f281ad13ce2d3c07c83b5076625643ac889705fa0b4c59d942d006e007a107c019004a2b5a0fac1f50a76139c2b040a38a920b6a00cc0250042073456983d705b656242a48ae301460b0c56880e5073a1b0c00c80bd041e2b74089820704e6280c0c581910282476400f83ad0e7e07d2107c1cd1e1642444a98ad512c24b84572880f0db10066ac485e723ca06b400c8105076a0ecc1db836523aa2b5410780268147073401282db00422b4c2a48ae307ae5624308865d03e607941b8801901660bbc56e82071406028c7d442ef87ae3c2c2b4895b074e539200cd3d523ca2b7407c875900323c2a102c20504e50b6e0129010855b4e247d4427185a60d9c98e426b901e3eca09fc13f05b5090e1218be484d3035c790424383ca2f3a0fac51903e907861b88b88811717c49a1402d871a56e420e893f004d0096012802d0116045e1cd80a681170094213860d005a022c5378025048600841fe808b005a0784ab881171441090e01284e5005907869038024822f109c3df81990dce454468240a78692203c62a408b9a0e0092024c1452a7d009601282ad009200b4012801f08f2022c04a851703a62b02045c049005a009400f860b028e462c3b985370b1211c404585f327da033c9f4830907fe1fac4b4883d0a1e1c2c5038b1c809300b40128049003d022e012802d003e375423c82d68093051c0cc85df0a6e182c32786e5097e166a012c117005a00940d583b528ca0ecc08993d519c600840248b01160a0e3c05382431605012608b808b00920092081c3651175029e23081b8809300b49ae8fc303560ecc08993d519c615ac0108611071e078408180a704ce01242d680f7037a090e16983650d15040e5a68a75298e2cea053d3d5022625ec8bb86c1071e548c0d583b528ca0f4c4dd8269014e46048aa84610ca2012c08182430e7e020c0b08aec84d306ac1e983b326ba41c42d68c5d0eaa101c0b09339168d01269ea952303560ecc089852721ba099c2d69071014e46048aa8651009601241ce85651f521e9c0f2857d15e1099e08985e318ba15843b4961283c32cbc59b82691651045e0458025005a4f54059935d16262db45048b8112b61b74470837e811700b446c80258116009408b85171611045e0f081170326022c065802104d6099c05c88291de1099e5978419073620a416282cd29b2099c1da863e84d7045c012808b0a2e57b20f0c0250116263208bc08b004a145c5604025804a045c13881e0822f045c0128336822f2ad4012c08b019600b40128193022e10649b3839b10520b1416694d9001e0ed41a3863f074a099c05c86dd1dd61cdc77a4267967e09ac58e4117804a022c01682d703a62d3405c811716aa268453a4117abfe206c36a844f055228b46d34025805a022c010802508324d9c1cd882914660d7416282cd29b2003c1da83d30c7e093c1d083ad05de106416282cd073620a4a6c83b50c7e0f4cb1a875504ce1f32012c02101162ae40168ac115960fd4564802512a625846d381170a3a2aea1facabd07ba00b440d844f02c22aea177cbe717b62bc40f282ee875b171c2f78009045f08bc30c43a197d62f744ed8bcc86bb2f9420c839b10520b1416694d917be2f3c1da81e50c7e2fb4177c36703fe1eda045c08b05de2ad219bc1d316090bbe0108b0103a62c14138c39b105253641da8419058a0b3457f8ae71d0a0bbc581408b8042022c1ae83370a261eecb1784192bf600b42ef8021073620a416282cd29b2003cae083b51d0a1d4412783a103260e947ff8fb303ca09c4574825b05c90cde010808b06ba58bc20c802d0bbe00841cd8829058a0b34a6c800f076a3a1412783a103260e94007802d2bf6177c01091bf066e1b6c4b289552c421d543da873d1ff50e965a3826b16490e8608b8ab715662aec4b281e509f2291491d8d9886bb2ce41a3c419073620a416282cd29b22c9c57e83b51d0a2d24177c24f13b503de28c8b3c811703dc16b808b05de00b40108b2b0a322f041bb84cf012e48ec5c781e50e6a3eca177c08b0a26008452495fb005a177c0e98ac9022e25944aa811b8236280208bcda715760514840838d0b5a0bbc506408babf617bc016835d157a2d541a390830eaa045c045814505b6163c11b8b1886bb57ec2f7802d03a62b241ae96210eaa045c045814505b6163c11b8ab686bb57ec1a3c5ef25f90c4e4be8b6c85df063c51381088553074c59d42a3812e1b1412c90b7096904262c781090315045e08b84650ac9099e4a98961151d07c61b3914681ef58c4016403387aa0582016c2a9005a) (q (ReplayFast.packedGroup 6 0x11f686e8f6900e206e2232c5ef001e46540969207019e03343818d630ee611e44898bd117d22f5c12d84bd08c911e645288a7107a2424a76443f887e358a23bc36507aa42bc8f480b301f214ba227c0d7089d119606692070e062c82230c7b90eb2496a216c8030859115e25e897e88ab1d644cf444f8bde04e41c9886704e620ec239875f21b110b6216844f08e615e49f5850e889f329c639825f18cd111e39d85ef088e241c41e887b0a1e11cc64844478bde15e48b384731925110e25e8bbd11b6297a133c26727a910de29584bd0bde1eec45b88e9120614ac42384730fc6571a121c24317a90fd607383ad038e2e121ebc77507490eb6073800f17190eae15f80068103029404043a78f0a1f2c02c43a587aa4d120f8c2d303e1038635c80e0874717343e143a1ac62278a045c5c50115081e1ea8206871f4b2c32d42a582ce0a921bfc3ed0b690a0e001828286bb181c5b343478b9a19621a1c9e900350cde1f683a2866b06644fa43058efe14f217ec5a700350b6e31b844281cf0b84073405185c20142093c167024d0a8e0b38b50804b131c527401987ee5242004c2fd159d001e0048007038e0a8a003c0090032001c671842b004a0bf438d400985b6071c00c839b000e4d9c00482db19c60084afd8ab9159258d427687550ee658844a9895912c2225c6d88acb0dce2aec05582cd15650b6e00c82cd004a00640038009004216ac1cd88290d8213b456681dd02c61a8404782c50435002600c800719c60022159c71f20f2009a003c0071616001c159830500320bf41f6882908b24ba416282cd00320e6c57f8b1316062b9c2cf836703fe0b6c00f430580422c0217ec1c715690b6e4f08fc68567001c151c025159d001e003801905460fb41cd8021166220a416692e92b6e2bd44da8b408547001c0128add038e2b0a003c2db000e170c00c802500420e6c276963510521b043aa832b0cee19e415983ed125211641628e7107fe0a8c18189e103ba2bec5748aeb159a2bb43dc83e50f9a096c0ca911a8567001c00c963505b620a4010839b0d820cac33c86710c7218dc3aa85c3085600940b382fd07ca1f344ac88f9060a007c53882b30b860f94b1a87550f9a254c4b0839b09da1dcc11783351b62071c565433595624e7456d43058b8614ac7ff90531f660dec2a742fd85b6009413642b394e21b04414852105661d0216dc00700320b6c177c82326c658bc1cd84ed0d82090434f8737126d0a76a2e835a840b58bc411867308cd001e00c8025004200241f68205125220a416282cd082a56dc1cd82fd04e60f7422c839b05de007c4f08fff1c6238bc0038fe515da2ba45668afd053a0c9c12d886903690bbeb0e83050eb23c2c01b82ef12a6256407c8961112e47d436b80ab0bce2cfa182cae31702167c5a342fd800e2baa102c019004a207c9fe90af0af64d8c2a482cd14ba1cdca91809d0409002600c8829073600940108273045e002416692b5225a07947d942db803258bc06583ef10520e6c0128021045e2334166912d2b2607947cd8ed306ce2aec05c8b3e84db2b8c0e38ac8845f2b4c0fac1c71571001e0039640811b040401b404d83fe3e4200cc08d160a01340fa808d00320b6c5aa822f04da2d3c08990e72342112c059809509b509b60128019011a01340108ad70bea22b4595422f83ea0094046804d16aa4d7c4ad88e10dba0b6c010826d045e2d3a177c51b0b2509b6136801f26be256447c89530f721714295859315ae2cac0ca8759099109b62f785f51835083e12d827081c31e2423b80e1096901360fa808d00320b6c012935d23d242bc9f880f9016601345a7820f04e609044d486c108ee111a026c2db215e17a41fd801927c202a4a9188cf016647a408280f926ba008402687bd03ea02340cb802515ae2cac5a7820f04e6206c3608fb31e4207940d98aef1f060e7404b8259061e0592135d0d51ca626420fac08d00322d32055c3dd03ca0bf2046c0ab004a0232055c1cd05de02ac0fa826d05b600943088ae32b9a1b744ac895b12ba257c44b888311c223f44628305066a0e740c5818f0226025c56e826b04e50cd61eb865d040e0dc41d58ad501f227f2182c3d7029a081c56a42ef815607d413682db004a4d748f490af15ba03e4059820f04e60bbc1828ae5080e0cd404b95a2866b0f5c56681e506e210c4460887f112a0bde17b827685df47a40c089a884db00940108ad284d7146c2e2844d13aa166426b420f8b8a146c226820f123a18642cc85970d1d083e46e88750b3907d60e681f48157073416d820f0226468405981f5015609b40128ae313425732117c11310724682107c1cd003e0064012833501560b6c01085ef03ea2b4c56e820f15c60d0c011420f900e42bc1a1936301661b54424420d86e20eaa103c4012c5907d600c802515b502ae00f80ab05b6044c00c8025004218440e68ae526ba06ac8d08adb15a62b8cae683b5076602cc36e895312b62fcc4b0888315a2288c22b8ad50ee60e341ac820d078e1972055c0192bde007c0128c27004207345728adb15a62b743dd852b01562b8cae687590dba008c4a9895911f213242a583af09a253e2055c02500320b6c0cb86110f7a17a41fd91e9215e4f8408280ab0482190c2a0860e835b53dc2a74019804a0064051cb05011b073456740198032) (ReplayFast.packedGroup 6 0x40429582950a9e1ddc47a889f03b60be20e0c24d04de032c024800905ae20043dd93fb2022102430b8613084a2d3405c81c10612007c0bc8b4f2bfe1cdc77441c18092002416b852d0822096c2128801049a2d343dd93fb0812184c3fd81c10d860e74aa682f102f208f400f83cd0551070613782cf001301241268127038200241658a988013070420482cb1a6200220e0c3dd00920934093840903822a945498af726ce0b3454f8aa709622a5a0e0c3dd04de10241f782c5049a0b843fd8e7126ce0b341cd8d312b2644b40e081e5038e2adc2688aba849b102402487fb2c5e1bfc16b8801160a1024024962f2c621fec37a824d07664fec80893e9003e0b5c3dd86ff093e1d541e985e50c261854170842505e2064c080852b0a9e23d447f88f310c212ec0d180b309ea13cc6f385211782476c23e84731e6609d47aa4409809227040248445059610244cd4445901a2952204c2cd058a01241cd83dd0ff604ac52c8a3f04b6064c0e38a83083253641da863f14f2102426783670a662e0221fc38d053e4902195c32b06061eca1bbc6c10a420ddc22e8539095e01ac2ae91030982551a0d7d1771dfa06ba21ec01d0bc110ee1c6829f0f6510b65508801155d10965408aca85e32d3c4008b74852b2d244008b3a82572c9c3fe8b24822f035c59240df83320fdca65835101be1112057cb0b03ca2bd2024c04902560d2421d812b0ff651cc368895706921af40248a71087e03343878d630d321834317819908361efc17086110c2e0b2c22f935328ae481ca65839b022e003400e80af059a116c475812903e64e5c50f8fa90b7e0bc42f5829509e22bc404e902b1d621244822430596ba076a095c049083604ac48b912f199d04ae182804914e2007c165841b0ff62b8c21283ed08b20b1416692e902be4c7c095442587c201241658acf05b61fec5588193059a0b14053912d15a2133c56a430580920b2c3fd819503960c141f68459058a0b349748a9f155a2a6454d84db152d0c160e3819500920b6c16587fb04da00241f082cd058a029c8968ab7099e2aea11acacf03ca2b320e0cadd159e2b3456a8adb09da2ac2095cae315aa2b4454a8acd159e0f840ff81371aae133a053c787070e106c11a92e928a641aa024c7fb009210b418294730c1a358c066842702561dcc381861727f64654903945127d204b40e09365019e007c59d842515de029c2728315088d0c1621680490ff60c143c1864109ca247c18a801f0be2039464c86bf15ae2cec5828b4f169a065420780d705a60f7412d852b097a349c8e1442d809210b43fd831528e6247c5078305003e1904095861703a61192216c0490f06190448f86bf039a028c56a901107973e343aa84768093012422f80492b950b76161839e850f113422a40498ff60b8402482c3073a1b0c143801f05ba1b443068d63019a109c21f895728ae465490387730e060b24053812d019e03cc1fe80e327aa111c30b85ef08590b763fd804905860e74361828703020b740d38b3a85bb06043fd82e120220b7435f8617003e113c56b43a788f64b9c32187ac85bb1b0c1ce809712f61ecc0c78113043e120c19582950e21029e1a486c3073a025c14a80a70e210a1e3c287b28093012403689d3059d086602c870f050e182436086bd087a0e9a024c7fb009208649ac94ab2022030c16742198092086430b801f0ff60b74a398d63019a038c8ca92070ee61c0c5c7812d019e11e216ec617003e0b843fd8611202219742f380c3055a028c0f28fa90a4209cc1678d1725ce11cc7d14219839a0b740718218852b18dc29083ca8093007c3fd82950092185c8088b8f232a481ca398d63019a04b406787730e060b7423ccb3b084b17bc23c8b1885bb200c0e98ac883b70d9c0ed42958ff6069a10cc80315c5069ea33870f12660e343c3842126b21b644f986bd05b9041e5a38803167501261708049020e2cec0c0c803039a2b8a083c6110cba185c17087fb06ce060415f8d170e2e35f42d182ad014607947c98107124e4ffc77f8faf0a0a3e8a083cd170f361e846be85af0efa1c5c15f829b0fc2069c10c85270e6e0a5408342ada2ee3bf40d44295abaa19f40479242820f232c0838424843340f43a082270559069e7eb8fdd1fc2149c39b8681090a339c7ef41818c2219741b382e10ff61afc0c0865d03fe0b3c86786491f81060617082cf0c22197430b87fb01ca098c0d381cd169a060458c41a7859e039413186110cba185c3fd8adb15a206060ff81810d6a1cf410c8fd6830306041a883f7052a0ef428b84a5247a0a3c92481a7030a1fc476a84d51f91145e86782192796190c31b8562894b3f5c29395d50e3e0614ae79066852b0d441fb931f052a0fdc0cb828f050607e40d3863b12a10a567eb872b0fee57542d1870083030fdc9c681810306069c14a828f2baa1c9c39e87528093065c3df87fb28e60d2421391950c76129402483d107ee0b3a281c6cf0b7d0bfe1ee81e506ea0bfa277c2d304b607940ff83671aea4e92276c3dd09630794258420f87ba083a182c28727ae0ef41d9830510ae543c36644db87c2133a269c5ad0c41134612d88b2899f079412d87b908120b4c1b393910f8e4e9223cc2d306ce11e498444cda8e22642264cc0703ca2ffa25fcee503423d4225bc24701cd12c616983670c49))))) (q (q (q (ReplayFast.packedGroup 6 0x171c3dc80230c322cac48d891d02224e844798955122202cc3aa94fb09961f22012c07100ea47ca00ec01d010e2b2400e80870012028cb1782a3004a2a4a051c01d157a021e0438107058a04ac0ed801f00a200245928411001e0b840518aad024e310c06190b90bce02f40c38b4725c22c448fa81ed12d21c2c2c193e28257002457181cb004a2ab2083cb55010f00240be8051010e0f2c0958107154104ae004892d000d021e043801f0a9208d2043c3cb001e00240958b3b1886021c550412b96320f2c004812b0e164b845508969047a4fbc41e816f16990f2e00480872b950ea60048ad3152a310c56a417da66e208c003817c803b01445c08acb16ae0ea4557801d024d0ea60049337000d0dfe0288b4882130e340844355824a2a6454b849d137104260a2883102110d3606d951685fb2d3c1bb8b4a85f30ddc1618b4b160a059c57782e3014201fc0f28e7a85e3206c0be40118716004437e93b285df2a4455342b980120eaa152c0ad162d0a560a286b284d70d545aa41db9baa0dfa0c3c4190bce0fb485c91f5122a10d2095c051020f1524093408b80a22aba043c6a9000d0146004812b00420afc004812b00420fc404381070c22003c02880e720b6030c1359383101e061c56d8cb10bde002456e8ae30a561ee404584bd123638bc47941878256039c0838087001e1844004805120b6044490785a314e64e0c01083f104d6030c2f784fd039a2d345aa8b4f167614ac09c811882570a5404381070012076c0958187000e25c404381071655061e90380cf232a04b4043800f084e183400480c300da0fdc49682a3003e17c434282fd1742061c5d14295810e041c095849b03b72ae40e98b2a8257021c0838b2b039a2b4a043c087020e4fec0958087020e00240039451101e341c320893d05922e3c0ed81d306e22aec5f78ab683b7021c004810702560d240039451240e341415c82c9171e203c6b187730c820a9437987030ca6341c00f80cf1676076c0468b4f052a2c620edcbd903b607fcace40238bde002401142a59592074c5aa42958ed207fc7f18fec8257021c0839010810f021c08380090256572c867800684d706acae5412b8256041c00495cb039a001c56e864101862b8c3e98ada8257041c004812b00da001c22f95ca849b2a845a789ad167504ae0958087810e117a125cb43154104ae083801f0bde0024ae580070186433c64c8095169e14ac011861916aa2474403812a810f109c30682e10f7e0024003892d010d08f600480c3000d08d600488d700da001a0fac38705c63e6a0e3c009000e2a620c0c137023d056e20d88132629041e16582c502b629c400f83ed059a028c40b8107069a060415185e7035e55b44d7815f0012072c11a8ad5026e3d9a0c0c0a3020e2a740ad83ed059a028c40b8107069a56dc0c041ad954a0ddc5514181abbe039400492ad1e06079454c415b82b6028c22f415b8146333a083c00905960082051c009004b0b2c003400982b6002405180250ff6041c5429493292a1d9c48c82a5084a0bc42168397124652fc00f81d3004a10940c995fb16ae2d3421b8b4a82b700944e080098012028c0ad818107522b4a0c0c1ad02b606020d6c15b0146009456b40a3814606c401289c1020e52548084107804a002459588011671028e01280a300da007c0d683a9057e039c37681f50a56041c00484fd0bea06c40e681c716aa2d3408cc1950b41028e0d683a90362009400481cd2022572c05181c727422d545a6811901661b7427e8051020e09aa0fac02516e6200c5a741c7804a1b22083c025025a04e43168106835b009400481cd165500963fd81ad1316071c0d6962f001200946988ad2838f06b43fd898b035a58bc01282cb001206b416284fd07364d9cb178b2f03621fec0e3892926c626a416682ef082a47a48578737003e2bac5968b29020a548c0ff851b0272085c0b28f6a838f00240fa41c1859615c20d6c1ad03820b2c4cd41c1838206b4123800901ce003c541826f0ae2071c52c41c1835a002453d41ad838206b2012c009153a009459741c1a9d612da0d6c1ad02b600244e341ad88b2056c00480ef045d056e00487fb28e6003a095ce0310ea1d540d640498d7610ea00ed367211219ba004c0490ff6002400e812b02fa2702095c00902560b849fe86a90ff64d8c0ad801d0c2e01243088a7f03820194161865d03ca24e20e0c00902561aa4024801d14fe4d7417882410d6a42bc05991e901f21fec34880a926c61b8c36a8e030ec61d5431588cf07f61ef40cb86150a5a07049f693ef003e0a5429583cb0a9e23ec5a641c18ff610ec21495368257007402489c0803b00243fd801d025605f621e8690825700241f687fb0092007497482cd058a185c1708a55147e04ac53c812703960dd40ff85e7122a2a0c833837f049e03e400f8137023e229c429817d00fe290c1bb852122b63daa00ec00907da1fec162861700920b840d58e71059a0e6c16584532b6e0704b1793630d224ff417793f1048229744d48737002a007404e8273003e3ea410b8165049639d411a80af0d3e2bf45798aed027211343bb8f748383012417087fb147e04ac53c8649150607fc1b38da1041e266a004c1c10092002416b93fb2022102430a87fb084a29fc03682bf0d461a741aa801f0a5a1d542d182f12102) (ReplayFast.packedGroup 6 0x2a6402889b7155d003e00782c3000e00740ea81cd152a003c21593fb00462a940088aa706ee2a8c239856b084611f40268a9900422a7454b82e303ca3e8a011c01d0856001c9fd81d500222a9c2f1804d1532008454e8025155a073454a800f00a22abc20385f30012273436e935f0166254c4ac895b0352258444b888301f2047408693470fda288c10683c90ee61c0c54f82ab152d004600e842b03aa001c0268a9900422a740128aad0b8e0f540e68a95001e014455784070be61eec9fd80090a563c2c01b802312a6256c4ae80f90686258444191e501824d1c3f68a2301661dcc27d8a9f002222e454b83af14750136003801d03aa008454e8025155a073454a800f08460144557842b27f616f400483f7018609841a18023154e36ec0a186850372098c2d8812d029e0f4454f82d1020500860078009057e0082012c01d0856001c9fd81d505de0b8400e842b000e4fec1fd85e923d21ef40ea81cd152a003c2118543070603c40cd83350a922dea007c01d000e075454d800f155a171c0128aa7003a001c0ea8051155e17cc21593fb001225d40fb81ac804b001c00e81d51536003c55681cd075a014455780090fcd003e00e81d5000e07341d683d51536039c0288aaf0be62a5421593fb001242bc1fd80b3001e2a640b0825b153e107c970805b12ca033c43f81b926aa1ea4544400f803a10ac00386a927f5001e00483ab003a0024003806d003e17bc0e98025001e0f5402685c700c201c455b92e112ca25ac4aa88fd1e162b0c0458ac10c32171c00e81d30012144c08d408b80e2002400e81d300c2001c036801f009a07ec55b4071809a00940078009000e433c0618071163e1f4c58e40718012001c06190cf00c201342e3806d003e17bc038897516c901c6012800900c201343f3800e80c30134012800f003a0024003806d003e074c0288acb219e030c5ba898d0045013600e8009000e01b400f85ef03a6013403095fb15922adc1fc87e912ea2b02030c04d0012001c036801f0bde433c06186a92bde2c944ba8b6a809b0074004800703a601445c086a91595009600e8009000e01b400f85ef039a10ac028861120b61afc57290cf018657bc4ba8ada803b0094038801d033e2a1a012c01d033e01c46678051051a07440c9800907ea2a6c012801f00da4fcc54c8061153d0096038801d03a201440cf828d153610441fa80e727f6333c012819300120234553882905960b3454c8a9704b607941748aa505c6022c7cd8387153e093c026408b803a01c40e88009033e0fd4012808d154e064c028828d1536104466793fb05962a6412d82e9154a177c20c91bf059a2a5c0f285f307ce1ee42e482e705ca1b54059844109e501c615c8009000e0b2c00e8009000e01b400f802507ce17240cf80510c220b5c82d8b19001e02345a792e100e2259437c885912aa420c3aa80b703ee2f02038c009003a01440cf82d7000e01b400f85ef0b92025411b4025803a00940e8819f00122ab466793fb07de1064038881f27824d9c15e82c101d2564c1aa407183a22a6c073819f27f6333c20c83ef0012207c57b936708722a7c092849d07322a5c1278a68804b007401282b90012001c0cf8611001e416c1368291045d0096004800705960074004800700da007c2e4819f00a218445aa82d720b609ac40d8b4f0d3a1a8c080852b0b461d542a7908111ea5314154401d803a01c4012808b058a2a4c028812701ce002414680e9199e066420c91bf10520b2c1668ab51566079461c80a3003e4fcc3058945157626b456140a395660dd455a81e50cbe310c56181f51575022e012807127f5009601282c5004a01c400e80510012028c095812701860d340108b2b0116007c9f9860b02a2093446382c681170024028812b024e030c0108025165601c400e82f904950096038801d00a2002407381070116049c064841903b6003c0c391bf003e0f840128c43054a17c42e3800925c225944b5895511fa1f3c30c86d5024202b407b4025820e007403880c900a2022c09390b9017a179c8fa80e7030e07b40128419237e0fb448a81db05be05bc289851916c6512c22e8731096505be0838051003a01c40458b270192076c00f85f1001e171c0048619123602b4166889f06fe060457e40c980a2022c09383ed0396039c2e3800915a62b9456883e102de007c970896512aa3c2c3e680c90eaa54344cb416f83960144572937d0751022e045816f02fa076c00f8a9b0e1602b41668a9f03e22a5a045c17d011642e405e85e723ea039c0c381ed004a01440ed801f00122e74056882906ee0b345d38bb71732093c0ff84731fa905f604580c3038e2a6c54a817d04b60024526417d80a25782045c16f011608d400f8aa50686008c55395a7059602cc4e68a9882df039c54e41078146003c038801d0012041c0b78aa1047a007c9f98b3b135a05f211ec07102de0074004865f02fb146417e416f85461542083c1070be62c6400e85c7001208da095c0711541041e0288b568147572c038c009000e0b2c0384087884606e40de80db01ba16b42d1824480e3007455e8009000e433c043892d169e030c036801f00a22d5c56b81950b3e2cec04a8070810f002400380c300da007c2f785c700a22d5c5a68975163101c6004800700da007c8678b4f0a56030c5a683f70bde)) (q (ReplayFast.packedGroup 6 0x2dc2038c39d0ff1019623d8695074d016ea5f85268057001c5be80210056002402d804900ca001c5708b4502721ddc7c689130eaa22848f4889512e5016e40d8f8d27ba09043b186e30d6a10ea024c2bf001100ae0038b7d000e00243c18b7e8047230c1034009801200ac9cd8b15005615ac011867f07da395496693b7229e0e6c082841522ea0b2c166852311e1008e01585dd173e01242fc802300564e6c0048b2b15a61ffc06b897700b62ca4580838d00564e6c00483f7061641a40618351219e02ec00b8b2f16620acc50e8b2d089a209c80e4049805622bc004939b1671008e01588af2736002459b8b3926ba250440e90af0f762cc4569936309d2189c059852b0daa008c597402b800e2c8c004802b038200da015c02b00e20e5c91893a1017e02cca2c8049012b001c5a98b7f16d22c3c3ff8bf2811b11347f74071800e002459a402b800e0024015803700920e5c088856b168a01c4045c761031501c60038ae1027217ec1f980c316d206ac5b8852b023101269c18050805702b4004803707e604446da89110c621d540288049000e2d4c5bf8b7107b61ffc2e6802b0f9901261f98111071a0b5491381971cee4e849188288806f001c59a400f87664f0a004c0091356001c5918007006e100c00783e1001201245bf85f90ffe01c40b08b4480e3001c3ff93ef019e4b8402d8965161e255486780248093001c17087bf01c651448ca860d084e203c5b48b45025a515c6b182d306ca4f543b980df16e20ce4587875910aa228201bc0070012114c5a940259e162dc2007c0070012003c59289411645003e00489ab000e00245be8d3116a6001c7c693dd1036090435487550ec61b8c5878049006d00260048025001e022c41391750c4e148c12885ad04ce0e244578add00e22b64a668ada8117001c570800f811602340038b2301160094004800f011b209c8ba82510c4e16b42918266801f001c08983e1011a2dfc3ff90cf27aa2c3c059816117e62d145b4838d001d023600384050dce2d148678b0f04b6035c04a408b8bf6065401280090f72022c046807101462c7c29585cd1e16254c4798827097a189c2918b1c80e31fec3ff862716ea148c29280e514822db41c4807116c5028e046882701ca09a2046c007011600940048b7116462dfc3ff87e68117001c0128405001222bc5b88b2301161fec07280d7011a2da40618b0f04b602540d38b44812b06541f087b905a60ec41c9408d800e035c3fd852b0bf6065425e811911aa04e44748b45085e0e343c385591e1a1c0c2b785108117001c2e6852b115e10142fd819507c21ee4785895312be218c47988c5074a2be41ce80d7132212f41c9812d16d22d1406184210f0e0a7458740618ee60182012c0090f8a0b842b5802501160fb46718819105a39c48a7839b0e7a0caa045c025104e45d4128862701ca16b4291826707122b5c036cb1916962d345a7844d01ae3c42030d3d50356044c09f855d02920624034890e804b001c00483e10f8a0b8401083ed19c60b2c414892907364ba416683ff2b6e19240128c09184630146088bfb0e0a1d641b38d7909dd009617083ed2b6e06540038b2316e21d64012400f827e1bc40c54009800e0184004842b05c22c8c0078b2480c301b40308ae3104e45d4128862716c216b407281170a46099c5b58b73071201c62268f1080db0184004842b05c2003e4578821215e47a49b1828b001d01860038b7d000e0024570819500c22dfc3dd8f8d27ba206c12086a90ec61b8c5878049168a04e43bb836509ed01262158049059d018600386b710122c3c7018755123e00de23b8b448047144c2e5894a8013008c01b8b250012008c01b83ed00a220b4738806118261c2c0f882cd17f901861f6882d1ce225dc5a34051800e2df201bc3ed215e47a441182cd266e02cc07c93631ce21b5401b896f000e30cc62b938b18dd00de8f483ed104639c470183070f7a065c857936305160f441ff82cd2c5e4cdca91821712de00da026c977160500de00391e907da208c73890af266e4d8c36a80f901660b3401b8c0518224e2c5fd40379046380c3aa933707da0b849fe82cd03e639c40ca8025800e2c3c5a28af907ba13ba011c023004a2d54410862a804b001c01185491941008e0048b550fc20b842f483fb215e47a4010932127c202a4007c82126c61b8c701867107f61ef40cb82410eba1ad421d800e8023096c5f1400fa5525862004c0070012003c22c962f11be32ea007c0070022001c00483fb1516328c95780bd132500260118009001e1fec01183ed1ce2065c3de8e0326c642bc8f4830705160f4420d896f0039003e00385f701ca008c1f68ce3004a003c65d8c2b196e32e4520882d032a12f42e5852b1a6e39c445b80d1191d003e40c800e804b0fb407282e10ad6065c3de90af23d24ff40828823059a4cdc70193631ce207cca91828b060e05941e8841b14823c0c77d802502721322012cc6303ca30fa011c021115e2d5a010c00716a500760038b7e802332844578ca4801f001c22c8cba8013001c5c0881916f9001e003801d03aa0734215800927f62a54007801f046a4fcc305810b153e2a741b28011153605441a688c701824ff48f28989155a03e41d18aa6802300740ea8007001210ac007801f046a042c54e81cd152a4fcc54f836500da) (q (ReplayFast.packedGroup 6 0x6065968b5b1e162d820bec7e3067505de0bb8fd3044a3e920bbc233045a3e1a0b7c07506c219a497341698b4a492a0b2c3b3290105863ac88c882b3035c83d899082930c3c9c64143977a26520a0c12d2ab5043e2ee8009021d04fe1f684b8825725dc00f4127905611d2090c4f92476077208fc2c501d1046e1f1937304f9046695893891cae48ec114411390ba216c441889705ed043e962801e821b00dc1ba80c8820f05b4793817680c30184028803701e2041c07490af016647a407c85e92c660b0436a82bd01924e2c06f4107820e042e16680c8820f018402890af016647a407c85e901e200dc169836701561a0c06f40ab87ba096c0f2888104ed018608280e101e2102c0ca803707da1ee41f081070186018400481ab01be007c07187590156391c07382c50bce0b3407481af0192528427740ab85a6254c4ac88b1112e096c05580e905820322083c10501c203c401b8133058a03a416680c9023e229c4358990820b19fc20c81051baa4fcc3058337121a06f4003812d059603c4073805101be1b7416682c50cce03240748a5b006d041633f801f0012030c16280ad003e19fc08280f101d21ddc38595211132259c07188a3259605a401b4105803e00240568105265a0b1420c867f26a6183400e4105a3e6033c8ca82cb058a02b400f867f01e2037c074801d04b61ddc5f14103818603c401b8c43003903de16980fb2ac9006e255804508d9001e003801a81e3001c5a240e9800e2c8a073c00716d1038e0038b7081c3001c57040df800e2c3a068c007158d03260038af88187001c55540c1800e2d7a05fcffd044e3f0205ed053203a122481a40bb818e511a05bd0251ed23dea058c6030a3d004e30391852362004a057c00716a62d141b28b3481530a7c14a408b9ed243748ec9533031101662ea80b926be1b7425e895b12ba238441f84df25b6068a016c6f5093e28c45029332804b001c0328b7d0f7201845878b35151a002400f80b116d2179cac4808b00b22dfc3ff85fd004a254c4ac895b12c2225c44192e1268e2c8c3b9830901520e3411c8747129e02bc0ac802d0c7a128c36a855d238101660038b0f0012016400f40b1800e01945be87b900c22c3c59a8a8d0012007c0588b7f00b3194c4e9880f09862b845078b2300b22d140ca825b01ae02da058c0070012007c0308b0f00ca2df436e8b350ffe4d7c4a9895912b6257c4b08897110623149708b23015e081c5a240a9800e2cd45a28365015102be003838d05860f040f08af880cb47a4004801f0bd222ac2a480070012007c5ca93f11f1a26a405887a7030a149c0328b5e8117044ca2f853703564f54a8980af076a02f40458183278a261c3cd806b0b1902de38195b0801f002400f93ed001e4fa2058c81b01c20902057d5890312479405e81408153001c59a8b5316fa2dc4a0885688147001c59a8b7d16e20e8c5a2408b8bc6044c29b93d5144e1e3c31e818b0296157203bc4e72509019645a8065207a125480b4065893257da030c2cb004501260038b3516a62d141b2806080470afc004801f007a002400f80230f1a1e1437583f70356001c59a8b2316a62df45bf8b4516e21ffc84840238012007c4d980e50012007c1a88263028227941a98009003e0d4413181410b1a279414083f720ce008ca3c806b0d52063c1b1894f035603e40248061800e2cd45a98b7d16fe2d145b887ff07450126004801f06a2098c0a0828107ee279483380230b1a26cc03b806b031e0e7440782190f56312caea865c804b001c59a802516f9008e087810501610026011811100120e5c02493a12462423c2d1802b084629ac838402b8092008c1cb8009091a04442b5808a8047008c6278023005617740308049173e209c8ba82510c4e16b42898267166e2cbc5808ad3165a2cc43dc80a28057008c00493b9004622bc2ee8b9f104e122c12886270b5a148c1338389009202a403080af125600ac1bc806516ea2d945858b410ffe2fda032c56b0a5602ec05b80650ffe0eea05dc52b017e02de58980b716d900ae2b58b81168e00ac5b08b7316d62b8c3bb813903d23da42268f74815f012403080a90046209c24582510b5a189c29182670712177445780090ad60e341618065055a00ac05d8b7515ea02bc3ff83711f3502ee2958379017602dc5b680bf88e61ffc81a40bb96122c4c573844d0ffe0dc47f840a98092008c413848b04a216b4313852304ce144c2ee8b9f00c202a45aa40b78b9a0a1a054c7b9169a2c1456b8b4f1696028e36e85d1032a110a030c417004500ae5b08b7316d611342399008804700dc00482c5000e008401580230ffe1fec0308009168a2dfc15f8d070e320b0c68b8b0f15c216b457c87730272244c450889501561d543ac8c5d16e1008e0038061004200ac1f08009168a0b4c1b28049161e028c5b482fb15c204e4acc8b7f101e345c3b98022814710044df4061804200ac00480610ffe001c9ac8b7e80c3001c00480a3058606340109359185200ac1f08ae116fe2be42fd83710ad210c45b888bf12c201849a340a3804200ac003800926b206341f087b916d22b845bf85d1032a17ec0518b0f0dba4d7c482895312b6218c4b088e1268e12f44798bbd0a5215b45b881b50bc6044c2808a650ac1028e0038009031a2b842fd81950ba21ee425e90cf25ee) (ReplayFast.packedGroup 6 0xd3cb1e83b9071a016a085c10b27ba176c013410ba7ba009c079881b01ef430c1db80f68213206c08093dd01e61af439e86b50d86055c57b82cf004e0f142ed91f70da504063ae87810b4a1f5a07dc6b50d7a03cc40d849f26da1d741db89a681ef1b4c2d7862281e71c8c07993dd004d03ce39591ee81b702840bd40d18d6a1e2c38a82150d49031640e87651f321b1cb1f82010c4d008e9cd8022816b07240e78ab0814f11ac7ab846880c30184013c0270596009c05a802101e2029c1b5815a814f03440538027016a031400e808701e20afc01087ff08020f64a5280e8818b031415f80e8818b481c0679195025a00840788d05101e1c0c1648d6301921dcc08a40b5816a0ee405380c5004e0fe437b881b0a3a430a062c0b50042009c0538051018a1b7c01b80db003a1ffc06ec2bf059203a41eb80c881b70314a2880a6818b0ee405ac2cb004f009c1dc8027016a007406180a7083203143b980db04fe0b3401b80df019204340f2838710524ba41da82c506b20d6c958807321ea06e206dc0a70cce037c01380b5003a03c420680d101861eec1f18193006e0b4c16680c903ca03dc44981d31161031608f82cd01be009c05a801d0822096c41480a7083217f43dd80c301a20f8c0c980c9018a03c41c380db0fde04644b2896712d207f444a8835107622341688c3529520d5c00f812d212e038c9b380510baa1b2c01b810d01f60bac17f87c72ca6048206dc027016a1c2c00e40c584b617f40ff811a816b117c0534027814e009c4078349016a0e5c50840b5814e1b4404387c5084e203c30687f50ee603c468287031a0e03a406f803701e60c1408583fc804f037c05380d1003a1eec2fe80c508460b14010812b071a0b0c06493e9003e042484093ef01c6168c2d780dd01b6173c05a803706e2079408081790226039c05986db1e620ac4344804f004d02d60a2838d016904ae06282c5004203c4095836b03b504ae00e80a7018a0b14010808701a203c406f83e30ffe0c2451e40c581a2037c1f180a7032603a406280e702561064698839b105210e40288667059a0ed401b80c90c7e03c412781ff06ce133c7e3412b803a03a420880df04b617f43dd8021025603c404387ff25c225944b68835118a10c41928323023504ae00e841104b61eec09582d1076a20d43f48965138a0142095c38d028a107c12d801d0bfa353c1ad81fd0ee6046e385811988221c843f740c5803a03a420880df04b61eec05380d1098e174c05c80cb023603141cd8118818b007407484110f76037c1f18193004202547da9399010e21f49f7838d083e0514062411b803a17f43dd80df0daa1b7402880871036351caff89f9006e038c0bc801e814f03440708779014e039c2e9812b003a1eec209905b07360b2c06f80cb01720b1408f825b02321b740288af7010d046641482cd01be0f8c0c9929302360b4407c811913160fa4028831b0eaa53e208cc0c901be00dc08c81e505ca3b3a0edc2c30191056e16480c882570384095840f01a2029c07385d30ef2064c82d80ef02b600dc1e983ef07d6014406f87b901721b7412d811b05da53e2053c0a7025703a4162905a814f076c01b829b02560c5402887b9101e038482d82cb059a0b6c06f80c9014e083c07841db825603bc82d412ba0b604ac14d811e82570344070877920b658bc028801d059603a41cd86010826037c41482cd0192076c01b86cb275e03c41df812b05b219d43d98a110ee6191c3c4815724c61c0ca5b87ae83b703a406f8829059a032412d83e707361eec13880f1082a39c41da81ad81ae20dc5f1888f0ee621ac26640af8b7203c4057814188be0072057c0210802030c1b683db0ffe0a64218801f117e2304305896112aa4b8407488c7015e039c9af82bf01bd02be1c783b8815725843f7408780a2019605580650596030c0ef80df2c5e0fbc41180f1006e018406581ad059a0324ac9836703ca0e6c76740658156030c01080f1103601940438363015e521c3b389191452037ca5f80e3063a039c06581ad018211342178ee0810f008440d806501a2416c0ed803705a6021c34e82bf0d46190449885a501d21d5400e80e302022984449889f0592032498487730eee31ec00f40878042206c03281db006e0b4c06883d90326100406f81dd01c6095c3b28f992c62139400f86d5035a01c400e80c90f764e641e380e910fa021c44f814083bb037c010806503b600dc16980d107b2064c20085cf020207743aa876314c20d24449889b003a23b43dd88b104b603a41849099003d077606881db006e037c40d849f01ce13b403880c883b7206ca438767123228a41cb80df297e038c07380cb035a0c74060844d1db102ae0b380ab00a20ee40b382f083ab21b485d949c815720a4055805083a7096c08f40abac5e0b14165898b01e203a406f8061006e06b406882d306d203ec16680ab0191053e4aa887f07ca1f44a428278804f053c4ef802683a30b0c9488c5b0f450736a849468829b04440a687c082f705ec00341cb88d611a433b86c6838f4afc092417b824a05ea0dccf971f35044e1ee8113034506be004853f003d06b607380b901a1069e0d38a388357211463a41a99632073c55b41a78892013cb1b418d9ea206347ac419b9dda3b742448ee4831b12247a5418791a6188a0bec17d0f5d)))) (q (q (ReplayFast.packedGroup 6 0x30c08280e102661fec16680c907220b2c06f805d2596038c1b781ff03aa007c16c825b0b9a0fcc21c83bf077a17f4206814f0dba039c33a936b0ff61dcc3d9405d92ce25a4451888d02f901260788049002e0e4408f829b004e041407083f3032e20a40e082cd0872030c06483bf078604cc1b781ff1ee205247e3404980ba037c00e802500a200841ed8027002e0fcc96580e30b9a00dc02d811100920e5c91893a1211e1f04070819101ce02cc2d285a323021b7404a890501d21c0c0e8405d802e009c01b855300b5012601381af002d00de0128051015e005a012c7c500c9005e02e8021004e00942dc801700ba00840138025000a01443ff8140802f021c01b805d004e008401280c300c2038c07f8373002e0144051865f03dd005e0438061009201740138021004a1f145448383215e019415f8017083e530a030c05d0042009c01285b90092018402e8021003a037401b4061804e0cb4024c027011a038c2f180df00ba0084045801d080e00dc01280c306e601841ea8049003e07240708103083e0014161805101920ab40f28431118225549af80e706ee00b4050847d08e601fc73c408d80ba008401b8027004a030c024801f0cbe00140284049800a022c02e8027004200940618037011a038c07f85b927e60122046c061011a14dc01385e300ba008401285b902a20554006811d1312012c2b0408d80c201740138021004a499c2dc408b80ba008401380250b72341c030c0df01d2021c02e8021006e009c01280c306e6088445f896125c2018400e408780ba008401380250b710186013805d0042009422f405d804e02b4030405b804e00ee004801e805b00ec0168b4a8077030413981b100ba00ec1398b93024e20ac043892f003e016c55f8b5b16c22cb43ac834711fe218442092c107be2cf497483eb0d565092043c27300b62afc060892f1056049c5c992c50bb22d645ad8b61165a4e741658b0680db162c3d9405d80b620a4060839b04e610643928e290cca04f416682c52a12048ca31405b805a09cc0828b4a8077001c4688b90805b03041398607000a209c46892bf005a001c9798b9f04a22cf42d285c1157e064c5b08b5b16b21ee425e8635003e17dc2958bbd11aa254c4b2803b0302369c1cb8b63009b28441a4403b8182209c139860711a200b40038251157e2d645cf85a50c6a007c2fb800516c21ee495f8b5b032614ac6af88a911224bcc59e87ff085e2d8c38c884f163500b60608273104e073c15a8abe801f158c002c7c51036003c04385db009a001435a87a10f4e0d3c3ed872f0412134c30f4005800a01341ce802d01f61f1400780870bb6206c990879926c20314455801f0012032c045805b069e1d8c3cd894308ce0de4af991a3030606344c1819b03422ad455d824304ea00ea02dc7c5139e021a026c7c5001e021c40d86270e6e03ec3e2800f010e0314016881b01a21ed43b184670bb622ac9b087b325ce2504990879927ba385400f80f301b6509402d804d017a017421781c5011a2b0202ec05b01ca01b2026c19503560174189804d0a622d02079c81b0f8a003c04385db21860edc1d993dd000a03443a488ab26c21ecc49a80fb018a25043cc80f305860aecad6912b0252518a06dc0cb033609ca068c7c5001e021c40d85db0c4616bc31380f30d7a1ad439785db01a100b607d87c5001e021c40d96310a4600b46c740d1869e430c3ae83b70f25016e5338ada800b1f14007808722ea1f14007808700b6034400282f1264258bc3d382cd26ce1e6410280a101b503463e2800f010e03441a780fb01ee1cdc1d040fb8f8a003c4c2808681ef0bc43e2800f010e1e6424e87c5001e021c068834f0dc61bbc40d849f0f32016c1cf86c30f560e1407b84672bb611bc2928693283903de3e2800f010e03441a786ef0dc61e6402d839f0d86206c3d5838505e2049407b852504a903de3e280870bb64b9c0c6837881a3003c3e280870f32016c1cf823b0f8a003c04385db10361d743b180f301a2082407b815681a3206c3e2800f010e03cc02d879b0bb61e641cf86c30d4a373c06840db824a036c24e8f591cca125c7a540db8196049407e94251d9503463e2800f010e176c40d879905e21d94092835322ea189c0af91d90a4602a64d8800680b70bc402d80d101f602a43e2800f010e1e6429185250586036a07dc05b0f8a003c04387371c29034640d87651f321cbc3da40a981521f140078941010d02a63e2800f010e016c29180070a4a1e642ed80f301ca0d4c062801f02be049406891d9015103460b68107130204dc09a8373181502a609280b5093a26047968ef70a0a3ca202dc7c5001e47bc043402b959a0724577400f801e016c40d89ce801f2bdc40d80a904821ad400782f100560f3400f400f8152016c2f486f70dea003c17840a9a0b6016c37b83b9071a1b8c377841f028a02a4330820904220854167405ba7ba016c990802680b7206c08093dd01e6016cb1786fb26da03ec1da83b3076e1d04931852302ae044c1dc405b95ee4f7440d80d12186176c085805b0ec6042421d83b881a3042c40d810100b61d8c0ab80f302121d049ee83b507660fbc3ea8113077204341c582cf01a20854292816f06a64372086c157053e0bcc0864113853e0e3421f810d86b20844167405b81e6206c084874127ba) (ReplayFast.packedGroup 6 0x1f8c7f69061044e08b47dd8e7d1d89025695c869f062208a486d8391001607ca046c2c5011a0014592408d8116180420981b101be01f416582c5000a2dac588808d01c5022e06f807d002e20b416582c5059a022c04a80e9000a2b8a074c411002e38a449780cf16d62c442fe80e38e16031412f4095802e2c944978ad081171eec00b808b131e2ba458e8aff15a217f42e886dd018a12f41f281051c52211455b80cf267e13740c9805911b62394937825d11ce218444387450a1a14240d1827b0e1200942a380ed03ce121a045c01701c6164400b8e29019e041438585fd01162c245738ab5097a14344778891054e049c5c981ff16022c2c581809503dd022e3858411002e00448b58773111e238c0458471004a017400f40e3802e2b6c56785d10dba031425e83e504b601645588e55016622f202cc6dd0ba2016444280f081bf237c00b40cda29e005a05bc25b13224e0441b405987c64eaa01bc1cf000d002600b8c4f016e005c4138591000a2d540718b2b169a03345a780e9002e12f4301801f0c0a2d5c3038ad70bda16bc2d18c2d163200dc55e8009154204d402c80f710ca228447481b50f22033c59d9175221602a43f2841d004a07b428382132aad016636e80de806f005c3028b57169a12f4301801f0c0e2b5c0668b4f01d230b458c800516aa00dc46e80f101bd00de00b8603003e18145ab8b4d097a181c56b80cd169e03a46168b1901be005c3038ad7097a17b4301801f22ea00944748509036618145ab8507120600145aa80e316560f840668b4f0b4616b402c87e3006d038e0668b4f0b5a361c0718abc81ef255446e85a30b5a135cabb844b0eaa157a078c0b90dba1372074c0170ba2174c5aa8ba9157902de00b9175002e180c00f860715ae03a455e8009154204d45a6800516aa17440668b4f104e02cc25e860516ae168c2d68025018a02dc6168b19015203c42af8755267e037a078c6030c0a16cc2d8804b1292129c0e587690f5606943da8345060503a65a6800516aa174400b84bd0c0e2b5c3028b570c06007c0cf80cb22ea031461689ee81c7005c0668b4f0c0e2b5c6ac81c31541033600b860516ae1eec3038ad7032a180c00f85ed0a8614ac0668aa100122af42e788270916313c3138b4d0a2612f400c8c2d12fe2c6405c80df857e2c12066cb4f002e181c56b860516ae180c00f800516aa070c55e80cd16560fcc41385cd0a561eec0ca85ed0c4e45d49578c4f0a2602cc5a6801908ad033600b8603003e181c56b8b4f000a2d542e6852b032a17b407f8461097a313c5a640a3a32a03346b192070146140a011c39b004503764f292c481774b14058c5a513ca4ae41904023804601f68ba8016804702c403e8023030a02ec035809d008a00fc06e84eb01be01fc00c80e681bf02ec035809d008a005c0c285d701be289a06ec0bb00d6027400b80dd0bae289c29b91d881bb02c403e80230306038c55840bb816201f4011818501b602ec06e802f01d21cf407880f301eb13ac00c807f80fe2b72079cf4d03423b7a078d0171586006456040ef8c0616243cf85a50c4503a605880dd004602ec03e8183030a00bc0718ab1097e02d4073cf051db9038e01784eb00fe00647b990a110e503860e28aee81bb005c0c285d701ba158406fc5650b5a1e9431140dd802e175c0588185008a03442d68f2481b7458c00b40d18bae55a2058cc4f002d008e00b8183030a442c01f80090046043c00f80b12a321e7a011c017030a442c01f802303060024a91810f003e02743cf84a3086501f60c180170c0e06f421191df22ea0732016c07d0059032624b802c818b145401640c3892a00b203dc07b00590306248802c817b123c01640b5891200b2057c49900590186030902e815b17fc0ac4013823a004a054c26116f500c603a80308147160407a401b8cda006a04cc799002d02562fb8450811b045c5714075802e1d2c4088785258a01744f2807522ea43aa045c50f0b32142a043d18b0a6e161a03fcac3038a2d3a032cb3b038a2aea031cacb038a2d5a030cf7f0ade414202ec603030d016e314917a80a302d456b81c3157901260c480a88007000c872927709c62512013c333065e4bb2012c4730059008603f802c803b57cc0164019889a00b200bc017004a1c4c00e8017004e00946da80e30092008416a83f3032e001402885cd0ffe00643aa949712a6258497080e9083a124a00cc01d0092008400280510ffe006406f805b002e00941c082d5004e0fcca7f831903c60174074825b00c202640598d1b01cd0186024805b004a005c01380950b72120420f856680bb005c0128381004e0fcc16a8319000601240ce86971242054c2dc4019802e00941c082d5004e0fcc00c80510bd242bc3b382970fbd0066012805b009200843ff8019083e16e202dc025002e009c0a6805a8033005c01282d5070251bc013819706620fcc132829f21da49840398017004e532401282d507e6065c14182c9003208fca4d80c900c607ac3a7918f02c5012600b8025004e0fcc20a837c806f15e42cb8576804b009400b8049006e14d402d4049804a03bc00b4025804e0094028801d00921ffc010810501c203c400b81c1018604cc12380e9059a032416580df00ba222c450817c80bb03c400e8049002e009402887ff0042091c07480270382)) (q (ReplayFast.packedGroup 6 0xdec1248f9c807f025c04880d1012e043429b813f02fe2672011c6c30037006c01f80da8037006c011810d00ce565c035808f00d205049f6894f0b4a040c0208145205d010635380b71fe63ddc7e8805b036608ac5fc403f80460274049803f008601044a7804d1e8a3e4c089809f1fe6249c3538edb017e445204fcffd234e3fca026c023013a01040c5948d007e044c049894f0086006c026810d02ce027c4938585234e03a407c80f3026e05347ee8223178a0ca4828414d83423bb209bc1370462447c1bd413784622f2c00c8125179103ce08980f9026e044c81080f31f960ca455d413784620dec88f8ab281f303e41188f5f1e760ca457640f99ec63cf4194822315d903a60898ed11e6a3e240d08fab1f6208ac1948bc48147004403f409f8e7a010401f81130126010c00d902f01463d447d181a104622aca04ec0cd0139016e4bc8f76809b043408581110a6e2894513813f009a027200dc10d0036044451292428037011400d867b013e016a00dc14d1f4605340118ff3003605340228167205e03e47a8817f02823ddc09b84a9248601dc83f80691dca40cc0748fd081f3053400d902f0462011401180f9221a518c438940a829b011403584a1013905163ce858c828702d482940e9806a0c9c3ad406380c62b92068c1430a6e05fc068401781d2005a058c0b1002d02ee05d801681df03bc00b4143ac92005a06ec0dd002d0506190801681a3034400b413fa412005a04ac095002d014e029801680bb017400b40a7814e005a09ec1a7002d04e60e38016806300c400b405b80b6005a09bc169002d00f601e8016826b0e2400b412d973e005a095c251002d04a619e8016824f227400b412593f6005a091c70d002d04863328016823f4abc00b411da30a005a08dd2c5002d04669bb8016822f4afc00b4115a3be005a089d10b002d04468be8016821f06fc00b410d8c06005a085c5d7002d04263038016820f148c00b41058c4e005a081c623002d03fe30d801681fb177400b40f78bb2005a043c0170c0627443ce808681c318dc23640b981722af206ac1751d6d000600b85b10b52188c2dd83cf0b6e0334000401d896a007202cc9bd00b1033e4138016813300947bb405981fe39ca026c17f2a59011e00c8012806f54cc86d4033959a03845594013820610ac0198b2f00262b6c00b84eb03924e6c003403380b2004c00b8033000e0044413810f09d500ce0098adb00662db40e1804c806700cc3ff81028067004c56d803303922d32019c01315b6005c019801f0406070c560403380262b6c00b8c4303862cfc09f8ac08027040c00b801312822daa009c013003e011c597803716da005c30387ff0066001c32f8a6316c900ce01b8b6d0ffe004c00f8047165e005c9798033167d004e0238b2f27e62cfc1b280cf16d6004c04c8006819f251c00b4047802e250400b8047000e4bcc59f803716da2dac3ff8b9f104e45d42d28635003e1ddc012905f25ce40d204cc037061203f2023c03716da005c0e78ac1008e4b2c59f8b6501322dac3ff950501ed01660028b6a802700dc5b68017039e1ffc4d68ac118862d942ee801f0a6e004c1d98545255d004e2ee835d230a004cac2910a809b005c4578ac0806f040c00b890b1582205401b80cf169a005c02c842727d200ec56092f3167e2dac8ca812d253e19943b98b6501aa2cbc1cb804c81ab0d9416989131e46303a067c0cf01aa2c22067c0cf020700445a640cf802e4bcc59f8401232a04b42139185019e4fa400f86071436269440a8999163a1dcc3fb8b6504b617dc3818b7880b3202c2ed87bf0c0e066402c40e981d258fa080cb6b159202e45884027804e035e50d8016804f004401340658a56050a013c1010362005c4cc807f0c0a205406680d700ea4e1c00f802700c9035e06b8ab7038a2c62080c8af002d034e20984bd01a503fe0b88e9281fb2db45b58301163903ee4d5801681ef00f400f408b8d1a022a000c7fb0c3a000206fc7f30aae005631b80df002a436a078ceb7017a40c2076c84300a903ae826903101823ada074c9990f561b1c18187f281cb3adc071d01901924132061c0c32031037e31c8463098901b62d185a500d903362928016818b3c7c77c856f1e2502de7888f13016a3c6a056ceed01473b7405a8ee481030e74011405781d6015c04040958c062512046c63708fd022e02f83330ef5016633280a2804f17fc2958139004a1f741c94011802e0b140088059004e24ec593405980fa005c165805910324c6c270872b26f22c44564801701962dac06280b900ea00c400f80251dc5016600880051701009e008807d0596009c589805901be2db202cc25b07ca005c2e880c5097a1b7402c8acb1caa02cc12940279276005a008c08d0116104c0ca80df0f7601f4165809501ae1c2c0568b0907ca02dc12d80112542009c1688b3f082a0e1c0d640ad8e16035c3008413032a1eec00b85d1018a12f4616850d015a007c474883d025a180c45b89690a5255043f74095811a037c16582c5163a2bfc36e8095019a1cac39b9054812b01f406f82c5163a031404682cb15fe1b7404581b101ca005c4168095004a141400f80e31e32274458f8f9500323c3a071c7371e39025604682c505962bfc06f8b1d0dba0b34574807d002e20b406687370e7a40c492e809520b2) (q (ReplayFast.packedGroup 6 0x2c003802100f2199c00789bd00ca0032007c021072a0032004c0010212049c00280cd0016041c0038003004201e40678117027205ec24e804900121e9c0b98f5901923d2a004c0cf1eba00543618f590f5603048d98f508007000c002c0fb0001000e066800b0e7a004439f80030142465c12482c305920c3400580cd020e285c0008109000e040c0dd811d021e042c0338645077a107c017809b062e312403692b9015a010c00d83732891000e39f80110002116c0838ebd0012000c00d83130ffe001408040038012033439b8003020e003c8728e9d09aa004a007c2c9057e09bc00480cd0e6e000c39e8eb50caa1cac75c8681020e39ec01a800f2a12501caea918d00de00740db821a801f1cdc00480b302ca047400040098e563ae467280110e6e000408481990016041c0038e4f018e032c1478285057e0a4c164914d1cb2002410b814923f9002674482a10351000600881070026033c00280010032002406b800b000e033439e804d0e6e0afc00180230392005a000c0250002043400f4001820e0094066800b0032002415f802701fa02a4000811f0766007c007882f22ca01cc4b1401f81fa1cfc081400f8032009400f80cd0016041c003802d23f227242358009026a439406b80ff001e0b0c015400f8c760084aea879518aa0d2c49a4001819a002c083800700122f1c15f8027005a03f4054819722aa0694a91800122ca01643958341001d009e01680a70226057402440258016010200cc009001603343194009803203f40058107000e144c00980250022009c0e4800916322d5c06987fb0205009608380190016001c0668ad1004a00a45724025820e004c25e80cd0a261f8438585fd00222b5c00b92e112d220f42838025007a007a014c0750062048c00f815f1666026200cc00b00a1005e002804a801f002c00882dc801701f406d873d001e033c00c800b0f661ed4973803f0039002e00c800f000a033c01d839b072e0e7400b801d1bfa4374973847b00161eac321863703f21dc409095d50065005e1c68019001e036c00f80cf020e27240148037002e11a201bc7ab21ca0e741cb800b009e23dc0128037008a40cc7d18f511fa2195c38e8038808b3d4c7d2903705ea2baa01bc17700a900a64e490e502ce1e6c8ed867702e625242358121005256b415b80c500c2260c01b80c10f2900de0eb80611d4e3d447728f770466015a00cc081019e036c08387b5003201149924019801e47640678043003210bc81a8143203900660078011019e007c00c8121004a003c06d8b4f23b2041c02390088033036c00791d90022033c3da8755003e00ec067810715ae002401381170031006e00980b91609003e08680cf022e0434067812b000a014c03a807d129e003c01790f721ca05cc419846908ce3e5403887b50022002c31b8003043a0e5c02d8189028e00dc00d8083006500de57181c51591008e5aa86dd1609006e3e387ff11922bf2007c01b019e01f408d800f006e063a007c05f00360074067807d0296003a00dc05f01b60434067812b00a601d403e801b08e2046c05d805d0b82051c0c186450ee60044011806301ea01a4217901c80d3004c25e85fd08e2144c55e8ad70826039c059812909b202dc46d85050155019606786c30f66120c00e90e504b20b0c10f400fa1b646cc321863700da0e5c007405f819e1cf40824037872e0434095811701de03740c48789006d016e5a78b5515de05845954019802601fc0318025097a00642e587bb1bba019202aca351cf10146008804080972b8c3ff8ae4805b012c0278112802b2bd457d875915d5003657781cf1565000e0068015000602f481f4003800600340789028802b000c00680f11d5d0036001873d01d5000e001844b01ca000c0068015207d003639c800c802b112c0618eb6801b58a40868695063e49a400181150232040c07e80f70026006405140038006413400a800d000600b4711962921c6002caf3809509c6044200ac00d0006407c0299628801b000c01680151c46003480f873d0186404a006c9c9021a017c053800d0016436c042863708ce155409e402d9c6a37bc3368088802b000c74f8ebf0cda1a5400a8b8308d500563368ceb1c4658a4871800b08da0254271808680073adc02d800300f600b4057903f00a204347128e23231a3f7c02a801500bf037c4194055821a15ac057903f1c4a008471180f709c616fc157857f20b23e04045816b0e863d6c8ed905680a337f47ef86871ed2272438391991f02139c78e90551dde0a840528050802b03547ad4003815e1a9c81f80031bfa1fc46fe8fdf1ed24b9c4e487071f0241642738f1d00be03b47774003815e40fc7128e23021a000c7d6823300aa042c29b85bf09c60054235800d0016021202aca51231a3f7c03b8eef021a15ac7128e2301ee138c2df82af0afe41647c0833300be21dc43c885106be04ec02a8f5b1e3a013c070831e80b71a9c071405180a204bc098833e80a3076427f84ad10f2212c105813301b1013675e905301924072021c0231fe501060289112807f476c0c840239ffa02d47f7401b821a0494011801b012e02442358469011a0342011c01b012e008c0a380b10259008e08681250036008c166839d012e059c01f803d019e02ec3d9817f0b0a3fcc03f8013003240348058f47085e) (ReplayFast.packedGroup 0 0x33c08280cd020e000400180050012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33870 : (runProg 6 (evenMask 217) (s33870,get4 s33870 0) p33870).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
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
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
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
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [60] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [12] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [12] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6505 := (m.poolC false [27, 43] [12] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h44 h72 h80 h88 h103 h108 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s33870 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3274,Z7718,(R u1 Z3 1)⟩,⟨Z953,Z4183,Z953,Z953⟩,⟨(R u29 Z1554 29),Z5211,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2398 45),(R (R Z6576 u44 44) u108 108),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R Z162 u8 8),Z3530,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1121 u24 24),Z4666,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1815,Z5624,Z1815,Z1815⟩,⟨(R u49 Z2576 49),Z6803,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z478,Z3716,Z478,Z478⟩,⟨Z1335,(R (R Z4800 u8 8) u72 72),Z1335,Z1335⟩,⟨(R u39 Z1987 39),Z6068,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2785,Z7091,Z2785,Z2785⟩⟩,⟨⟨Z594,(R (R Z3983 u8 8) u72 72),Z594,Z594⟩,⟨(R u124 Z1443 124),(R (R Z4903 u8 8) u72 72),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2231,Z6366,Z2231,Z2231⟩,⟨(R u124 Z3029 124),(R (R Z7378 u44 44) u108 108),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u120 Z3304 120),Z7757,(R u65 Z30 65)⟩,⟨Z989,Z4286,Z989,Z989⟩,⟨(R u93 Z1592 93),Z5284,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z6632 u44 44) u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R Z192 u72 72),Z3574,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1167,(R (R Z4740 u8 8) u72 72),Z1167,Z1167⟩,⟨Z1848,Z5745,Z1848,Z1848⟩,⟨(R u113 Z2616 113),Z6845,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z506,Z3762,Z506,Z506⟩,⟨Z1360,(R (R Z4820 u8 8) u72 72),Z1360,Z1360⟩,⟨(R u120 Z2068 120),Z6136,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2869 120),(R (R Z7157 u44 44) u108 108),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4006 u8 8) u72 72),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1470 29),Z4982,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2312 45),Z6407,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3087 124),Z7528,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3339,(R (R Z7799 u44 44) u108 108),(R u65 Z63 65)⟩,⟨Z1023,Z4443,Z1023,Z1023⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5363,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2511 113),Z6676,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z291,Z3615,Z291,Z291⟩,⟨(R u88 Z1232 88),(R (R Z4759 u8 8) u72 72),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u109 Z1906 109),Z5938,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u124 (R u120 Z2671 120) 124),Z6871,(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨Z542,Z3830,Z542,Z542⟩,⟨Z1388,(R (R Z4842 u8 8) u72 72),Z1388,Z1388⟩,⟨Z2133,Z6184,Z2133,Z2133⟩,⟨(R u120 Z2887 120),Z7226,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z776,(R (R Z4031 u8 8) u72 72),Z776,Z776⟩,⟨(R u93 Z1491 93),Z5062,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2329,Z6444,Z2329,Z2329⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7581 u44 44) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3458,Z7836,(R u1 Z103 1)⟩,⟨(R u93 Z1070 93),Z4552,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1753,Z5443,Z1753,Z1753⟩,⟨(R u49 Z2529 49),Z6755,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3675,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1307,(R (R Z4779 u8 8) u72 72),Z1307,Z1307⟩,⟨Z1950,(R (R Z6001 u44 44) u108 108),Z1950,Z1950⟩,⟨(R Z2757 u56 56),Z7000,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z562,Z3880,Z562,Z562⟩,⟨Z1412,(R (R Z4866 u8 8) u72 72),Z1412,Z1412⟩,⟨(R Z2184 u108 108),Z6260,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z2976 124),(R (R Z7277 u44 44) u108 108),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4082,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1507 29),Z5117,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2361 109),Z6536,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3211,(R (R Z7614 u44 44) u108 108),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u120 Z3292 120),(R (R Z7734 u44 44) u108 108),(R u1 Z18 1)⟩,⟨Z960,Z4207,Z960,Z960⟩,⟨(R u29 Z1564 29),Z5230,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2420 109),Z6584,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R Z166 u8 8),Z3536,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1127,Z4687,Z1127,Z1127⟩,⟨Z1821,Z5667,Z1821,Z1821⟩,⟨(R u49 Z2588 49),(R (R Z6811 u44 44) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z489,Z3722,Z489,Z489⟩,⟨Z1344,(R (R Z4804 u8 8) u72 72),Z1344,Z1344⟩,⟨(R u39 Z1999 39),Z6080,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u39 Z2804 39),Z7106,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z3990 u8 8) u72 72),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1447,Z4911,Z1447,Z1447⟩,⟨(R Z2237 u108 108),(R (R Z6376 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z3033 124),(R (R Z7494 u44 44) u108 108),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨Z35,(R u124 (R u120 Z3308 120) 124),Z7771,Z35⟩,⟨Z997,Z4331,Z997,Z997⟩,⟨Z1604,Z5306,Z1604,Z1604⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z6642 u44 44) u108 108),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z226 65),Z3579,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1172 u24 24),(R (R Z4745 u8 8) u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1857,Z5760,Z1857,Z1857⟩,⟨(R (R Z2649 u56 56) u60 60),Z6850,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z510,Z3773,Z510,Z510⟩,⟨Z1369,(R (R Z4826 u8 8) u72 72),Z1369,Z1369⟩,⟨Z2083,(R (R Z6144 u44 44) u108 108),Z2083,Z2083⟩,⟨(R u120 (R u88 Z2875 88) 120),Z7179,(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4011 u8 8) u72 72),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1475 29),Z5002,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2316 109),Z6415,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3096 124),(R (R Z7539 u44 44) u108 108),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3359,Z7811,(R u65 Z67 65)⟩,⟨(R u88 Z1027 88),Z4467,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5377,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2516 113),Z6698,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3632,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u120 (R u88 Z1240 88) 120),(R (R Z4766 u8 8) u72 72),(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z1925,Z5960,Z1925,Z1925⟩,⟨(R u49 Z2694 49),Z6907,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z546,Z3855,Z546,Z546⟩,⟨Z1394,(R (R Z4848 u8 8) u72 72),Z1394,Z1394⟩,⟨Z2156,(R (R Z6208 u44 44) u108 108),Z2156,Z2156⟩,⟨(R u113 Z2921 113),Z7249,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4044 u8 8) u72 72),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1495 93),Z5079,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2333 45),(R (R Z6505 u44 44) u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3179,(R (R Z7590 u44 44) u108 108),Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3464,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1083 93),Z4582,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1760,Z5472,Z1760,Z1760⟩,⟨(R u113 Z2549 113),Z6761,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3682,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1315,(R (R Z4785 u8 8) u72 72),Z1315,Z1315⟩,⟨Z1966,Z6008,Z1966,Z1966⟩,⟨Z2768,(R (R Z7009 u44 44) u108 108),Z2768,Z2768⟩⟩,⟨⟨(R u16 Z566 16),Z3884,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1416,(R (R Z4871 u8 8) u72 72),Z1416,Z1416⟩,⟨(R Z2188 u108 108),Z6272,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z2986 124),Z7323,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z905,Z4095,Z905,Z905⟩,⟨(R u93 Z1527 93),Z5129,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2365 109),(R (R Z6543 u44 44) u108 108),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3233,Z7620,Z3233,Z3233⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u124 Z3296 124),Z7742,(R u65 Z22 65)⟩,⟨Z971,Z4227,Z971,Z971⟩,⟨(R u29 Z1568 29),Z5253,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2435,Z6600,Z2435,Z2435⟩⟩,⟨⟨Z181,Z3543,Z181,Z181⟩,⟨(R u88 Z1134 88),Z4732,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1828,Z5708,Z1828,Z1828⟩,⟨(R u113 Z2602 113),Z6817,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z497,Z3737,Z497,Z497⟩,⟨Z1349,(R (R Z4811 u8 8) u72 72),Z1349,Z1349⟩,⟨(R u39 Z2003 39),Z6092,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u120 Z2817 120),(R (R Z7130 u44 44) u108 108),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z3994 u8 8) u72 72),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u124 Z1452 124),Z4927,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2298 45),Z6388,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3044,Z7500,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3319,(R (R Z7777 u44 44) u108 108),(R u1 Z39 1)⟩,⟨Z1004,Z4367,Z1004,Z1004⟩,⟨(R Z1628 u24 24),Z5330,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2496 49),(R (R Z6651 u44 44) u108 108),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z244,Z3589,Z244,Z244⟩,⟨(R u88 Z1180 88),(R (R Z4751 u8 8) u72 72),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R Z1866 u108 108),Z5800,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2653 u56 56) u60 60),Z6860,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z515,Z3797,Z515,Z515⟩,⟨Z1378,(R (R Z4831 u8 8) u72 72),Z1378,Z1378⟩,⟨(R u45 Z2095 45),Z6154,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u120 (R u88 Z2879 88) 120),Z7204,(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨Z724,(R (R Z4016 u8 8) u72 72),Z724,Z724⟩,⟨(R u29 Z1483 29),Z5010,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2320 109),(R (R Z6422 u44 44) u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R (R Z7550 u44 44) u108 108),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3427,(R (R Z7821 u44 44) u108 108),(R u65 Z71 65)⟩,⟨Z1031,Z4515,Z1031,Z1031⟩,⟨Z1725,Z5410,Z1725,Z1725⟩,⟨(R u113 Z2521 113),Z6732,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u39 Z315 39),Z3641,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1254,(R (R Z4770 u8 8) u72 72),Z1254,Z1254⟩,⟨Z1937,Z5976,Z1937,Z1937⟩,⟨(R u113 Z2720 113),(R (R Z6952 u44 44) u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z551,Z3868,Z551,Z551⟩,⟨Z1402,(R (R Z4853 u8 8) u72 72),Z1402,Z1402⟩,⟨(R Z2160 u44 44),Z6224,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u113 Z2934 113),(R (R Z7258 u44 44) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z790 16),Z4050,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1499 93),Z5090,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2337 45),Z6512,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3183,(R (R Z7598 u44 44) u108 108),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3489,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1101,Z4588,Z1101,Z1101⟩,⟨Z1765,Z5546,Z1765,Z1765⟩,⟨(R u113 Z2553 113),Z6770,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3691,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1322,(R (R Z4789 u8 8) u72 72),Z1322,Z1322⟩,⟨Z1973,Z6020,Z1973,Z1973⟩,⟨(R u120 Z2772 120),(R (R Z7021 u44 44) u108 108),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z3973 u8 8) u72 72),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1424,(R (R Z4884 u8 8) u72 72),Z1424,Z1424⟩,⟨(R Z2210 u44 44),Z6289,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2997,Z7352,Z2997,Z2997⟩⟩,⟨⟨Z927,Z4123,Z927,Z927⟩,⟨(R u93 Z1531 93),Z5146,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6556,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3258,Z7696,Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3300,(R (R Z7749 u44 44) u108 108),(R u65 Z26 65)⟩,⟨Z984,Z4267,Z984,Z984⟩,⟨(R u93 Z1582 93),Z5261,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2456 u44 44),Z6612,(R Z2456 u44 44),(R Z2456 u44 44)⟩⟩,⟨⟨(R Z188 u72 72),Z3568,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1146,(R (R Z4736 u8 8) u72 72),Z1146,Z1146⟩,⟨Z1837,Z5718,Z1837,Z1837⟩,⟨(R u113 Z2612 113),Z6838,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z501,Z3756,Z501,Z501⟩,⟨Z1355,(R (R Z4815 u8 8) u72 72),Z1355,Z1355⟩,⟨(R u39 Z2035 39),Z6120,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2828,Z7147,Z2828,Z2828⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4000 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u124 Z1457 124),Z4951,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 Z2303 45),Z6397,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z3080 124),Z7520,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3326,Z7790,(R u1 Z43 1)⟩,⟨Z1017,Z4395,Z1017,Z1017⟩,⟨(R Z1655 u80 80),Z5343,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2507 113),Z6660,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z267,Z3595,Z267,Z267⟩,⟨Z1193,(R (R Z4755 u8 8) u72 72),Z1193,Z1193⟩,⟨(R Z1870 u108 108),Z5852,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u124 Z2662 124),(R (R Z6865 u44 44) u108 108),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z531,Z3813,Z531,Z531⟩,⟨Z1383,(R (R Z4837 u8 8) u72 72),Z1383,Z1383⟩,⟨(R u109 Z2115 109),Z6168,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 Z2883 120),Z7214,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4026 u8 8) u72 72),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1487 93),Z5022,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2324 109),Z6432,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7556,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3452,(R (R Z7825 u44 44) u108 108),(R u1 Z91 1)⟩,⟨Z1039,Z4535,Z1039,Z1039⟩,⟨Z1735,Z5432,Z1735,Z1735⟩,⟨(R u49 Z2525 49),(R (R Z6741 u44 44) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z321 u8 8),Z3653,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1287 93),(R (R Z4774 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1946,Z5992,Z1946,Z1946⟩,⟨Z2743,Z6982,Z2743,Z2743⟩⟩,⟨⟨Z558,Z3876,Z558,Z558⟩,⟨Z1408,(R (R Z4859 u8 8) u72 72),Z1408,Z1408⟩,⟨Z2179,Z6242,Z2179,Z2179⟩,⟨Z2965,(R (R Z7272 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4070,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1503 29),Z5104,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2357 109),Z6529,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3206,Z7606,Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z141,Z3505,Z141,Z141⟩,⟨(R Z1117 u24 24),Z4615,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1800,Z5570,Z1800,Z1800⟩,⟨(R u113 Z2557 113),Z6797,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z459,Z3710,Z459,Z459⟩,⟨Z1329,(R (R Z4794 u8 8) u72 72),Z1329,Z1329⟩,⟨(R u39 Z1978 39),Z6046,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u120 Z2776 120),(R (R Z7061 u44 44) u108 108),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z579,(R (R Z3978 u8 8) u72 72),Z579,Z579⟩,⟨(R Z1437 u60 60),(R (R Z4892 u8 8) u72 72),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R Z2214 u44 44),Z6357,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3021 u60 60),Z7369,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z933,Z4155,Z933,Z933⟩,⟨(R u93 Z1535 93),Z5196,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2394 45),Z6572,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3263,Z7706,Z3263,Z3263⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3280,Z7722,(R u1 Z5 1)⟩,⟨Z954,Z4187,Z954,Z954⟩,⟨(R u29 Z1555 29),Z5215,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2409 109),Z6578,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z163 u8 8),Z3531,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u88 Z1122 88),Z4667,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R Z1817 u103 103),Z5653,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2577 49),Z6805,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z483,Z3718,Z483,Z483⟩,⟨Z1336,(R (R Z4801 u8 8) u72 72),Z1336,Z1336⟩,⟨(R u39 Z1989 39),Z6072,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2787,Z7094,Z2787,Z2787⟩⟩,⟨⟨Z599,(R (R Z3984 u8 8) u72 72),Z599,Z599⟩,⟨Z1444,Z4904,Z1444,Z1444⟩,⟨Z2232,Z6367,Z2232,Z2232⟩,⟨(R u124 Z3030 124),(R (R Z7382 u44 44) u108 108),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u120 Z3305 120),Z7758,(R u65 Z31 65)⟩,⟨Z991,Z4288,Z991,Z991⟩,⟨(R u93 Z1593 93),Z5293,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z6634 u44 44) u108 108),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R Z193 u72 72),Z3575,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1169 u24 24),(R (R Z4741 u8 8) u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1851,Z5746,Z1851,Z1851⟩,⟨(R u113 Z2617 113),Z6847,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z507,Z3763,Z507,Z507⟩,⟨Z1362,(R (R Z4821 u8 8) u72 72),Z1362,Z1362⟩,⟨(R u120 Z2070 120),Z6140,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 (R u88 Z2870 88) 120),Z7159,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨Z696,(R (R Z4007 u8 8) u72 72),Z696,Z696⟩,⟨(R u29 Z1471 29),Z4984,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2313 109),Z6408,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3089 124),(R (R Z7532 u44 44) u108 108),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3351,(R (R Z7802 u44 44) u108 108),(R u65 Z64 65)⟩,⟨Z1024,Z4447,Z1024,Z1024⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5373,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2512 113),Z6680,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z293,Z3616,Z293,Z293⟩,⟨(R u120 (R u88 Z1234 88) 120),(R (R Z4761 u8 8) u72 72),(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨(R u109 Z1917 109),Z5942,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u124 (R u120 Z2672 120) 124),Z6873,(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩⟩,⟨⟨Z543,Z3847,Z543,Z543⟩,⟨Z1389,(R (R Z4843 u8 8) u72 72),Z1389,Z1389⟩,⟨Z2136,Z6192,Z2136,Z2136⟩,⟨(R u49 Z2895 49),Z7240,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z4032 u8 8) u72 72),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1492 93),Z5071,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2330 45),Z6496,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7582,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3460,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1076 93),Z4556,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1755,Z5453,Z1755,Z1755⟩,⟨(R u49 Z2530 49),Z6756,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3677,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1309,(R (R Z4782 u8 8) u72 72),Z1309,Z1309⟩,⟨Z1951,(R (R Z6002 u44 44) u108 108),Z1951,Z1951⟩,⟨(R u120 Z2762 120),Z7001,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z563,Z3881,Z563,Z563⟩,⟨Z1413,(R (R Z4867 u8 8) u72 72),Z1413,Z1413⟩,⟨(R Z2185 u108 108),(R (R Z6266 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z2983 124),Z7281,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z883,Z4086,Z883,Z883⟩,⟨(R u29 Z1508 29),Z5120,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2362 109),Z6540,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3216,(R (R Z7615 u44 44) u108 108),Z3216,Z3216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3293,Z7735,(R u65 Z19 65)⟩,⟨Z962,Z4211,Z962,Z962⟩,⟨(R u29 Z1565 29),Z5235,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2421 109),Z6588,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z167 u8 8),Z3538,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1131,Z4692,Z1131,Z1131⟩,⟨Z1822,Z5671,Z1822,Z1822⟩,⟨(R u49 Z2589 49),Z6812,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z491,Z3724,Z491,Z491⟩,⟨Z1345,(R (R Z4806 u8 8) u72 72),Z1345,Z1345⟩,⟨(R u39 Z2000 39),Z6084,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R u39 Z2807 39),Z7124,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z3991 u8 8) u72 72),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u124 Z1448 124),Z4912,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R Z2238 u108 108),Z6378,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3034 124),Z7495,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u124 Z3309 124),Z7773,(R u1 Z36 1)⟩,⟨Z998,Z4332,Z998,Z998⟩,⟨Z1606,Z5312,Z1606,Z1606⟩,⟨(R u49 Z2490 49),(R (R Z6644 u44 44) u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3581,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1173 u24 24),(R (R Z4746 u8 8) u72 72),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1860,Z5769,Z1860,Z1860⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R Z6856 u44 44) u108 108),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z511,Z3793,Z511,Z511⟩,⟨Z1370,(R (R Z4827 u8 8) u72 72),Z1370,Z1370⟩,⟨(R u45 Z2084 45),Z6146,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 (R u88 Z2876 88) 120),(R (R Z7181 u44 44) u108 108),(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4012 u8 8) u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1477 29),Z5003,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2317 109),Z6416,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R Z7546 u44 44) u108 108),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3384,Z7816,(R u65 Z68 65)⟩,⟨(R u88 Z1028 88),Z4487,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1712,Z5380,Z1712,Z1712⟩,⟨(R u113 Z2517 113),Z6700,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3633,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u120 (R u88 Z1242 88) 120),(R (R Z4767 u8 8) u72 72),(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z1930,Z5964,Z1930,Z1930⟩,⟨(R u113 Z2708 113),(R (R Z6910 u44 44) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z547,Z3857,Z547,Z547⟩,⟨Z1395,(R (R Z4849 u8 8) u72 72),Z1395,Z1395⟩,⟨(R Z2157 u44 44),Z6212,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u113 Z2927 113),(R (R Z7250 u44 44) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4046 u8 8) u72 72),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1496 93),Z5081,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2334 45),(R (R Z6506 u44 44) u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3180,Z7591,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3465,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1088 93),Z4583,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1761,Z5492,Z1761,Z1761⟩,⟨(R u113 Z2550 113),Z6763,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3684,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1316,(R (R Z4786 u8 8) u72 72),Z1316,Z1316⟩,⟨Z1969,Z6012,Z1969,Z1969⟩,⟨Z2769,Z7015,Z2769,Z2769⟩⟩,⟨⟨Z567,Z3885,Z567,Z567⟩,⟨Z1418,(R (R Z4874 u8 8) u72 72),Z1418,Z1418⟩,⟨Z2189,Z6278,Z2189,Z2189⟩,⟨(R u124 Z2987 124),Z7324,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z906,Z4099,Z906,Z906⟩,⟨(R u93 Z1528 93),Z5136,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2381,(R (R Z6544 u44 44) u108 108),Z2381,Z2381⟩,⟨Z3234,Z7622,Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u124 Z3297 124),Z7743,(R u65 Z23 65)⟩,⟨Z979,Z4231,Z979,Z979⟩,⟨(R u29 Z1569 29),Z5256,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u16 Z2445 16),(R (R Z6604 u44 44) u108 108),(R u16 Z2445 16),(R u16 Z2445 16)⟩⟩,⟨⟨Z182,Z3563,Z182,Z182⟩,⟨(R u88 Z1135 88),(R (R Z4733 u8 8) u72 72),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1830,Z5710,Z1830,Z1830⟩,⟨(R u113 Z2603 113),(R (R Z6832 u44 44) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z498,Z3738,Z498,Z498⟩,⟨Z1350,(R (R Z4812 u8 8) u72 72),Z1350,Z1350⟩,⟨Z2030,Z6106,Z2030,Z2030⟩,⟨(R u120 Z2818 120),(R (R Z7138 u44 44) u108 108),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z3995 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1453,Z4940,Z1453,Z1453⟩,⟨(R u45 Z2299 45),Z6390,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3045,(R (R Z7515 u44 44) u108 108),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3320,(R (R Z7779 u44 44) u108 108),(R u1 Z40 1)⟩,⟨Z1005,Z4379,Z1005,Z1005⟩,⟨(R u88 Z1637 88),Z5335,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u49 Z2497 49),(R (R Z6652 u44 44) u108 108),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z247,Z3591,Z247,Z247⟩,⟨(R u88 Z1181 88),(R (R Z4752 u8 8) u72 72),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1867,Z5801,Z1867,Z1867⟩,⟨(R (R Z2654 u56 56) u60 60),Z6862,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z518,Z3799,Z518,Z518⟩,⟨Z1380,(R (R Z4832 u8 8) u72 72),Z1380,Z1380⟩,⟨(R u45 Z2096 45),Z6156,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u120 Z2880 120),Z7206,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4022 u8 8) u72 72),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1484 93),Z5011,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2321 109),(R (R Z6424 u44 44) u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 (R Z3103 u108 108) 124),(R (R Z7551 u44 44) u108 108),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩⟩,⟨⟨⟨Z88,Z3437,(R (R Z7822 u44 44) u108 108),Z88⟩,⟨(R u88 Z1032 88),Z4519,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1729,Z5411,Z1729,Z1729⟩,⟨Z2522,Z6734,Z2522,Z2522⟩⟩,⟨⟨(R u39 Z318 39),Z3642,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R u29 Z1255 29),(R (R Z4771 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1940,Z5978,Z1940,Z1940⟩,⟨Z2731,Z6958,Z2731,Z2731⟩⟩,⟨⟨Z555,Z3873,Z555,Z555⟩,⟨Z1403,(R (R Z4854 u8 8) u72 72),Z1403,Z1403⟩,⟨(R Z2162 u44 44),Z6231,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2942,Z7259,Z2942,Z2942⟩⟩,⟨⟨(R u16 Z793 16),Z4051,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1500,Z5100,Z1500,Z1500⟩,⟨(R u45 Z2338 45),Z6516,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3202,Z7599,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3498,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1105,Z4595,Z1105,Z1105⟩,⟨(R u39 Z1770 39),Z5549,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2554 113),(R (R Z6772 u44 44) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3704,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1323,(R (R Z4790 u8 8) u72 72),Z1323,Z1323⟩,⟨Z1974,Z6024,Z1974,Z1974⟩,⟨(R u120 Z2773 120),Z7027,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z573,(R (R Z3974 u8 8) u72 72),Z573,Z573⟩,⟨Z1425,(R (R Z4887 u8 8) u72 72),Z1425,Z1425⟩,⟨(R Z2211 u44 44),Z6350,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2999,(R (R Z7355 u44 44) u108 108),Z2999,Z2999⟩⟩,⟨⟨Z930,Z4131,Z930,Z930⟩,⟨(R u93 Z1532 93),Z5150,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2385 45),Z6560,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3259,(R (R Z7698 u44 44) u108 108),Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u124 (R u120 Z3301 120) 124),(R (R Z7750 u44 44) u108 108),(R u65 Z27 65)⟩,⟨Z985,Z4274,Z985,Z985⟩,⟨(R u93 Z1583 93),Z5262,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2469,Z6616,Z2469,Z2469⟩⟩,⟨⟨(R Z189 u72 72),Z3569,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1148,(R (R Z4737 u8 8) u72 72),Z1148,Z1148⟩,⟨(R Z1840 u44 44),Z5724,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2613 113),Z6840,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z502,Z3758,Z502,Z502⟩,⟨Z1356,(R (R Z4816 u8 8) u72 72),Z1356,Z1356⟩,⟨Z2041,Z6126,Z2041,Z2041⟩,⟨Z2831,(R (R Z7152 u44 44) u108 108),Z2831,Z2831⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4002 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u124 Z1458 124),Z4955,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2305 45),Z6398,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 Z3082 124),Z7521,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3333,Z7795,(R u1 Z44 1)⟩,⟨(R u88 Z1020 88),Z4399,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5353,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2508 113),Z6664,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z281,Z3596,Z281,Z281⟩,⟨Z1200,(R (R Z4756 u8 8) u72 72),Z1200,Z1200⟩,⟨Z1871,Z5868,Z1871,Z1871⟩,⟨(R u124 Z2663 124),(R (R Z6867 u44 44) u108 108),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z536,Z3814,Z536,Z536⟩,⟨Z1384,(R (R Z4838 u8 8) u72 72),Z1384,Z1384⟩,⟨(R u109 Z2116 109),Z6177,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 (R u88 Z2884 88) 120),(R (R Z7220 u44 44) u108 108),(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4027 u8 8) u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1488 93),Z5027,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2325 109),Z6434,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7560,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3454,(R (R Z7829 u44 44) u108 108),(R u1 Z92 1)⟩,⟨(R u29 Z1044 29),Z4547,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1736,Z5436,Z1736,Z1736⟩,⟨(R u49 Z2526 49),Z6748,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z340,Z3671,Z340,Z340⟩,⟨(R u93 Z1292 93),(R (R Z4775 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1947,Z5996,Z1947,Z1947⟩,⟨Z2751,(R (R Z6985 u44 44) u108 108),Z2751,Z2751⟩⟩,⟨⟨Z559,Z3877,Z559,Z559⟩,⟨Z1409,(R (R Z4861 u8 8) u72 72),Z1409,Z1409⟩,⟨Z2180,Z6244,Z2180,Z2180⟩,⟨(R Z2970 u60 60),(R (R Z7273 u44 44) u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4071,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1504 29),Z5105,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2358 109),Z6532,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3207,Z7611,Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z150,Z3506,Z150,Z150⟩,⟨(R Z1118 u24 24),Z4619,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1812 u103 103),Z5606,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2558 113),(R (R Z6799 u44 44) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z471,Z3712,Z471,Z471⟩,⟨Z1330,(R (R Z4797 u8 8) u72 72),Z1330,Z1330⟩,⟨(R u39 Z1980 39),Z6048,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨Z2777,Z7067,Z2777,Z2777⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z3979 u8 8) u72 72),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1439 u60 60),(R (R Z4893 u8 8) u72 72),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2215,Z6358,Z2215,Z2215⟩,⟨(R Z3023 u60 60),(R (R Z7370 u44 44) u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z934,Z4162,Z934,Z934⟩,⟨(R u93 Z1536 93),Z5203,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2395 45),(R (R Z6573 u44 44) u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3264,Z7711,Z3264,Z3264⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3286 u56 56) u60 60),Z7732,(R u1 Z6 1)⟩,⟨Z958,Z4195,Z958,Z958⟩,⟨(R u29 Z1556 29),Z5217,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2411 109),Z6579,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R Z164 u8 8),Z3533,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u88 Z1124 88),Z4671,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1818,Z5654,Z1818,Z1818⟩,⟨(R u49 Z2578 49),Z6807,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z486,Z3719,Z486,Z486⟩,⟨Z1341,(R (R Z4802 u8 8) u72 72),Z1341,Z1341⟩,⟨(R u39 Z1996 39),(R (R Z6074 u44 44) u108 108),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u39 Z2801 39),Z7096,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z605,(R (R Z3986 u8 8) u72 72),Z605,Z605⟩,⟨Z1445,Z4908,Z1445,Z1445⟩,⟨Z2235,Z6368,Z2235,Z2235⟩,⟨(R u124 Z3031 124),Z7490,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3306,(R (R Z7769 u44 44) u108 108),(R u65 Z32 65)⟩,⟨Z992,Z4291,Z992,Z992⟩,⟨(R u93 Z1594 93),Z5296,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2485 u80 80),(R (R Z6636 u44 44) u108 108),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u1 Z195 1),Z3577,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1170 u24 24),(R (R Z4742 u8 8) u72 72),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1854,Z5752,Z1854,Z1854⟩,⟨Z2626,Z6848,Z2626,Z2626⟩⟩,⟨⟨Z508,Z3765,Z508,Z508⟩,⟨Z1364,(R (R Z4824 u8 8) u72 72),Z1364,Z1364⟩,⟨(R u120 Z2073 120),(R (R Z6142 u44 44) u108 108),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 Z2872 120),Z7163,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z714,(R (R Z4008 u8 8) u72 72),Z714,Z714⟩,⟨(R u29 Z1473 29),Z4991,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2314 109),Z6412,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3091 124),Z7533,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3352,Z7805,(R u65 Z65 65)⟩,⟨Z1025,Z4451,Z1025,Z1025⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5375,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2513 113),Z6692,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3619,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u120 (R u88 Z1236 88) 120),(R (R Z4762 u8 8) u72 72),(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨(R Z1920 u103 103),Z5956,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u124 Z2674 124),Z6877,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z544,Z3848,Z544,Z544⟩,⟨Z1390,(R (R Z4844 u8 8) u72 72),Z1390,Z1390⟩,⟨Z2144,Z6200,Z2144,Z2144⟩,⟨(R u49 Z2901 49),(R (R Z7241 u44 44) u108 108),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z4042 u8 8) u72 72),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1493 93),Z5076,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2331 45),Z6500,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3158,Z7583,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3462,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1077 93),Z4562,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1756,Z5462,Z1756,Z1756⟩,⟨(R u49 Z2531 49),(R (R Z6757 u44 44) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3679,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1310,(R (R Z4783 u8 8) u72 72),Z1310,Z1310⟩,⟨Z1962,(R (R Z6004 u44 44) u108 108),Z1962,Z1962⟩,⟨(R u120 Z2763 120),(R (R Z7002 u44 44) u108 108),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z564,Z3882,Z564,Z564⟩,⟨Z1414,(R (R Z4869 u8 8) u72 72),Z1414,Z1414⟩,⟨(R Z2186 u108 108),(R (R Z6268 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z2984 124),(R (R Z7313 u44 44) u108 108),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z894,Z4087,Z894,Z894⟩,⟨(R u29 Z1509 29),Z5126,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2363 109),(R (R Z6541 u44 44) u108 108),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3229,(R (R Z7617 u44 44) u108 108),Z3229,Z3229⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3294,Z7740,(R u65 Z20 65)⟩,⟨Z967,Z4215,Z967,Z967⟩,⟨(R u29 Z1566 29),Z5247,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2424 109),Z6592,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z175,Z3540,Z175,Z175⟩,⟨(R u88 Z1132 88),Z4707,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1824,Z5691,Z1824,Z1824⟩,⟨(R u49 Z2590 49),Z6813,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z492,Z3733,Z492,Z492⟩,⟨Z1347,(R (R Z4807 u8 8) u72 72),Z1347,Z1347⟩,⟨(R u39 Z2001 39),Z6086,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R Z2809 u56 56),Z7126,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z3992 u8 8) u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u124 Z1449 124),Z4924,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R Z2239 u108 108),Z6380,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z3035 124),Z7496,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u120 Z3310 120),Z7775,(R u1 Z37 1)⟩,⟨Z999,Z4343,Z999,Z999⟩,⟨(R u16 Z1616 16),Z5314,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u49 Z2492 49),(R (R Z6648 u44 44) u108 108),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3582,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1175 88),(R (R Z4749 u8 8) u72 72),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1863,Z5781,Z1863,Z1863⟩,⟨(R Z2651 u56 56),Z6857,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z512,Z3794,Z512,Z512⟩,⟨Z1375,(R (R Z4828 u8 8) u72 72),Z1375,Z1375⟩,⟨(R u45 Z2089 45),Z6148,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u120 Z2877 120),Z7184,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4014 u8 8) u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1478 29),Z5005,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2318 109),Z6418,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3100 124),(R (R Z7547 u44 44) u108 108),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3385,(R (R Z7818 u44 44) u108 108),(R u65 Z69 65)⟩,⟨Z1029,Z4491,Z1029,Z1029⟩,⟨Z1723,Z5381,Z1723,Z1723⟩,⟨(R u113 Z2518 113),Z6704,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3635,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u120 (R u88 Z1245 88) 120),(R (R Z4768 u8 8) u72 72),(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨Z1931,Z5968,Z1931,Z1931⟩,⟨(R u113 Z2714 113),Z6922,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z548,Z3861,Z548,Z548⟩,⟨Z1396,(R (R Z4850 u8 8) u72 72),Z1396,Z1396⟩,⟨(R Z2158 u44 44),Z6216,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u113 Z2928 113),Z7251,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4047 u8 8) u72 72),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1497 93),Z5086,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2335 45),(R (R Z6508 u44 44) u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3181,Z7594,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3467,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1091,Z4584,Z1091,Z1091⟩,⟨Z1762,Z5521,Z1762,Z1762⟩,⟨(R u113 Z2551 113),Z6766,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3686,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1317,(R (R Z4787 u8 8) u72 72),Z1317,Z1317⟩,⟨Z1971,Z6014,Z1971,Z1971⟩,⟨Z2770,(R (R Z7016 u44 44) u108 108),Z2770,Z2770⟩⟩,⟨⟨Z568,Z3886,Z568,Z568⟩,⟨Z1419,(R (R Z4875 u8 8) u72 72),Z1419,Z1419⟩,⟨Z2205,Z6280,Z2205,Z2205⟩,⟨(R u124 Z2988 124),Z7331,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z907,Z4114,Z907,Z907⟩,⟨(R u93 Z1529 93),Z5137,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2382,Z6548,Z2382,Z2382⟩,⟨Z3235,Z7626,Z3235,Z3235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u120 Z3298 120),Z7747,(R u65 Z24 65)⟩,⟨Z980,Z4235,Z980,Z980⟩,⟨(R u93 Z1580 93),Z5257,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u16 Z2451 16),Z6606,(R u16 Z2451 16),(R u16 Z2451 16)⟩⟩,⟨⟨Z183,Z3564,Z183,Z183⟩,⟨(R u88 Z1137 88),(R (R Z4734 u8 8) u72 72),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1831,Z5712,Z1831,Z1831⟩,⟨(R u113 Z2604 113),Z6833,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z499,Z3739,Z499,Z499⟩,⟨Z1353,(R (R Z4813 u8 8) u72 72),Z1353,Z1353⟩,⟨(R u39 Z2031 39),Z6114,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u120 Z2820 120),Z7144,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z3998 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u124 Z1454 124),Z4942,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u45 Z2301 45),Z6392,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3051,Z7516,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3323,(R (R Z7781 u44 44) u108 108),(R u1 Z41 1)⟩,⟨Z1009,Z4384,Z1009,Z1009⟩,⟨(R u88 Z1643 88),Z5340,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2505 49),Z6656,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z256,Z3593,Z256,Z256⟩,⟨(R u88 Z1184 88),(R (R Z4753 u8 8) u72 72),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R Z1868 u108 108),Z5806,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u124 (R u120 Z2659 120) 124),(R (R Z6863 u44 44) u108 108),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z519,Z3800,Z519,Z519⟩,⟨Z1381,(R (R Z4833 u8 8) u72 72),Z1381,Z1381⟩,⟨Z2107,Z6160,Z2107,Z2107⟩,⟨(R u120 (R u88 Z2881 88) 120),(R (R Z7208 u44 44) u108 108),(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨Z750,(R (R Z4023 u8 8) u72 72),Z750,Z750⟩,⟨(R u93 Z1485 93),Z5014,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2322 109),Z6426,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 (R Z3104 u108 108) 124),Z7552,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3439,(R (R Z7823 u44 44) u108 108),(R u1 Z89 1)⟩,⟨(R u88 Z1033 88),Z4527,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1730,Z5417,Z1730,Z1730⟩,⟨(R u49 Z2523 49),Z6735,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u39 Z319 39),Z3649,(R u39 Z319 39),(R u39 Z319 39)⟩,⟨(R u93 Z1281 93),(R (R Z4772 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1943,Z5980,Z1943,Z1943⟩,⟨Z2734,(R (R Z6964 u44 44) u108 108),Z2734,Z2734⟩⟩,⟨⟨Z556,Z3874,Z556,Z556⟩,⟨Z1406,(R (R Z4857 u8 8) u72 72),Z1406,Z1406⟩,⟨Z2170,Z6238,Z2170,Z2170⟩,⟨Z2946,Z7260,Z2946,Z2946⟩⟩,⟨⟨(R u16 Z796 16),Z4055,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1501 29),Z5101,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2339 45),Z6518,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3203,Z7604,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3501,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1114,Z4599,Z1114,Z1114⟩,⟨Z1789,Z5552,Z1789,Z1789⟩,⟨(R u113 Z2555 113),Z6793,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3707,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1327,(R (R Z4792 u8 8) u72 72),Z1327,Z1327⟩,⟨Z1975,Z6032,Z1975,Z1975⟩,⟨(R u120 Z2774 120),Z7030,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z3975 u8 8) u72 72),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1427,(R (R Z4888 u8 8) u72 72),Z1427,Z1427⟩,⟨(R Z2212 u44 44),Z6351,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3012,Z7360,Z3012,Z3012⟩⟩,⟨⟨Z931,Z4143,Z931,Z931⟩,⟨(R u93 Z1533 93),Z5158,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2386 45),Z6564,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3260,Z7704,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u124 Z3302 124),(R (R Z7753 u44 44) u108 108),(R u65 Z28 65)⟩,⟨Z986,Z4276,Z986,Z986⟩,⟨(R u93 Z1590 93),Z5266,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2475,Z6620,Z2475,Z2475⟩⟩,⟨⟨(R Z190 u72 72),Z3570,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1160,(R (R Z4738 u8 8) u72 72),Z1160,Z1160⟩,⟨Z1845,Z5736,Z1845,Z1845⟩,⟨(R u113 Z2614 113),(R (R Z6841 u44 44) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z503,Z3759,Z503,Z503⟩,⟨Z1357,(R (R Z4817 u8 8) u72 72),Z1357,Z1357⟩,⟨(R (R Z2056 u8 8) u56 56),Z6128,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R Z2839 u103 103),(R (R Z7153 u44 44) u108 108),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4003 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u124 Z1459 124),Z4978,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u45 Z2306 45),Z6400,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3083 124),Z7522,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3335,(R (R Z7797 u44 44) u108 108),(R u1 Z45 1)⟩,⟨(R u88 Z1021 88),Z4427,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5354,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2509 113),Z6668,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z282,Z3613,Z282,Z282⟩,⟨(R u88 Z1229 88),(R (R Z4757 u8 8) u72 72),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5874,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u124 (R u120 Z2665 120) 124),(R (R Z6868 u44 44) u108 108),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z539,Z3818,Z539,Z539⟩,⟨Z1385,(R (R Z4839 u8 8) u72 72),Z1385,Z1385⟩,⟨(R u109 Z2121 109),Z6178,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 (R u88 Z2885 88) 120),Z7221,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4028 u8 8) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1489 93),Z5028,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2326 109),Z6436,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7565,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3455,(R (R Z7831 u44 44) u108 108),(R u1 Z100 1)⟩,⟨(R u29 Z1051 29),Z4548,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1749,Z5441,Z1749,Z1749⟩,⟨(R u49 Z2527 49),Z6753,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z343,Z3672,Z343,Z343⟩,⟨(R u93 Z1293 93),(R (R Z4777 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1948,Z5998,Z1948,Z1948⟩,⟨Z2754,(R (R Z6994 u44 44) u108 108),Z2754,Z2754⟩⟩,⟨⟨Z560,Z3878,Z560,Z560⟩,⟨Z1410,(R (R Z4862 u8 8) u72 72),Z1410,Z1410⟩,⟨Z2182,Z6256,Z2182,Z2182⟩,⟨(R u124 Z2973 124),(R (R Z7275 u44 44) u108 108),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4075,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1505 29),Z5113,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2359 109),Z6533,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3208,(R (R Z7612 u44 44) u108 108),Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z156,Z3527,Z156,Z156⟩,⟨(R Z1119 u24 24),Z4651,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1813 u103 103),Z5610,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2574,Z6800,Z2574,Z2574⟩⟩,⟨⟨Z472,Z3713,Z472,Z472⟩,⟨Z1332,(R (R Z4798 u8 8) u72 72),Z1332,Z1332⟩,⟨(R u39 Z1983 39),Z6052,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2778,Z7084,Z2778,Z2778⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z3980 u8 8) u72 72),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1440,(R (R Z4896 u8 8) u72 72),Z1440,Z1440⟩,⟨Z2229,Z6359,Z2229,Z2229⟩,⟨(R u124 Z3026 124),Z7376,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z936,Z4163,Z936,Z936⟩,⟨Z1552,Z5206,Z1552,Z1552⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z6574 u44 44) u108 108),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3267,(R (R Z7712 u44 44) u108 108),Z3267,Z3267⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u124 Z3291 124),Z7733,(R u1 Z11 1)⟩,⟨Z959,Z4203,Z959,Z959⟩,⟨(R u29 Z1557 29),Z5221,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2412 109),Z6580,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z165,Z3534,Z165,Z165⟩,⟨(R u88 Z1125 88),Z4675,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1819,Z5661,Z1819,Z1819⟩,⟨(R u49 Z2579 49),Z6809,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z488,Z3721,Z488,Z488⟩,⟨Z1343,(R (R Z4803 u8 8) u72 72),Z1343,Z1343⟩,⟨(R u39 Z1998 39),(R (R Z6076 u44 44) u108 108),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2802,Z7103,Z2802,Z2802⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z3988 u8 8) u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u124 Z1446 124),Z4910,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R Z2236 u108 108),(R (R Z6374 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z3032 124),Z7492,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u124 (R u120 Z3307 120) 124),Z7770,(R u65 Z34 65)⟩,⟨Z993,Z4311,Z993,Z993⟩,⟨(R u93 Z1595 93),Z5302,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z6640 u44 44) u108 108),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z221 65),Z3578,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1171 u24 24),(R (R Z4744 u8 8) u72 72),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1856,Z5759,Z1856,Z1856⟩,⟨Z2628,(R (R Z6849 u44 44) u108 108),Z2628,Z2628⟩⟩,⟨⟨Z509,Z3767,Z509,Z509⟩,⟨Z1368,(R (R Z4825 u8 8) u72 72),Z1368,Z1368⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z6143 u44 44) u108 108),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u120 (R u88 Z2873 88) 120),Z7177,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4010 u8 8) u72 72),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1474 29),Z5001,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2315 109),Z6414,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3093 124),Z7538,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3357,Z7807,(R u65 Z66 65)⟩,⟨(R u88 Z1026 88),Z4463,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5376,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2514 113),Z6694,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3620,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u88 Z1238 88),(R (R Z4763 u8 8) u72 72),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1924,Z5958,Z1924,Z1924⟩,⟨(R u49 Z2682 49),Z6897,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z545,Z3854,Z545,Z545⟩,⟨Z1393,(R (R Z4847 u8 8) u72 72),Z1393,Z1393⟩,⟨Z2146,(R (R Z6206 u44 44) u108 108),Z2146,Z2146⟩,⟨(R u49 Z2908 49),Z7248,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z4043 u8 8) u72 72),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1494 93),Z5078,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2332 45),Z6502,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3169,Z7587,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3463,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1082 93),Z4563,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1759,Z5471,Z1759,Z1759⟩,⟨(R u49 Z2532 49),Z6759,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3680,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1311,(R (R Z4784 u8 8) u72 72),Z1311,Z1311⟩,⟨Z1963,Z6006,Z1963,Z1963⟩,⟨(R u120 Z2764 120),Z7008,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z565,Z3883,Z565,Z565⟩,⟨Z1415,(R (R Z4870 u8 8) u72 72),Z1415,Z1415⟩,⟨Z2187,Z6270,Z2187,Z2187⟩,⟨(R u124 Z2985 124),Z7319,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z896,Z4094,Z896,Z896⟩,⟨(R u29 Z1510 29),Z5128,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2364 109),(R (R Z6542 u44 44) u108 108),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3232,Z7618,Z3232,Z3232⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 (R u120 Z3295 120) 124),(R (R Z7741 u44 44) u108 108),(R u65 Z21 65)⟩,⟨Z970,Z4219,Z970,Z970⟩,⟨(R u29 Z1567 29),Z5252,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2433 u103 103),Z6596,(R Z2433 u103 103),(R Z2433 u103 103)⟩⟩,⟨⟨Z176,Z3542,Z176,Z176⟩,⟨(R u88 Z1133 88),Z4731,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1825,Z5707,Z1825,Z1825⟩,⟨(R u49 Z2591 49),Z6815,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z496,Z3735,Z496,Z496⟩,⟨Z1348,(R (R Z4808 u8 8) u72 72),Z1348,Z1348⟩,⟨(R u39 Z2002 39),Z6088,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u120 Z2815 120),Z7129,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z3993 u8 8) u72 72),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1451,Z4926,Z1451,Z1451⟩,⟨(R Z2240 u108 108),Z6386,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3041,Z7498,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3318,(R (R Z7776 u44 44) u108 108),(R u1 Z38 1)⟩,⟨Z1003,Z4347,Z1003,Z1003⟩,⟨(R u16 Z1625 16),Z5317,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 Z2493 49),(R (R Z6649 u44 44) u108 108),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3585,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1177 88),(R (R Z4750 u8 8) u72 72),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R Z1865 u108 108),Z5788,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2652 u60 60),Z6858,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z513,Z3795,Z513,Z513⟩,⟨Z1376,(R (R Z4829 u8 8) u72 72),Z1376,Z1376⟩,⟨(R u45 Z2090 45),Z6152,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u120 Z2878 120),Z7202,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z722,(R (R Z4015 u8 8) u72 72),Z722,Z722⟩,⟨(R u29 Z1480 29),Z5006,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2319 109),Z6420,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 (R Z3101 u108 108) 124),(R (R Z7548 u44 44) u108 108),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3417,(R (R Z7819 u44 44) u108 108),(R u65 Z70 65)⟩,⟨Z1030,Z4507,Z1030,Z1030⟩,⟨Z1724,Z5383,Z1724,Z1724⟩,⟨(R u113 Z2519 113),(R (R Z6724 u44 44) u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z300,Z3639,Z300,Z300⟩,⟨(R u88 (R Z1248 u72 72) 88),(R (R Z4769 u8 8) u72 72),(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨Z1936,Z5974,Z1936,Z1936⟩,⟨(R u113 Z2719 113),Z6948,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z550,Z3866,Z550,Z550⟩,⟨Z1400,(R (R Z4852 u8 8) u72 72),Z1400,Z1400⟩,⟨(R Z2159 u44 44),Z6218,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u113 Z2933 113),Z7257,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u16 Z789 16),(R (R Z4048 u8 8) u72 72),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1498 93),Z5087,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2336 45),Z6510,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3182,Z7596,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3488,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1095,Z4587,Z1095,Z1095⟩,⟨Z1763,Z5527,Z1763,Z1763⟩,⟨(R u113 Z2552 113),Z6768,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3688,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1321,(R (R Z4788 u8 8) u72 72),Z1321,Z1321⟩,⟨Z1972,Z6016,Z1972,Z1972⟩,⟨(R u120 Z2771 120),(R (R Z7017 u44 44) u108 108),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u16 Z570 16),Z3889,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1421,(R (R Z4883 u8 8) u72 72),Z1421,Z1421⟩,⟨Z2209,Z6288,Z2209,Z2209⟩,⟨Z2991,(R (R Z7346 u44 44) u108 108),Z2991,Z2991⟩⟩,⟨⟨Z923,Z4115,Z923,Z923⟩,⟨(R u93 Z1530 93),Z5142,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2383 45),Z6552,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3237,(R (R Z7690 u44 44) u108 108),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 Z3299 120),(R (R Z7748 u44 44) u108 108),(R u65 Z25 65)⟩,⟨Z983,Z4247,Z983,Z983⟩,⟨(R u93 Z1581 93),Z5259,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u16 Z2455 16),Z6608,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z187,Z3566,Z187,Z187⟩,⟨Z1140,(R (R Z4735 u8 8) u72 72),Z1140,Z1140⟩,⟨Z1834,Z5716,Z1834,Z1834⟩,⟨(R u113 Z2605 113),Z6834,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z500,Z3741,Z500,Z500⟩,⟨Z1354,(R (R Z4814 u8 8) u72 72),Z1354,Z1354⟩,⟨(R u39 Z2032 39),Z6118,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u120 Z2822 120),(R (R Z7145 u44 44) u108 108),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z3999 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u124 Z1455 124),Z4943,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2302 45),Z6396,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 Z3079 124),Z7518,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3325,Z7784,(R u1 Z42 1)⟩,⟨(R u88 Z1016 88),Z4387,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u88 Z1650 88),Z5342,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2506 113),Z6658,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z265,Z3594,Z265,Z265⟩,⟨Z1190,(R (R Z4754 u8 8) u72 72),Z1190,Z1190⟩,⟨(R Z1869 u108 108),Z5816,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u120 Z2660 120),(R (R Z6864 u44 44) u108 108),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z522,Z3811,Z522,Z522⟩,⟨Z1382,(R (R Z4836 u8 8) u72 72),Z1382,Z1382⟩,⟨(R u109 Z2110 109),Z6167,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 (R u88 Z2882 88) 120),Z7212,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨Z767,(R (R Z4024 u8 8) u72 72),Z767,Z767⟩,⟨(R u93 Z1486 93),Z5020,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2323 109),Z6428,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3105,Z7554,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3451,(R (R Z7824 u44 44) u108 108),(R u1 Z90 1)⟩,⟨(R u88 Z1034 88),Z4531,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1733,Z5426,Z1733,Z1733⟩,⟨(R u49 Z2524 49),Z6737,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u39 Z320 39),Z3652,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u93 Z1286 93),(R (R Z4773 u8 8) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1945,Z5986,Z1945,Z1945⟩,⟨Z2742,Z6970,Z2742,Z2742⟩⟩,⟨⟨Z557,Z3875,Z557,Z557⟩,⟨Z1407,(R (R Z4858 u8 8) u72 72),Z1407,Z1407⟩,⟨Z2171,Z6241,Z2171,Z2171⟩,⟨Z2952,Z7264,Z2952,Z2952⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4058,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1502 29),Z5103,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2356 109),Z6524,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3205,(R (R Z7605 u44 44) u108 108),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3503,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1116 u24 24),Z4603,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1799,Z5557,Z1799,Z1799⟩,⟨(R u113 Z2556 113),Z6795,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z455,Z3708,Z455,Z455⟩,⟨Z1328,(R (R Z4793 u8 8) u72 72),Z1328,Z1328⟩,⟨Z1976,Z6036,Z1976,Z1976⟩,⟨(R u120 Z2775 120),Z7037,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z3976 u8 8) u72 72),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1430,(R (R Z4889 u8 8) u72 72),Z1430,Z1430⟩,⟨(R Z2213 u44 44),Z6352,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3018,(R (R Z7363 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨Z932,Z4147,Z932,Z932⟩,⟨(R u93 Z1534 93),Z5163,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6568,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3261,(R (R Z7705 u44 44) u108 108),Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u124 Z3303 124),Z7754,(R u65 Z29 65)⟩,⟨Z988,Z4280,Z988,Z988⟩,⟨(R u93 Z1591 93),Z5278,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2482 u108 108),(R (R Z6630 u44 44) u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z191,Z3572,Z191,Z191⟩,⟨Z1161,(R (R Z4739 u8 8) u72 72),Z1161,Z1161⟩,⟨Z1847,Z5742,Z1847,Z1847⟩,⟨(R u113 Z2615 113),Z6843,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z504,Z3761,Z504,Z504⟩,⟨Z1359,(R (R Z4819 u8 8) u72 72),Z1359,Z1359⟩,⟨Z2067,Z6132,Z2067,Z2067⟩,⟨(R u120 Z2867 120),(R (R Z7156 u44 44) u108 108),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z671,(R (R Z4004 u8 8) u72 72),Z671,Z671⟩,⟨Z1460,Z4981,Z1460,Z1460⟩,⟨(R u45 Z2308 45),Z6406,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 Z3085 124),(R (R Z7524 u44 44) u108 108),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3337,(R (R Z7798 u44 44) u108 108),(R u65 Z62 65)⟩,⟨(R u88 Z1022 88),Z4442,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5362,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2510 113),Z6672,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z290,Z3614,Z290,Z290⟩,⟨(R u120 (R u88 Z1231 88) 120),(R (R Z4758 u8 8) u72 72),(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨(R u109 Z1905 109),(R (R Z5926 u44 44) u108 108),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2666 120),Z6869,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z541,Z3823,Z541,Z541⟩,⟨Z1386,(R (R Z4840 u8 8) u72 72),Z1386,Z1386⟩,⟨(R u109 Z2122 109),Z6180,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 (R u88 Z2886 88) 120),Z7224,(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4030 u8 8) u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1490 93),Z5058,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2328 109),Z6440,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7580,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3456,(R (R Z7832 u44 44) u108 108),(R u1 Z102 1)⟩,⟨(R u29 Z1057 29),Z4551,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1750,Z5442,Z1750,Z1750⟩,⟨(R u49 Z2528 49),Z6754,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3674,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1304,(R (R Z4778 u8 8) u72 72),Z1304,Z1304⟩,⟨Z1949,Z6000,Z1949,Z1949⟩,⟨(R Z2755 u56 56),Z6995,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z561,Z3879,Z561,Z561⟩,⟨Z1411,(R (R Z4863 u8 8) u72 72),Z1411,Z1411⟩,⟨(R Z2183 u108 108),Z6258,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z2975 124),(R (R Z7276 u44 44) u108 108),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4079,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1506 29),Z5114,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2360 109),Z6535,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3209,(R (R Z7613 u44 44) u108 108),Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z161,Z3528,Z161,Z161⟩,⟨Z1120,Z4655,Z1120,Z1120⟩,⟨(R Z1814 u103 103),Z5618,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2575,Z6801,Z2575,Z2575⟩⟩,⟨⟨Z475,Z3715,Z475,Z475⟩,⟨Z1333,(R (R Z4799 u8 8) u72 72),Z1333,Z1333⟩,⟨(R u39 Z1984 39),Z6064,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2780,(R (R Z7088 u44 44) u108 108),Z2780,Z2780⟩⟩,⟨⟨Z593,(R (R Z3982 u8 8) u72 72),Z593,Z593⟩,⟨Z1442,(R (R Z4897 u8 8) u72 72),Z1442,Z1442⟩,⟨Z2230,Z6360,Z2230,Z2230⟩,⟨(R u124 Z3028 124),(R (R Z7377 u44 44) u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z941,Z4167,Z941,Z941⟩,⟨Z1553,Z5207,Z1553,Z1553⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z6575 u44 44) u108 108),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3268,(R (R Z7717 u44 44) u108 108),Z3268,Z3268⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33870 ok33870)
