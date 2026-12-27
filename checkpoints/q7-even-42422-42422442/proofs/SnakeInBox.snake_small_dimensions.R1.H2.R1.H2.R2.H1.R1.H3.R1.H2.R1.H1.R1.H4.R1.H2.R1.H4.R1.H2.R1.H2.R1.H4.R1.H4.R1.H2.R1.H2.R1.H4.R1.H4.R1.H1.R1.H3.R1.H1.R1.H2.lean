import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s23131 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1144014371850010678) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 64324987297813) (lf 7822338316140471222316) (lf 64324987297813) (lf 64324987297813)) (node (lf 1007711) (lf 8560117987306438590472) (lf 1007711) (lf 1007711)) (lf 1040481)) (node (node (lf 1155085) (lf 136347495235600) (lf 1155085) (lf 1155085)) (node (lf 94905178124558540946620442) (lf 1144013269855109172) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 7852564549) (lf 91269397528596) (lf 7852564549) (lf 7852564549)) (lf 3359035)) (node (node (lf 10478164998020038606868) (lf 1116987273641295900) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 125907571875973) (lf 16845438984) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449960495) (lf 1071984266475061352) (lf 7449960495) (lf 7449960495)) (lf 13086556176)) (node (node (lf 24741897609229) (lf 112156629106718) (lf 24741897609229) (lf 24741897609229)) (node (lf 8117504253868195217548) (lf 1044936276874952760) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 69826975162455) (lf 112155286634531))) (node (node (node (lf 1089541) (lf 1117009263874179139) (lf 1089541) (lf 1089541)) (node (lf 9002857885867424645268) (lf 9372080991117006307372) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1663131) (lf 8559928838321111941132) (lf 1663131) (lf 1663131)) (lf 3326217)) (node (node (lf 11745222795) (lf 1116988373152940048) (lf 11745222795) (lf 11745222795)) (node (lf 9224227824150015983770) (lf 9298276005921082507318) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7047274535) (lf 8707610890496253411364) (lf 7047274535) (lf 7047274535)) (lf 3424597)) (node (node (lf 29140078370853) (lf 954875276826345500) (lf 29140078370853) (lf 29140078370853)) (node (lf 14430036103) (lf 747682759824424974) (lf 14430036103) (lf 14430036103)) (node (lf 909393) (lf 114362363281476) (lf 909393) (lf 909393)) (lf 136350381572112)) (node (node (lf 103915728511117) (lf 94564442800168) (lf 103915728511117) (lf 103915728511117)) (node (lf 1071978771065127054) (lf 1130533262801600592) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 135805189939383) (lf 963864884029186092))) (node (node (node (lf 7231862348606289805445) (lf 139646433230915) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 135801968418967) (lf 9150503890549486485550) (lf 135801968418967) (lf 135801968418967)) (node (lf 1826911) (lf 1062946278478807052) (lf 1826911) (lf 1826911)) (lf 3440927)) (node (node (lf 46732801187861) (lf 963882476215304208) (lf 46732801187861) (lf 46732801187861)) (node (lf 8523341879) (lf 9150548943038434689100) (lf 8523341879) (lf 8523341879)) (node (lf 108807751456828358694338600) (lf 936845490657034278) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3342691)) (node (node (lf 88859811120682653817520134) (lf 1135043453861691420) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128106595131529) (lf 138000521789476) (lf 128106595131529) (lf 128106595131529)) (lf 66528305913909) (lf 116561319460892)) (node (node (lf 11142328850567594819598) (lf 918844280247222312) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16309215443) (lf 1130537662458789992) (lf 16309215443) (lf 16309215443)) (lf 136905708339384) (lf 963877534318641198))) (node (node (node (lf 13356032135) (lf 117653515763728) (lf 13356032135) (lf 13356032135)) (node (lf 12416639157) (lf 819754094670823476) (lf 12416639157) (lf 12416639157)) (node (lf 1876163) (lf 6789140487533087719438) (lf 1876163) (lf 1876163)) (lf 3506477)) (node (node (lf 14429642887) (lf 1144050653250650128) (lf 14429642887) (lf 14429642887)) (node (lf 1597507) (lf 9372062999808240975958) (lf 1597507) (lf 1597507)) (node (lf 7315497005) (lf 127554489745446) (lf 7315497005) (lf 7315497005)) (lf 3219847)) (node (node (lf 57727112224777) (lf 1116988373152940062) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928551710789) (lf 1130533259983028262) (lf 59928551710789) (lf 59928551710789)) (lf 136905641074869) (lf 100066497314846)) (node (node (lf 1466419) (lf 136347495694376) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 6789140484234552836104) (lf 1761367) (lf 1761367)) (lf 1139548160517701820) (lf 98966986031156)))) (node (node (node (node (lf 1335429) (lf 963882483530252364) (lf 1335429) (lf 1335429)) (node (lf 93091568025196665124454420) (lf 9371864818334892130348) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1810643) (lf 7674728314962298044424) (lf 1810643) (lf 1810643)) (lf 991329)) (node (node (lf 42334217805837) (lf 819749693805658128) (lf 42334217805837) (lf 42334217805837)) (node (lf 1548443) (lf 900819987475267638) (lf 1548443) (lf 1548443)) (node (lf 15638241477) (lf 8560117993903508357140) (lf 15638241477) (lf 15638241477)) (lf 3506491)) (node (node (lf 10551960965571011592206) (lf 1116988373152940060) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 7822338331541218279556) (lf 1130484879725854732) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 17114718443) (lf 114361557975096) (lf 17114718443) (lf 17114718443)) (lf 107214061027344)) (node (node (lf 11068316684945203691532) (lf 1117009263874179102) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8707854109071898083468) (lf 1130517868833275972) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 136905775538359) (lf 6442778659))) (node (node (node (lf 1409392645) (lf 117660831187030) (lf 1409392645) (lf 1409392645)) (node (lf 31339772698647) (lf 9150395804158429397038) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510321741) (lf 6125057699778824273932) (lf 6510321741) (lf 6510321741)) (lf 3457297)) (node (node (lf 44531361898505) (lf 98962489376784) (lf 44531361898505) (lf 44531361898505)) (node (lf 4094009373) (lf 9371864833728054919240) (lf 4094009373) (lf 4094009373)) (node (lf 16577798375) (lf 1062946280089419812) (lf 16577798375) (lf 16577798375)) (lf 3539287)) (node (node (lf 55528894341157) (lf 1135019264605519900) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120453701) (lf 1130512367651176462) (lf 44535120453701) (lf 44535120453701)) (node (lf 860241) (lf 8560226107782356140102) (lf 860241) (lf 860241)) (lf 138551552344080)) (node (node (lf 6936768500368374268044) (lf 1135002771930857512) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436448841) (lf 15570526312) (lf 5436448841) (lf 5436448841)) (lf 9372058511608756486326) (lf 1116987273641484332))) (node (node (node (lf 4764852231) (lf 1135043458626453624) (lf 4764852231) (lf 4764852231)) (node (lf 9076653869361651925158) (lf 9298113871936450363438) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8523604055) (lf 8707691942095406694412) (lf 8523604055) (lf 8523604055)) (lf 3260709)) (node (node (lf 12147925125) (lf 116554675683344) (lf 12147925125) (lf 12147925125)) (node (lf 1564855) (lf 1144026463994642508) (lf 1564855) (lf 1564855)) (node (lf 128108541542600) (lf 1071953479478394918) (lf 128108541542600) (lf 128108541542600)) (lf 3342697)) (node (node (lf 1035927981531652258) (lf 6442778654) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8560226109437932765320) (lf 1044925283906158628) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 112434676557187077582258228) (lf 6442999836)) (node (node (lf 105015240155303) (lf 1144024264971190312) (lf 105015240155303) (lf 105015240155303)) (node (lf 64327135043605) (lf 1130538762775740532) (lf 64327135043605) (lf 64327135043605)) (lf 1007731) (lf 107214061436974))) (node (node (node (lf 22541129293829) (lf 139646432673808) (lf 22541129293829) (lf 22541129293829)) (node (lf 16711622839) (lf 9371846808334429126708) (lf 16711622839) (lf 16711622839)) (node (lf 1892547) (lf 91268994875406) (lf 1892547) (lf 1892547)) (lf 3506479)) (node (node (lf 1237129) (lf 6442696732) (lf 1237129) (lf 1237129)) (node (lf 680003) (lf 1144052852273938528) (lf 680003) (lf 680003)) (node (lf 130307900154029) (lf 936849889374634040) (lf 130307900154029) (lf 130307900154029)) (lf 3539325)) (node (node (lf 1400875) (lf 963869282075574302) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 138001864065092) (lf 44535388872717) (lf 44535388872717)) (lf 9298276040563618513108) (lf 117660831105054)) (node (node (lf 16308936883) (lf 1144050653250650152) (lf 16308936883) (lf 16308936883)) (node (lf 118211661586583) (lf 792724803009429512) (lf 118211661586583) (lf 118211661586583)) (lf 115457101795695841518534718) (lf 1135014320561684532)))) (node (node (node (node (lf 1335431) (lf 1117004870861127756) (lf 1335431) (lf 1335431)) (node (lf 101716973625493) (lf 963864884700430380) (lf 101716973625493) (lf 101716973625493)) (node (lf 1827027) (lf 114358336749576) (lf 1827027) (lf 1827027)) (lf 3260675)) (node (node (lf 918828891447050372) (lf 94564442800144) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1564827) (lf 9371864823832450269238) (lf 1564827) (lf 1564827)) (node (lf 15906676901) (lf 91269531746326) (lf 15906676901) (lf 15906676901)) (lf 3195205)) (node (node (lf 303139) (lf 98962489376796) (lf 303139) (lf 303139)) (node (lf 1630279) (lf 828739301008433164) (lf 1630279) (lf 1630279)) (node (lf 140203773452463) (lf 127555697705016) (lf 140203773452463) (lf 140203773452463)) (lf 107214597963792)) (node (node (lf 11068532865973856010252) (lf 1135024762163740702) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 14027382927) (lf 1130533261996294212) (lf 14027382927) (lf 14027382927)) (lf 136905775440087) (lf 138549404860456))) (node (node (node (lf 9463472261) (lf 136350381572192) (lf 9463472261) (lf 9463472261)) (node (lf 65424633258023) (lf 9150404811357684154414) (lf 65424633258023) (lf 65424633258023)) (node (lf 8389369941) (lf 8560027917512914272268) (lf 8389369941) (lf 8389369941)) (lf 3375389)) (node (node (lf 1225023080250851336) (lf 918834384642424848) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1548461) (lf 1144024264971386952) (lf 1548461) (lf 1548461)) (node (lf 16040911047) (lf 8781478931584518651940) (lf 16040911047) (lf 16040911047)) (lf 3539291)) (node (node (lf 125905692565637) (lf 1144030862041055260) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729796874309) (lf 1098963530759962638) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443662515) (lf 134154378182736) (lf 16443662515) (lf 16443662515)) (lf 13086474268)) (node (node (lf 8707709974640019669132) (lf 98962489376808) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510223433) (lf 15973179502) (lf 6510223433) (lf 6510223433)) (lf 66528306077753) (lf 1144008874291871788))) (node (node (node (lf 9597689991) (lf 1144052854756982908) (lf 9597689991) (lf 9597689991)) (node (lf 9076653868811560468630) (lf 9298122879135705120814) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17114587351) (lf 107761535320076) (lf 17114587351) (lf 17114587351)) (lf 3375401)) (node (node (lf 1237015) (lf 117654187327504) (lf 1237015) (lf 1237015)) (node (lf 17114325175) (lf 1117009263874277460) (lf 17114325175) (lf 17114325175)) (node (lf 16040960235) (lf 8560118003799113007142) (lf 16040960235) (lf 16040960235)) (lf 3457393)) (node (node (lf 31338833174565) (lf 810742494416699422) (lf 31338833174565) (lf 31338833174565)) (node (lf 7181279307) (lf 1130504672680280102) (lf 7181279307) (lf 7181279307)) (lf 136905641320629) (lf 138551552344092)) (node (node (lf 131403519221903) (lf 1135019264605519912) (lf 131403519221903) (lf 131403519221903)) (node (lf 134704470319301) (lf 76974940848136) (lf 134704470319301) (lf 134704470319301)) (lf 2056427) (lf 1135002771931029550))) (node (node (node (lf 13490004103) (lf 112155286552592) (lf 13490004103) (lf 13490004103)) (node (lf 16711622837) (lf 954862083492184116) (lf 16711622837) (lf 16711622837)) (node (lf 1925283) (lf 101164599672846) (lf 1925283) (lf 1925283)) (lf 3473717)) (node (node (lf 1515657) (lf 112155286634524) (lf 1515657) (lf 1515657)) (node (lf 1728707) (lf 698136016694919176) (lf 1728707) (lf 1728707)) (node (lf 139104127393965) (lf 1071957878195994680) (lf 139104127393965) (lf 139104127393965)) (lf 3441023)) (node (node (lf 7181033515) (lf 1144013269854748702) (lf 7181033515) (lf 7181033515)) (node (lf 100344827885064449117683724) (lf 2056368) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 9298262528114529304756) (lf 136352529055774)) (node (node (lf 1482805) (lf 9371729710346070769708) (lf 1482805) (lf 1482805)) (node (lf 1108003719927611542) (lf 8707610875103090622472) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1148555360443547838) (lf 963877534855512118)))) (node (node (node (node (lf 1597579) (lf 1144026468625399884) (lf 1597579) (lf 1597579)) (node (lf 6936804533563976614036) (lf 1135001672419639340) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728715) (lf 130851011411976) (lf 1728715) (lf 1728715)) (lf 3482023)) (node (node (lf 17043571204107) (lf 819750793317302288) (lf 17043571204107) (lf 17043571204107)) (node (lf 2056371) (lf 9298122883533751631926) (lf 2056371) (lf 2056371)) (node (lf 9003074085041038983332) (lf 792724804888477732) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3342663)) (node (node (lf 1368227) (lf 1135007169977434140) (lf 1368227) (lf 1368227)) (node (lf 14430052551) (lf 9396248588) (lf 14430052551) (lf 14430052551)) (node (lf 7449976937) (lf 8707908139066776682552) (lf 7449976937) (lf 7449976937)) (lf 6442737680)) (node (node (lf 130303739125925) (lf 139646433230878) (lf 130303739125925) (lf 130303739125925)) (node (lf 1071978771065159878) (lf 1130533262130511942) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 140204310421687) (lf 783720904101576748))) (node (node (node (lf 11074117765) (lf 138546787385411) (lf 11074117765) (lf 11074117765)) (node (lf 93696104730989123407855638) (lf 9298059828740921819182) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832804045) (lf 792724803277864972) (lf 14832804045) (lf 14832804045)) (lf 3490077)) (node (node (lf 12013723795) (lf 1144014369366392848) (lf 12013723795) (lf 12013723795)) (node (lf 16980091053) (lf 954875277631717452) (lf 16980091053) (lf 16980091053)) (node (lf 15503777959) (lf 129753378816036) (lf 15503777959) (lf 15503777959)) (lf 3473761)) (node (node (lf 1026919682161262724) (lf 1144031961552699420) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 128107132035271) (lf 1130512368188047382) (lf 128107132035271) (lf 128107132035271)) (lf 9224480056519836713138) (lf 107214061027356)) (node (node (lf 11142112669538808283150) (lf 918834384642424872) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14027432137) (lf 16846323828) (lf 14027432137) (lf 14027432137)) (lf 136905775456441) (lf 878300895061114926))) (node (node (node (lf 10134610055) (lf 95660598853648) (lf 10134610055) (lf 10134610055)) (node (lf 66524279136297) (lf 1144009971320225838) (lf 66524279136297) (lf 66524279136297)) (node (lf 106994141370981130044981282) (lf 134149814779916) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375405)) (node (node (lf 47832447049751) (lf 136347495694352) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548473) (lf 1117010363385905238) (lf 1548473) (lf 1548473)) (node (lf 1941613) (lf 107763280150566) (lf 1941613) (lf 1941613)) (lf 3277173)) (node (node (lf 57728185999399) (lf 1135001672419213342) (lf 57728185999399) (lf 57728185999399)) (node (lf 1925323) (lf 11141341222) (lf 1925323) (lf 1925323)) (lf 139104933028053) (lf 94568939094046)) (node (node (lf 8781505959783715651726) (lf 1144030862041055272) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1098999269653364884) (lf 6789041405042750504968) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 139104664527069) (lf 1144021519413788718))) (node (node (node (lf 9597722763) (lf 138546786844688) (lf 9597722763) (lf 9597722763)) (node (lf 499755) (lf 9298122882434240004148) (lf 499755) (lf 499755)) (node (lf 7315726437) (lf 127552879132686) (lf 7315726437) (lf 7315726437)) (lf 3424567)) (node (node (lf 1269907) (lf 139646432772124) (lf 1269907) (lf 1269907)) (node (lf 97926681079912863791333380) (lf 138000521560072) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1135037413930401964) (lf 1044949474571255888) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 10938974224)) (node (node (lf 15772000427) (lf 109957605818398) (lf 15772000427) (lf 15772000427)) (node (lf 114912724033677) (lf 1130517868027969592) (lf 114912724033677) (lf 114912724033677)) (lf 69827109511223) (lf 139651063988254)) (node (node (lf 29140480991253) (lf 9371756731943835041836) (lf 29140480991253) (lf 29140480991253)) (node (lf 761931) (lf 1044931879700856840) (lf 761931) (lf 761931)) (lf 1040509) (lf 1116992771199623222))))) (node (node (node (node (node (lf 1106053) (lf 1117002671837872200) (lf 1106053) (lf 1106053)) (node (lf 93089501971846011145191444) (lf 7896125292435443646508) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 680011) (lf 8707691939896383438856) (lf 680011) (lf 680011)) (lf 1024121)) (node (node (lf 24740957921293) (lf 138546786926608) (lf 24740957921293) (lf 24740957921293)) (node (lf 1564861) (lf 9298276004821570879540) (lf 1564861) (lf 1564861)) (node (lf 6778560549) (lf 828759098391986196) (lf 6778560549) (lf 6778560549)) (lf 3391803)) (node (node (lf 10478164998020038606860) (lf 1144008871808172060) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 125908377247941) (lf 1044920334828765192) (lf 125908377247941) (lf 125908377247941)) (node (lf 8523735143) (lf 7674728341350577111096) (lf 8523735143) (lf 8523735143)) (lf 94568939094032)) (node (node (lf 59926403964965) (lf 1117004865827602462) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707800064226900869260) (lf 1130531062167699512) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 69826975031351) (lf 112161125400616))) (node (node (node (lf 872488965) (lf 1135023667417153620) (lf 872488965) (lf 872488965)) (node (lf 1499191) (lf 6715425586424339398702) (lf 1499191) (lf 1499191)) (node (lf 9224371956932425629850) (lf 792714907673067532) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3375377)) (node (node (lf 11745222791) (lf 1135002771930857488) (lf 11745222791) (lf 11745222791)) (node (lf 4094074925) (lf 9372062982216054931510) (lf 4094074925) (lf 4094074925)) (node (lf 7986798631) (lf 828759099465728036) (lf 7986798631) (lf 7986798631)) (lf 3539285)) (node (node (lf 29139809902597) (lf 963882476215304220) (lf 29139809902597) (lf 29139809902597)) (node (lf 15503777927) (lf 1130494775464869902) (lf 15503777927) (lf 15503777927)) (node (lf 893033) (lf 8560226106682844512324) (lf 893033) (lf 893033)) (lf 136352529055760)) (node (node (lf 130304007577741) (lf 900815587817930792) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071978770662473870) (lf 1130534362313244752) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 9372063017957968363734) (lf 94568939520044))) (node (node (node (lf 1006706695) (lf 139651063988320) (lf 1006706695) (lf 1006706695)) (node (lf 135802505322663) (lf 9371864819434403758126) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510338135) (lf 7674674273965792755724) (lf 6510338135) (lf 6510338135)) (lf 3473695)) (node (node (lf 10182981059645083369476) (lf 112156629106704) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4228243487) (lf 9371909871923351961676) (lf 4228243487) (lf 4228243487)) (node (lf 136904835915977) (lf 11812519974) (lf 136904835915977) (lf 136904835915977)) (lf 3178857)) (node (node (lf 100617059360903) (lf 1144050653250650140) (lf 100617059360903) (lf 100617059360903)) (node (lf 128107132035209) (lf 828752501791981604) (lf 128107132035209) (lf 128107132035209)) (lf 68727329300565) (lf 117653516083228)) (node (node (lf 97318524510375) (lf 954873077803057192) (lf 97318524510375) (lf 97318524510375)) (node (lf 14430134419) (lf 1130538761970434152) (lf 14430134419) (lf 14430134419)) (lf 136905574121656) (lf 95663954444323))) (node (node (node (lf 7305658333200028598407) (lf 6442680336) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12416639157) (lf 9297978767246163886132) (lf 12416639157) (lf 12416639157)) (node (lf 1876131) (lf 8560027918612425900046) (lf 1876131) (lf 1876131)) (lf 3359023)) (node (node (lf 14429905047) (lf 1144052852273938448) (lf 14429905047) (lf 14429905047)) (node (lf 565315) (lf 9372081014206750490710) (lf 565315) (lf 565315)) (node (lf 110016824868412175078228012) (lf 129753513033766) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3375485)) (node (node (lf 57728185999369) (lf 1135002771930857502) (lf 57728185999369) (lf 57728185999369)) (node (lf 42336231399437) (lf 1130537658029604902) (lf 42336231399437) (lf 42336231399437)) (lf 139104664461525) (lf 112155286855710)) (node (node (lf 3691421747) (lf 138546787385384) (lf 3691421747) (lf 3691421747)) (node (lf 12618104422856248672326) (lf 90169080578056) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 9335178535360133824700) (lf 107214464090164)))) (node (node (node (node (lf 1597573) (lf 112161125564492) (lf 1597573) (lf 1597573)) (node (lf 134702591025331) (lf 954857685445673004) (lf 134702591025331) (lf 134702591025331)) (node (lf 1810635) (lf 107761266884616) (lf 1810635) (lf 1810635)) (lf 3187075)) (node (node (lf 112711552835717) (lf 918828887084204048) (lf 112711552835717) (lf 112711552835717)) (node (lf 2056381) (lf 9298059833138968330294) (lf 2056381) (lf 2056381)) (node (lf 15638241445) (lf 8781478922788425629716) (lf 15638241445) (lf 15638241445)) (lf 3350935)) (node (node (lf 10551960982613777399830) (lf 1135002771930857500) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8412634141899923931268) (lf 738675560435449868) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 140203773485231) (lf 8560226100085774745656) (lf 140203773485231) (lf 140203773485231)) (lf 98966985670672)) (node (node (lf 11068532865973856059428) (lf 1135023662652096542) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 14027415751) (lf 13154607172) (lf 14027415751) (lf 14027415751)) (lf 140204444672231) (lf 10939531304))) (node (node (node (lf 4630618117) (lf 1117010363385823299) (lf 4630618117) (lf 4630618117)) (node (lf 65424767508519) (lf 9297969756748374245422) (lf 65424767508519) (lf 65424767508519)) (node (lf 8389402717) (lf 792723703766220812) (lf 8389402717) (lf 8389402717)) (lf 3490065)) (node (node (lf 44531361882121) (lf 1116991671687872528) (lf 44531361882121) (lf 44531361882121)) (node (lf 8389107757) (lf 9298122893429356281928) (lf 8389107757) (lf 8389107757)) (node (lf 15638257863) (lf 101166076067876) (lf 15638257863) (lf 15638257863)) (lf 3359067)) (node (node (lf 88255274378863047984037892) (lf 1144026463994478620) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729259987013) (lf 10403037198) (lf 57729259987013) (lf 57729259987013)) (node (lf 1657385143260479568) (lf 127556637229126) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 139646432993296)) (node (node (lf 8707709976289488486564) (lf 1144009971319816232) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6510223437) (lf 16846225512) (lf 6510223437) (lf 6510223437)) (lf 2039929) (lf 1135001675037114412))) (node (node (node (lf 2617434119) (lf 1144050655733727352) (lf 2617434119) (lf 2617434119)) (node (lf 9076653869361651925142) (lf 9371900848231422787630) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6376054815) (lf 8781478918390379118604) (lf 6376054815) (lf 6376054815)) (lf 3309861)) (node (node (lf 14295408773) (lf 1117009263874179088) (lf 14295408773) (lf 14295408773)) (node (lf 1564847) (lf 9298276018015710412876) (lf 1564847) (lf 1564847)) (node (lf 136355080093896) (lf 1107982276497424422) (lf 136355080093896) (lf 136355080093896)) (lf 3178861)) (node (node (lf 1035923583015338118) (lf 136347495235614) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1044945627757707400) (lf 138000521805862) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 112434676557187076642734132) (lf 13087014940)) (node (node (lf 97318524477583) (lf 954875276826345512) (lf 97318524477583) (lf 97318524477583)) (node (lf 12544200348022960848916) (lf 6124949611188743929864) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 2072827) (lf 1116988376039227438))) (node (node (node (lf 40134926016521) (lf 94560953024528) (lf 40134926016521) (lf 40134926016521)) (node (lf 16711622839) (lf 918833286473154612) (lf 16711622839) (lf 16711622839)) (node (lf 1892515) (lf 8707610878401625505806) (lf 1892515) (lf 1892515)) (lf 3375413)) (node (node (lf 1515671) (lf 136347495153692) (lf 1515671) (lf 1515671)) (node (lf 1614019) (lf 9372081032898448162936) (lf 1614019) (lf 1614019)) (node (lf 139104127590605) (lf 12349472824) (lf 139104127590605) (lf 139104127590605)) (lf 3359103)) (node (node (lf 3154485291) (lf 98962489376798) (lf 3154485291) (lf 3154485291)) (node (lf 59928551661581) (lf 138001998282822) (lf 59928551661581) (lf 59928551661581)) (lf 9298276040563618513076) (lf 10939531294)) (node (node (lf 12282388627) (lf 1144052852273938472) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568553951430) (lf 6789149491433807593480) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 140204310388959) (lf 1144013272338382900)))) (node (node (node (node (lf 1597575) (lf 1135019267223158860) (lf 1597575) (lf 1597575)) (node (lf 134702591025317) (lf 9298122878036193493036) (lf 134702591025317) (lf 134702591025317)) (node (lf 1827019) (lf 8560226073697495678984) (lf 1827019) (lf 1827019)) (lf 3293443)) (node (node (lf 112161729912970) (lf 1116987273641295888) (lf 112161729912970) (lf 112161729912970)) (node (lf 2056383) (lf 954863183003811894) (lf 2056383) (lf 2056383)) (node (lf 16443547845) (lf 828759098526203926) (lf 16443547845) (lf 16443547845)) (lf 3293509)) (node (node (lf 319523) (lf 1116991671687872540) (lf 319523) (lf 319523)) (node (lf 12027664485213765386246) (lf 1130504670935449612) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040911023) (lf 129754720993336) (lf 16040911023) (lf 16040911023)) (lf 116559171977232)) (node (node (lf 97318390292645) (lf 1144031961552699422) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040845521) (lf 1130534361507938372) (lf 16040845521) (lf 16040845521)) (lf 136905775440055) (lf 139646432772131))) (node (node (node (lf 11074084997) (lf 136352529055840) (lf 11074084997) (lf 11074084997)) (node (lf 65424633159703) (lf 9297978763947629002798) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241820701) (lf 8707601870102859120652) (lf 6241820701) (lf 6241820701)) (lf 3391773)) (node (node (lf 1225023080250834952) (lf 100062001020944) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 2072765) (lf 9298276015816687157320) (lf 2072765) (lf 2072765)) (node (lf 16040911015) (lf 9076626836764408348708) (lf 16040911015) (lf 16040911015)) (lf 3318163)) (node (node (lf 810742502000967812) (lf 117654187327516) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57729259970569) (lf 828747553519894548) (lf 57729259970569) (lf 57729259970569)) (lf 16577880275) (lf 10939072540)) (node (node (lf 8707709976289488437388) (lf 1135006070465789992) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53331750363153) (lf 16846274670) (lf 53331750363153) (lf 53331750363153)) (lf 8121032761) (lf 1144008871808360492))) (node (node (node (lf 10134560903) (lf 1144052852273938499) (lf 10134560903) (lf 10134560903)) (node (lf 1515577) (lf 9371909855430677545006) (lf 1515577) (lf 1515577)) (node (lf 2089183) (lf 108861046964236) (lf 2089183) (lf 2089183)) (lf 3424553)) (node (node (lf 30238650327059) (lf 1117010363385823248) (lf 30238650327059) (lf 30238650327059)) (node (lf 17114325167) (lf 1135023662652194900) (lf 17114325167) (lf 17114325167)) (node (lf 15906726091) (lf 8707691956389057855526) (lf 15906726091) (lf 15906726091)) (lf 3482023)) (node (node (lf 22542605918217) (lf 963864884028997662) (lf 22542605918217) (lf 22542605918217)) (node (lf 1679563) (lf 1130511269750145062) (lf 1679563) (lf 1679563)) (lf 139104664576213) (lf 139646432993308)) (node (node (lf 131403384938639) (lf 1144026463994478632) (lf 131403384938639) (lf 131403384938639)) (node (lf 134705007206597) (lf 9076428662987640897544) (lf 134705007206597) (lf 134705007206597)) (lf 2072701) (lf 1135014320159031342))) (node (node (node (lf 13490004101) (lf 116553869934608) (lf 13490004101) (lf 13490004101)) (node (lf 2039993) (lf 9298113875234985246772) (lf 2039993) (lf 2039993)) (node (lf 1990851) (lf 8560117990604973473806) (lf 1990851) (lf 1990851)) (lf 3506485)) (node (node (lf 101165137297544) (lf 6442778652) (lf 101165137297544) (lf 101165137297544)) (node (lf 46734412161093) (lf 738675560167014408) (lf 46734412161093) (lf 46734412161093)) (node (lf 1135037413930598604) (lf 1098979475960266808) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3473791)) (node (node (lf 90068884478223274941366282) (lf 100062001020958) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344827939109294114947084) (lf 138004279984232) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 9298276040562678857908) (lf 138546787147806)) (node (node (lf 31339638579237) (lf 810742497369554988) (lf 31339638579237) (lf 31339638579237)) (node (lf 1108007568553853078) (lf 828759097586679816) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1148555359906676926) (lf 100066497658934)))) (node (node (node (node (lf 1335443) (lf 963886874261880899) (lf 1335443) (lf 1335443)) (node (lf 9002857885867424759972) (lf 1144008871808598060) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2056403) (lf 134149546344456) (lf 2056403) (lf 2056403)) (lf 3514795)) (node (node (lf 17043571204103) (lf 918829986595848208) (lf 17043571204103) (lf 17043571204103)) (node (lf 1400987) (lf 1116992771199860790) (lf 1400987) (lf 1400987)) (node (lf 1892455) (lf 6789149506826970382372) (lf 1892455) (lf 1892455)) (lf 3391821)) (node (node (lf 1400995) (lf 1144014369366392860) (lf 1400995) (lf 1400995)) (node (lf 15503794375) (lf 1130531059214909452) (lf 15503794375) (lf 15503794375)) (node (lf 909421) (lf 8781695115361749106744) (lf 909421) (lf 909421)) (lf 10939531280)) (node (node (lf 103915728511141) (lf 1135043453861691422) (lf 103915728511141) (lf 103915728511141)) (node (lf 999913480043151502) (lf 1130534361642156102) (lf 999913480043151502) (lf 999913480043151502)) (lf 140204310323415) (lf 810742501865848876))) (node (node (node (lf 13221601413) (lf 138551552344160) (lf 13221601413) (lf 13221601413)) (node (lf 93696104730988573316399126) (lf 9371846805035894243374) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16980353237) (lf 6789149493632830849036) (lf 16980353237) (lf 16980353237)) (lf 3522845)) (node (node (lf 14161436819) (lf 918844280247222288) (lf 14161436819) (lf 14161436819)) (node (lf 1564735) (lf 9150539935839179931724) (lf 1564735) (lf 1564735)) (node (lf 1908841) (lf 134151425392676) (lf 1908841) (lf 1908841)) (lf 3514795)) (node (node (lf 1368103) (lf 136347495694364) (lf 1368103) (lf 1368103)) (node (lf 128106595147913) (lf 16845553686) (lf 128106595147913) (lf 128106595147913)) (lf 2007157) (lf 98966985670684)) (node (node (lf 11142328850567594852390) (lf 100062001020968) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14027423944) (lf 16846340214) (lf 14027423944) (lf 14027423944)) (lf 136905641238713) (lf 878301994572759086))) (node (node (node (lf 11208351879) (lf 98959536390160) (lf 11208351879) (lf 11208351879)) (node (lf 66524279119913) (lf 9298276001523035996206) (lf 66524279119913) (lf 66524279119913)) (node (lf 1892581) (lf 6789068429939049660430) (lf 1892581) (lf 1892581)) (lf 3391789)) (node (node (lf 12282159251) (lf 138546787385360) (lf 12282159251) (lf 12282159251)) (node (lf 1548465) (lf 1135024762163822678) (lf 1548465) (lf 1548465)) (node (lf 8389501035) (lf 108862791794726) (lf 8389501035) (lf 8389501035)) (lf 3424633)) (node (node (lf 57727112241161) (lf 1144008871808172062) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663115) (lf 16845684774) (lf 1663115) (lf 1663115)) (lf 139104933028021) (lf 95668450738206)) (node (node (lf 8781505959233624260750) (lf 117654187327528) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098995421161226388) (lf 8559928836122088685576) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1139548161054703836) (lf 819754099167117364))) (node (node (node (lf 11476770955) (lf 139646432690192) (lf 11476770955) (lf 11476770955)) (node (lf 516147) (lf 9371909858729212428340) (lf 516147) (lf 516147)) (node (lf 7047258181) (lf 792723704303091732) (lf 7047258181) (lf 7047258181)) (lf 3473719)) (node (node (lf 1269899) (lf 810742494416699420) (lf 1269899) (lf 1269899)) (node (lf 97926681115941660810297348) (lf 828747552714588168) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9298226494919463764140) (lf 15570698344) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 13086457872)) (node (node (lf 11745452171) (lf 1135017065582231582) (lf 11745452171) (lf 11745452171)) (node (lf 130306155323533) (lf 12349300792) (lf 130306155323533) (lf 130306155323533)) (lf 66528440148023) (lf 94568939094056)) (node (node (lf 31339638464533) (lf 819749696624312364) (lf 31339638464533) (lf 31339638464533)) (node (lf 1007709) (lf 1071953477465128968) (lf 1007709) (lf 1007709)) (lf 8523849825) (lf 1135007172595253302))))) (node (node (node (node (node (lf 1138821) (lf 1144024269602144328) (lf 1138821) (lf 1138821)) (node (lf 93091568025198314593337380) (lf 918828888426643500) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 104576584825608356753915930) (lf 8781478916191355863048) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 8389599329)) (node (node (lf 42333143965709) (lf 139646432772112) (lf 42333143965709) (lf 42333143965709)) (node (lf 1548467) (lf 9372062981116543303732) (lf 1548467) (lf 1548467)) (node (lf 15906709733) (lf 7674674278363839266836) (lf 15906709733) (lf 15906709733)) (lf 3440955)) (node (node (lf 85837127663780156267462668) (lf 954858784151683100) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 117111747289221) (lf 1130533257969762312) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927727) (lf 107764488110136) (lf 7449927727) (lf 7449927727)) (lf 107213926793232)) (node (node (lf 59927477723173) (lf 1144026463994478622) (lf 59927477723173) (lf 59927477723173)) (node (lf 8707854109071898132620) (lf 1130533261190987832) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 140204444672243) (lf 112163272884264))) (node (node (node (lf 1409359877) (lf 1144030862041055299) (lf 1409359877) (lf 1409359877)) (node (lf 31339772796967) (lf 7896017207143898185774) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810525) (lf 6789068428839538032652) (lf 1810525) (lf 1810525)) (lf 3408145)) (node (node (lf 95667109314694) (lf 1144009971319816208) (lf 95667109314694) (lf 95667109314694)) (node (lf 4094074909) (lf 9372080996614564446262) (lf 4094074909) (lf 4094074909)) (node (lf 6912794663) (lf 11812503588) (lf 6912794663) (lf 6912794663)) (lf 3359063)) (node (node (lf 55528894308389) (lf 112156629106716) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486466154191170060422) (lf 138000521609230) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315726417) (lf 127556503011396) (lf 7315726417) (lf 7315726417)) (lf 138549404860432)) (node (node (lf 130304812884133) (lf 95663954444328) (lf 130304812884133) (lf 130304812884133)) (node (lf 1712209) (lf 1130537660848177232) (lf 1712209) (lf 1712209)) (lf 9372063017957968363702) (lf 107213927219244))) (node (node (node (lf 2617319431) (lf 1135043456478969976) (lf 2617319431) (lf 2617319431)) (node (lf 135801968320663) (lf 954858784957300782) (lf 135801968320663) (lf 135801968320663)) (node (lf 8523620447) (lf 101164465455116) (lf 8523620447) (lf 8523620447)) (lf 3490079)) (node (node (lf 12147925139) (lf 1117004865827602448) (lf 12147925139) (lf 12147925139)) (node (lf 8523341871) (lf 1117004865827766348) (lf 8523341871) (lf 8523341871)) (node (lf 136904835899593) (lf 1044931881714122790) (lf 136904835899593) (lf 136904835899593)) (lf 3211625)) (node (node (lf 127005875364007) (lf 1144052852273938460) (lf 127005875364007) (lf 127005875364007)) (node (lf 1044949476249747652) (lf 1130504672546062372) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 68727329169461) (lf 117660831105052)) (node (node (lf 97318524510351) (lf 1117002666804314152) (lf 97318524510351) (lf 97318524510351)) (node (lf 64327135158341) (lf 1130537662727225452) (lf 64327135158341) (lf 64327135158341)) (lf 1024123) (lf 95668451147822))) (node (node (node (lf 1122313) (lf 136347495137296) (lf 1122313) (lf 1122313)) (node (lf 136901614297269) (lf 900818887963639860) (lf 136901614297269) (lf 136901614297269)) (node (lf 1925351) (lf 792724803412082702) (lf 1925351) (lf 1925351)) (lf 3408175)) (node (node (lf 963870385950048390) (lf 98959536406556) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 581699) (lf 1135043453861691488) (lf 581699) (lf 581699)) (node (lf 139104127639757) (lf 134151559610406) (lf 139104127639757) (lf 139104127639757)) (lf 3391869)) (node (node (lf 10920940896786378440740) (lf 1144009971319816222) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 59928551710733) (lf 101166881374235) (lf 59928551710733) (lf 59928551710733)) (lf 139104664461493) (lf 116561319460894)) (node (node (lf 12282405043) (lf 139646433230888) (lf 12282405043) (lf 12282405043)) (node (lf 12617996332616565440534) (lf 8560027915313891016712) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 2089087) (lf 1116991671687995444)))) (node (node (node (node (lf 1138823) (lf 112163273048140) (lf 1138823) (lf 1138823)) (node (lf 134702322573477) (lf 9298113870836938735660) (lf 134702322573477) (lf 134702322573477)) (node (lf 2056413) (lf 7674737322161552801800) (lf 2056413) (lf 2056413)) (lf 3195139)) (node (node (lf 94567463469188) (lf 954857684640038928) (lf 94567463469188) (lf 94567463469188)) (node (lf 1564851) (lf 9371846809433940754486) (lf 1564851) (lf 1564851)) (node (lf 16443613413) (lf 114359142055956) (lf 16443613413) (lf 16443613413)) (lf 3547567)) (node (node (lf 10551960982613777399822) (lf 1144009971319816220) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8412670170696942895236) (lf 1130494775330652172) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040943791) (lf 8707800052675719594040) (lf 16040943791) (lf 16040943791)) (lf 107214463729680)) (node (node (lf 11068532857727317475340) (lf 1144030862041055262) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14966988999) (lf 16845930564) (lf 14966988999) (lf 14966988999)) (lf 140204444672215) (lf 6442999848))) (node (node (node (lf 4630683653) (lf 1135024762163740739) (lf 4630683653) (lf 4630683653)) (node (lf 65424767508503) (lf 9371756733043346669614) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510321693) (lf 6789140486433576091660) (lf 6510321693) (lf 6510321693)) (lf 3522833)) (node (node (lf 1224988445433233416) (lf 1135006070465789968) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 8389107741) (lf 1117002666804510792) (lf 8389107741) (lf 8389107741)) (node (lf 15638257831) (lf 8560118002699601379364) (lf 15638257831) (lf 15638257831)) (lf 3391835)) (node (node (lf 99517413499013) (lf 116554675683356) (lf 99517413499013) (lf 99517413499013)) (node (lf 40136939708425) (lf 16845488142) (lf 40136939708425) (lf 40136939708425)) (node (lf 111830139851395719213236274) (lf 127557308317776) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 139651063988240)) (node (node (lf 8707655931444491223180) (lf 900818886352863272) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750395921) (lf 15838961772) (lf 53331750395921) (lf 53331750395921)) (lf 8121147449) (lf 1135001672419401772))) (node (node (node (lf 4764917767) (lf 1144050653250650179) (lf 4764917767) (lf 4764917767)) (node (lf 9076626847213796245654) (lf 963865984212058158) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8523603999) (lf 9002839847275296391180) (lf 8523603999) (lf 8523603999)) (lf 3162407)) (node (node (lf 14295670933) (lf 1135023662652096528) (lf 14295670933) (lf 14295670933)) (node (lf 2089151) (lf 9372062994310682837068) (lf 2089151) (lf 2089151)) (node (lf 136355080077512) (lf 7674674288259443916838) (lf 136355080077512) (lf 136355080077512)) (lf 3285391)) (node (node (lf 1035927981061849222) (lf 138546786926622) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1044949476249747592) (lf 828753594659684379) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 139104933028083) (lf 136347495456796)) (node (node (lf 131403519221927) (lf 112156629106728) (lf 131403519221927) (lf 131403519221927)) (node (lf 12544308438262509879316) (lf 792710509358055432) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 2089211) (lf 1116999921649516590))) (node (node (node (lf 9740205138888510980100) (lf 95660598870032) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1515701) (lf 9150503893848021368884) (lf 1515701) (lf 1515701)) (node (lf 1990891) (lf 828759097989333006) (lf 1990891) (lf 1990891)) (lf 3391797)) (node (node (lf 1220745) (lf 138546786844700) (lf 1220745) (lf 1220745)) (node (lf 1630403) (lf 698134917183275016) (lf 1630403) (lf 1630403)) (node (lf 139104127590573) (lf 1044936280431722552) (lf 139104127590573) (lf 139104127590573)) (lf 3383707)) (node (node (lf 7181017131) (lf 1116991671687872542) (lf 7181017131) (lf 7181017131)) (node (lf 100344827939109294114947140) (lf 138002669371472) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 9298276040563618382004) (lf 13087014942)) (node (node (lf 16308953267) (lf 783720899605282860) (lf 16308953267) (lf 16308953267)) (node (lf 999917328870719638) (lf 91268592222216) (lf 999917328870719638) (lf 999917328870719638)) (lf 1148555360443678942) (lf 1144013269854871604)))) (node (node (node (node (lf 1204363) (lf 1135019269370642508) (lf 1204363) (lf 1204363)) (node (lf 134702859460757) (lf 9371909854331165917228) (lf 134702859460757) (lf 134702859460757)) (node (lf 2056415) (lf 127552476479496) (lf 2056415) (lf 2056415)) (lf 3326211)) (node (node (lf 112161729912964) (lf 1144008871808172048) (lf 112161729912964) (lf 112161729912964)) (node (lf 1466539) (lf 9298113876334496874550) (lf 1466539) (lf 1466539)) (node (lf 16443547813) (lf 1107982275423682582) (lf 16443547813) (lf 16443547813)) (lf 3162439)) (node (node (lf 352291) (lf 1144013269854748700) (lf 352291) (lf 352291)) (node (lf 12027736542807803314182) (lf 1130517865075179532) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 17114718383) (lf 130854232637496) (lf 17114718383) (lf 17114718383)) (lf 116561319460880)) (node (node (lf 97318390292621) (lf 136347495694366) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040730767) (lf 16845946950) (lf 16040730767) (lf 16040730767)) (lf 136905775308983) (lf 139648916504616))) (node (node (node (lf 13221568645) (lf 138546787385379) (lf 13221568645) (lf 13221568645)) (node (lf 93694038668630720082395158) (lf 9371765740242601426990) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6241755165) (lf 8781388846397831544844) (lf 6241755165) (lf 6241755165)) (lf 3440925)) (node (node (lf 1543675923) (lf 1116992771199516688) (lf 1543675923) (lf 1543675923)) (node (lf 12685058221) (lf 9372062992111659581512) (lf 12685058221) (lf 12685058221)) (node (lf 16577781959) (lf 114360215797796) (lf 16577781959) (lf 16577781959)) (lf 3375457)) (node (node (lf 1026919682631049378) (lf 1117010363385823260) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 114912455614661) (lf 10403086356) (lf 114912455614661) (lf 114912455614661)) (lf 16577880243) (lf 94568939094044)) (node (node (lf 1433647) (lf 1144013269854748712) (lf 1433647) (lf 1433647)) (node (lf 5436416017) (lf 16375832692) (lf 5436416017) (lf 5436416017)) (lf 13872496543863466164280) (lf 1144021519279570988))) (node (node (node (lf 11208302727) (lf 1144052856904466556) (lf 11208302727) (lf 11208302727)) (node (lf 31339772813353) (lf 1116988373153349678) (lf 31339772813353) (lf 31339772813353)) (node (lf 1585320401457348688) (lf 114358605185036) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3457321)) (node (node (lf 47830836371475) (lf 1135024762163740688) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564857) (lf 1144030862041153620) (lf 1564857) (lf 1564857)) (node (lf 15906726059) (lf 8781478932684030279718) (lf 15906726059) (lf 15906726059)) (lf 3539313)) (node (node (lf 57727112241189) (lf 94564442800158) (lf 57727112241189) (lf 57727112241189)) (node (lf 15772262603) (lf 1130512369261789222) (lf 15772262603) (lf 15772262603)) (lf 139104664576181) (lf 139651063988252)) (node (node (lf 7010555477762724118670) (lf 116554675683368) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1098999269653364932) (lf 6051171642093026263048) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 8389566573) (lf 1144009973803499566))) (node (node (node (lf 109960357789828) (lf 6442696720) (lf 109960357789828) (lf 109960357789828)) (node (lf 516157) (lf 9371900851529957670964) (lf 516157) (lf 516157)) (node (lf 1990819) (lf 9002839848374808018958) (lf 1990819) (lf 1990819)) (lf 3359031)) (node (node (lf 237595) (lf 136347495235612) (lf 237595) (lf 237595)) (node (lf 55531042086981) (lf 747682759421771784) (lf 55531042086981) (lf 55531042086981)) (node (lf 1135037413930598572) (lf 1107986675215024184) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3506559)) (node (node (lf 11745468587) (lf 1116992771199516702) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114897932) (lf 138004548419692) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 2023543) (lf 138551552344094)) (node (node (lf 31339638579221) (lf 9150395803058917769260) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076798001593970114710) (lf 936845488643768328) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9408965512754617893054) (lf 107214598307894)))) (node (node (node (node (lf 1597587) (lf 963886881576763476) (lf 1597587) (lf 1597587)) (node (lf 9002857885867424759956) (lf 9298276000423524368428) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728667) (lf 8707908112678497615880) (lf 1728667) (lf 1728667)) (lf 3211529)) (node (node (lf 25840603766799) (lf 963865983540641808) (lf 25840603766799) (lf 25840603766799)) (node (lf 2056363) (lf 1135007169977778230) (lf 2056363) (lf 2056363)) (node (lf 7986815079) (lf 91270471270436) (lf 7986815079) (lf 7986815079)) (lf 3440973)) (node (node (lf 1466531) (lf 109957605818396) (lf 1466531) (lf 1466531)) (node (lf 118210990497927) (lf 1130533258238197772) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449976913) (lf 7674737355146901635140) (lf 7449976913) (lf 7449976913)) (lf 6442999824)) (node (node (lf 97318390243469) (lf 1144050653250650142) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071971074081079438) (lf 16846028880) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 140204310323383) (lf 819749701120606252))) (node (node (node (lf 11074183301) (lf 139646433230883) (lf 11074183301) (lf 11074183301)) (node (lf 100617327796375) (lf 7822338317239982850094) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980353229) (lf 91268860657676) (lf 16980353229) (lf 16980353229)) (lf 3359007)) (node (node (lf 7748434236364146507923) (lf 1135017065582231568) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228309039) (lf 9371900864724097204300) (lf 4228309039) (lf 4228309039)) (node (lf 8121032777) (lf 828759099599945766) (lf 8121032777) (lf 8121032777)) (lf 3162467)) (node (node (lf 30239724216359) (lf 138546787385372) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107132035269) (lf 747687708499165220) (lf 128107132035269) (lf 128107132035269)) (lf 68727329415253) (lf 100066497314844)) (node (node (lf 11142328842320922066958) (lf 1135007169977434152) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 5839167571) (lf 1130533264412213352) (lf 5839167571) (lf 5839167571)) (lf 1121531563521933496) (lf 954858789453594670))) (node (node (node (lf 13355835527) (lf 100059182235664) (lf 13355835527) (lf 13355835527)) (node (lf 11511308765289750364200) (lf 9372062977818008420398) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1925349) (lf 6125057700878335901710) (lf 1925349) (lf 1925349)) (lf 3440941)) (node (node (lf 14429642899) (lf 139646433230864) (lf 14429642899) (lf 14429642899)) (node (lf 1515697) (lf 1144031961552781398) (lf 1515697) (lf 1515697)) (node (lf 8389501005) (lf 114360350015526) (lf 8389501005) (lf 8389501005)) (lf 3449251)) (node (node (lf 31338833158153) (lf 810743593928343582) (lf 31338833158153) (lf 31338833158153)) (node (lf 1679437) (lf 1044926383417786406) (lf 1679437) (lf 1679437)) (lf 136905641205973) (lf 98966985670686)) (node (node (lf 11879702701) (lf 1135024762163740712) (lf 11879702701) (lf 11879702701)) (node (lf 9003002017000365523092) (lf 6125057697579801018376) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1139548161054703804) (lf 963869282075697204))) (node (node (node (lf 11476787339) (lf 100059182333968) (lf 11476787339) (lf 11476787339)) (node (lf 516139) (lf 1116991671688233012) (lf 516139) (lf 516139)) (node (lf 7852630117) (lf 6789140490831622602772) (lf 7852630117) (lf 7852630117)) (lf 3178809)) (node (node (lf 10478020865789331144716) (lf 963864884028997660) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 117111747322053) (lf 1130517864806744072) (lf 117111747322053) (lf 117111747322053)) (node (lf 1135037413527748780) (lf 15839133804) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 13086474256)) (node (node (lf 15772016811) (lf 1144024264971190302) (lf 15772016811) (lf 15772016811)) (node (lf 130306960629901) (lf 16845832248) (lf 130306960629901) (lf 130306960629901)) (lf 69826975260759) (lf 95668450738216)) (node (node (lf 64325255864357) (lf 9298059827641410191404) (lf 64325255864357) (lf 64325255864357)) (node (lf 778323) (lf 7674674271766769500168) (lf 778323) (lf 778323)) (lf 1040505) (lf 1135007169977540662))))) (node (node (node (node (node (lf 1204357) (lf 963882476215304259) (lf 1204357) (lf 1204357)) (node (lf 93091568025198314593337364) (lf 9150503889449974857772) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1827037) (lf 9002839845076273135624) (lf 1827037) (lf 1827037)) (lf 1024097)) (node (node (lf 42334217707533) (lf 810742494416699408) (lf 42334217707533) (lf 42334217707533)) (node (lf 1548459) (lf 9372080995515052818484) (lf 1548459) (lf 1548459)) (node (lf 16443580645) (lf 101165002326036) (lf 16443580645) (lf 16443580645)) (lf 3473723)) (node (node (lf 10551816850382935736334) (lf 95663954444316) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8412670172896167502018) (lf 1071941932593037320) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8523735087) (lf 8560172056890246201400) (lf 8523735087) (lf 8523735087)) (lf 95668450738192)) (node (node (lf 59926403915789) (lf 116554675683358) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854107422429315212) (lf 1130537659237564472) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 136905775538391) (lf 117660831105064))) (node (node (node (lf 4630585349) (lf 117658683703382) (lf 4630585349) (lf 4630585349)) (node (lf 31339772796951) (lf 810743596881182766) (lf 31339772796951) (lf 31339772796951)) (node (lf 6510321749) (lf 81373255860236) (lf 6510321749) (lf 6510321749)) (lf 3440913)) (node (node (lf 9346855575561) (lf 918833285130780688) (lf 9346855575561) (lf 9346855575561)) (node (lf 8389107765) (lf 918844281589432392) (lf 8389107765) (lf 8389107765)) (node (lf 16040927463) (lf 1044931881579905060) (lf 16040927463) (lf 16040927463)) (lf 3424599)) (node (node (lf 29140078338053) (lf 1117004865827602460) (lf 29140078338053) (lf 29140078338053)) (node (lf 1646665) (lf 828747553117241358) (lf 1646665) (lf 1646665)) (node (lf 893009) (lf 114362497499206) (lf 893009) (lf 893009)) (lf 138546787147792)) (node (node (lf 130303739076749) (lf 1116988373152940072) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750395977) (lf 1130538760359821392) (lf 53331750395977) (lf 53331750395977)) (lf 9150697582724241866934) (lf 1116987276527599660))) (node (node (node (lf 4764803079) (lf 1135043453861691459) (lf 4764803079) (lf 4764803079)) (node (lf 7010591510958326464662) (lf 9150539919346505515054) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510338079) (lf 8560117989505461846028) (lf 6510338079) (lf 6510338079)) (lf 3522847)) (node (node (lf 14295408787) (lf 1144026463994478608) (lf 14295408787) (lf 14295408787)) (node (lf 8523341855) (lf 1135019264605683788) (lf 8523341855) (lf 8523341855)) (node (lf 136355080093924) (lf 1062946280223637542) (lf 136355080093924) (lf 136355080093924)) (lf 3309929)) (node (node (lf 819750800901554310) (lf 100059182333982) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 936859236700815496) (lf 11007123492) (lf 936859236700815496) (lf 936859236700815496)) (lf 64328208916533) (lf 10939531292)) (node (node (lf 131403519221931) (lf 1135017065582231592) (lf 131403519221931) (lf 131403519221931)) (node (lf 46734814781461) (lf 1130538762373087342) (lf 46734814781461) (lf 46734814781461)) (lf 1040507) (lf 95663954616366))) (node (node (node (lf 22541129293831) (lf 138546786828304) (lf 22541129293831) (lf 22541129293831)) (node (lf 1515703) (lf 9298059832039456702516) (lf 1515703) (lf 1515703)) (node (lf 1990887) (lf 6789149494732342476814) (lf 1990887) (lf 1990887)) (lf 3457327)) (node (node (lf 1237141) (lf 117653515780124) (lf 1237141) (lf 1237141)) (node (lf 614467) (lf 1144050653250650208) (lf 614467) (lf 614467)) (node (lf 139104127639725) (lf 8707908129171172032550) (lf 139104127639725) (lf 139104127639725)) (lf 3416479)) (node (node (lf 10920940888539839889416) (lf 819754091852234782) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 59928820162629) (lf 138001058758712) (lf 59928820162629) (lf 59928820162629)) (lf 139104664330421) (lf 117653516083230)) (node (node (lf 12148170899) (lf 1135043453861691432) (lf 12148170899) (lf 12148170899)) (node (lf 12618104422856248672278) (lf 8707601867903835865096) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 8523800687) (lf 1135006073083625524)))) (node (node (node (node (lf 1204359) (lf 1117004865827602499) (lf 1204359) (lf 1204359)) (node (lf 134702322573461) (lf 9371900847131911159852) (lf 134702322573461) (lf 134702322573461)) (node (lf 1810587) (lf 108860778528776) (lf 1810587) (lf 1810587)) (lf 3219847)) (node (node (lf 112159649513604) (lf 963864884028997648) (lf 112159649513604) (lf 112159649513604)) (node (lf 1564843) (lf 918834385984782390) (lf 1564843) (lf 1564843)) (node (lf 15906676933) (lf 792724803948953622) (lf 15906676933) (lf 15906676933)) (lf 3178821)) (node (node (lf 86441664369572064459407374) (lf 918833285130780700) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8412670172895966150788) (lf 138000521592844) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 17114718439) (lf 9002947957855609290808) (lf 17114718439) (lf 17114718439)) (lf 100066497314832)) (node (node (lf 11068532865973856059404) (lf 1117010363385823262) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16040730823) (lf 1130531062973005892) (lf 16040730823) (lf 16040730823)) (lf 140204444672183) (lf 13087014952))) (node (node (node (lf 4630814725) (lf 1135024766928781398) (lf 4630814725) (lf 4630814725)) (node (lf 30239992635415) (lf 819750796135940142) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241820749) (lf 90169349013516) (lf 6241820749) (lf 6241820749)) (lf 3277077)) (node (node (lf 1225023080250851340) (lf 1144013269854748688) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1548469) (lf 1135017065582428232) (lf 1548469) (lf 1548469)) (node (lf 16577847527) (lf 8707691955289546227748) (lf 16577847527) (lf 16577847527)) (lf 3440987)) (node (node (lf 125906229502117) (lf 1135023662652096540) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259986953) (lf 1044920335231418382) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577896691) (lf 129756331606096) (lf 16577896691) (lf 16577896691)) (lf 4496539676)) (node (node (lf 8707709976289488486540) (lf 918833285130780712) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436448785) (lf 16846258284) (lf 5436448785) (lf 5436448785)) (lf 8121131113) (lf 1135014320024813612))) (node (node (node (lf 4765048839) (lf 1144050657881211000) (lf 4765048839) (lf 4765048839)) (node (lf 9076653869361651826838) (lf 9150548926545760272430) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827031) (lf 9076626823570268815372) (lf 1827031) (lf 1827031)) (lf 3326247)) (node (node (lf 954862087049461892) (lf 1144030862041055248) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12819292335) (lf 9372081008709192351820) (lf 12819292335) (lf 12819292335)) (node (lf 1925227) (lf 101166210285606) (lf 1925227) (lf 1925227)) (lf 3408241)) (node (node (lf 8486322024707295297670) (lf 139646432772126) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 828753601303609382) (lf 1663051) (lf 1663051)) (lf 136905641320661) (lf 136352529055772)) (node (node (lf 131404458762415) (lf 1117004865827602472) (lf 131404458762415) (lf 131404458762415)) (node (lf 102762974726246480931749908) (lf 6789032397843495747592) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2056435) (lf 1135002774548742190))) (node (node (node (lf 9740205152082650513412) (lf 98959536406544) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16711622837) (lf 9371864822732938641460) (lf 16711622837) (lf 16711622837)) (node (lf 1925315) (lf 1044931880103510030) (lf 1925315) (lf 1925315)) (lf 3424565)) (node (node (lf 1515669) (lf 139646432690204) (lf 1515669) (lf 1515669)) (node (lf 1663171) (lf 1130480481410842632) (lf 1663171) (lf 1663171)) (node (lf 130307497500845) (lf 1062950678941237304) (lf 130307497500845) (lf 130307497500845)) (lf 3408255)) (node (node (lf 3154468875) (lf 1135006070465789982) (lf 3154468875) (lf 3154468875)) (node (lf 100344237589254090412032012) (lf 1441947) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 9150688575524852891828) (lf 136347495456798)) (node (node (lf 8929043885775664726162) (lf 9150368781461153497132) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1108007568553951382) (lf 8560036922513145774088) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1148555360443678910) (lf 918834384642531382)))) (node (node (node (node (lf 1335435) (lf 1144026463994478659) (lf 1335435) (lf 1335435)) (node (lf 134702322458773) (lf 1116987273641721900) (lf 134702322458773) (lf 134702322458773)) (node (lf 1826971) (lf 129751499767816) (lf 1826971) (lf 1826971)) (lf 3449251)) (node (node (lf 1171471) (lf 810743593928343568) (lf 1171471) (lf 1171471)) (node (lf 1466523) (lf 963870382258569270) (lf 1466523) (lf 1466523)) (node (lf 15369543845) (lf 9002839852772854530070) (lf 15369543845) (lf 15369543845)) (lf 3211591)) (node (node (lf 1351843) (lf 100062001020956) (lf 1351843) (lf 1351843)) (node (lf 98531217821732469624815622) (lf 10403020812) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1144045712696983726) (lf 134152767569976) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 117660831105040)) (node (node (lf 130304007577771) (lf 138546787385374) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040648847) (lf 1130531063107223622) (lf 16040648847) (lf 16040648847)) (lf 140204310421719) (lf 139651063988264))) (node (node (node (lf 10000375941) (lf 138549404860512) (lf 10000375941) (lf 10000375941)) (node (lf 93696104730989123407855654) (lf 9150485876150976970798) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8389369885) (lf 9076536751577721241612) (lf 8389369885) (lf 8389369885)) (lf 3473693)) (node (node (lf 12013707411) (lf 1135007169977434128) (lf 12013707411) (lf 12013707411)) (node (lf 16980091061) (lf 9372081006510169096264) (lf 16980091061) (lf 16980091061)) (node (lf 16577781927) (lf 127554355527716) (lf 16577781927) (lf 16577781927)) (lf 3408225)) (node (node (lf 1026915284114751620) (lf 1135024762163740700) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 110514274869385) (lf 16845537300) (lf 110514274869385) (lf 110514274869385)) (lf 16309182643) (lf 95668450738204)) (node (node (lf 61026049810447) (lf 900819985864507432) (lf 61026049810447) (lf 61026049810447)) (node (lf 6510223377) (lf 16375570548) (lf 6510223377) (lf 6510223377)) (lf 136905775554793) (lf 810743601377476654))) (node (node (node (lf 13355786375) (lf 2013495312) (lf 13355786375) (lf 13355786375)) (node (lf 66524279136309) (lf 1135002771931267118) (lf 66524279136309) (lf 66524279136309)) (node (lf 942181) (lf 129751768203276) (lf 942181) (lf 942181)) (lf 3309867)) (node (node (lf 30238650327047) (lf 1144031961552699408) (lf 30238650327047) (lf 30238650327047)) (node (lf 1564849) (lf 9372081013107238862932) (lf 1564849) (lf 1564849)) (node (lf 9224444023324234301610) (lf 9002839861568947552294) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359091)) (node (node (lf 31338833174537) (lf 1116987273641295902) (lf 31338833174537) (lf 31338833174537)) (node (lf 13758980235) (lf 1130517866820010022) (lf 13758980235) (lf 13758980235)) (lf 139104933028069) (lf 10939072542)) (node (node (lf 8781505959783715651750) (lf 1135023662652096552) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 990909030104334484) (lf 792711608869699592) (lf 990909030104334484) (lf 990909030104334484)) (lf 114852565098911132447113276) (lf 1144009971319988270))) (node (node (node (lf 1138699) (lf 136347495153680) (lf 1138699) (lf 1138699)) (node (lf 499763) (lf 963869282746941492) (lf 499763) (lf 499763)) (node (lf 8929278100447367282850) (lf 114358739402766) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408183)) (node (node (lf 253979) (lf 138546786926620) (lf 253979) (lf 253979)) (node (lf 46734412128261) (lf 1130494775062216712) (lf 46734412128261) (lf 46734412128261)) (node (lf 1067481769849749676) (lf 13960085584) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 116561319460899)) (node (node (lf 11611234443) (lf 1135007169977434142) (lf 11611234443) (lf 11611234443)) (node (lf 130306155323589) (lf 138004682637422) (lf 130306155323589) (lf 130306155323589)) (lf 69827109511283) (lf 139646432993310)) (node (node (lf 64325255864371) (lf 9297969755648862617644) (lf 64325255864371) (lf 64325255864371)) (node (lf 778333) (lf 11812274184) (lf 778333) (lf 778333)) (lf 8523849849) (lf 1116992774085738550)))) (node (node (node (node (lf 7158066364012550996100) (lf 116561319559252) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 9002839869819446395028) (lf 9372062976718496792620) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056395) (lf 792711609138135052) (lf 2056395) (lf 2056395)) (lf 3293449)) (node (node (lf 25840603750407) (lf 95663954444304) (lf 25840603750407) (lf 25840603750407)) (node (lf 2056347) (lf 1144014369366736950) (lf 2056347) (lf 2056347)) (node (lf 7047274567) (lf 8560036937906308562980) (lf 7047274567) (lf 7047274567)) (lf 3457357)) (node (node (lf 1351717) (lf 1135017065582231580) (lf 1351717) (lf 1351717)) (node (lf 15503909063) (lf 1130537656284774412) (lf 15503909063) (lf 15503909063)) (node (lf 909417) (lf 108864805060676) (lf 909417) (lf 909417)) (lf 13087014928)) (node (node (lf 130304007577765) (lf 1144052852273938462) (lf 130304007577765) (lf 130304007577765)) (node (lf 1071978771065159822) (lf 1130531063778312272) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 140204310192311) (lf 954857689941966892))) (node (node (node (lf 13221798021) (lf 139648916504672) (lf 13221798021) (lf 13221798021)) (node (lf 135801968418983) (lf 918829987938271278) (lf 135801968418983) (lf 135801968418983)) (node (lf 138553297895628) (lf 828759097855115276) (lf 138553297895628) (lf 138553297895628)) (lf 3408159)) (node (node (lf 1220629) (lf 954875276826345488) (lf 1220629) (lf 1220629)) (node (lf 4228309023) (lf 963882476886474828) (lf 4228309023) (lf 4228309023)) (node (lf 8121032745) (lf 891809494383247398) (lf 8121032745) (lf 8121032745)) (lf 3309923)) (node (node (lf 88859811084653856798556166) (lf 139646433230876) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912455598217) (lf 96768030105636) (lf 114912455598217) (lf 114912455598217)) (lf 68727597867061) (lf 100060054863900)) (node (node (lf 11142328850567594852366) (lf 1144014369366392872) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14430150867) (lf 1130534363923857512) (lf 14430150867) (lf 14430150867)) (lf 136905708437688) (lf 954870335063883822))) (node (node (node (lf 11208417415) (lf 116553869918224) (lf 11208417415) (lf 11208417415)) (node (lf 1405189058262908968) (lf 9372080992216517935150) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 1990885) (lf 792723703900438542) (lf 1990885) (lf 1990885)) (lf 3457325)) (node (node (lf 12282159239) (lf 1135043453861691408) (lf 12282159239) (lf 12282159239)) (node (lf 104466222612656) (lf 9298276023513268551766) (lf 104466222612656) (lf 104466222612656)) (node (lf 8389500973) (lf 8560226090190170095654) (lf 8389500973) (lf 8389500973)) (lf 3187075)) (node (node (lf 57728185999397) (lf 95663954444318) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535388921925) (lf 1130531060959739942) (lf 44535388921925) (lf 44535388921925)) (lf 136905641205941) (lf 107214463729694)) (node (node (lf 11879694508) (lf 1144031961552699432) (lf 11879694508) (lf 11879694508)) (node (lf 1098999269653250196) (lf 792723703497785352) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 1139548161054572732) (lf 963877534721294388))) (node (node (node (lf 7453250302387237781643) (lf 6442778640) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 417835) (lf 1135006070466150452) (lf 417835) (lf 417835)) (node (lf 7315693637) (lf 6789149498030877360148) (lf 7315693637) (lf 7315693637)) (lf 3326265)) (node (node (lf 10478164980977407000588) (lf 94564442800156) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125907840344261) (lf 10402988040) (lf 125907840344261) (lf 125907840344261)) (node (lf 1957999) (lf 16376004724) (lf 1957999) (lf 1957999)) (lf 10939072528)) (node (node (lf 1417261) (lf 963882476215304222) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132676) (lf 1044936279022436408) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 69826975260727) (lf 107214061027368)) (node (node (lf 64325255864341) (lf 9371846803936382615596) (lf 64325255864341) (lf 64325255864341)) (node (lf 778315) (lf 101164197019656) (lf 778315) (lf 778315)) (lf 8523817057) (lf 1135014320695902262))))))
set_option maxRecDepth 524288 in
private def p23131 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x102c1cd424d865e0932251c2a91a79011602284a28d5b174469a468d85563522345c2eb1bc9175e25384c8849f0bac12740958b960252080c0f50201041e07b8106821b03dc086413f8b8a175a081c0f50205041607a810481fb03d407e40ff81ea03fa087c0f7021d042e07b810a821303dc0844113822604fa2f4c5c70bd1191e34686468c771a3431d462d8d1a18b230ac68b0c2919fe345867e8c271acc309469f8da61a7a32ac6d30ca918a636986288cdf1b7433746538dba194a342c6e70d09184637386108d371b9c34d452d8dda14b2343c6ed0d0d19d637686748a5b1b5c29644598d821162355c6bf08b1101635884048d131abc20246878d561012342c6ad08090a0634482808d071a1414046578d0e0a02308c683050105ce32b81728003184400046138c26000230ac6150001050602781408d9b013c36645e18b9617826bbc4ad1aed02f607c80bc8a73173c29c45ed8b9a17b22f8c5cd0be1052e08c814a829304640a44139822e04e209ac117026904de08b813686130bac184430f85d60c3a26bc5d109ad177e2e585de8bbb172c2ee45db8b96176a192c2ed064907be08e81ee8267045c09945e38b96178a185c2eb06150c1e17583069acf017c6b34dd580b637526c4c2d11b11357e0308d5e9adb0bac6b64d4d887a35326f2c3790615351e14a828f049106ce10782a0835b06b414381b28d770b3c6a346398c720a0435d86888c9f1a2c3274de386a60e126f0c4af09a211da6b3c119048a359a1fac41907e9377e00a80ce85f70b8c17d4ddd856e0a8218ac49f06291886050801e8827127c31043a188720f621cec39d08260e82251c1570456097425146818dda1a041404dc988ca131a6cec4851b91355e08c8d5687bf165411043db87b610241ef46e18b2a0fc2186c2eb06191a4634886e1009e36726edc41907d537661a9839e8947044c2514dd789120d1a6eac1cb1ae5374e22784229ba300dc0474dcf895a131a6e6c58508ed090e11f82430541187625584c880db18740364dcb8912131a6cec6970d9901ee01b807b032a0232251c4a31b39372626884f69b8f12142634dc58c5618fa6e1c17d0541187630e86908283044c25281409b1f07346b943f387e601ba0d0c1a1032a0a82363cd590d2d1b0e23685168c430c5434a86c287e71884345869906290c4e1728312866f0bb419b8d8e87e30fc420883f28c3f0efc1f7424f8a5e124c23b424d9b76011c363806f0d66187a110c24d051a093a10fc221050a087a6e0c44f06320faa6abc0611aad35861698d609b7f103420382d10be136f62c78d748ae7045c01c81328adb0d4c1cd44fd8ae6117c2b644f989fa117427c465f8da6197a6ddc49f098136e60b581be9b6f134428b407980f202326dac2cf048d36ce23a801e9b63116c6d7c45d0a2d31e62d98c789b5b021c4924dab80f20292048c079012136a66a782a10a6a07ba6d3c52f0add0dd616583748de31bc433cc6dd0cf136960d581b302ee023a6d1c079011d368607d808e9b3f046c0bb801e9b3b08ac0a046d9802211da366c4a5062b0b9418a431785ca013c18b46498c921b3436c4d9b83ca0a826ccc119096611da6cbc05100f91876370861c9b2b05d40ea4d9383ba145a350c6dd0d413646052839a9b1f00d418646df88ee173c29984228db7129c26346178c2e1b6a17cc2e305f11a5636f86948257103c210838082230444095467d85c611ec19882f88c9b065c150404b8226012c114813f04bb097432686df0cf901f60ba807d014902562b385de8127024c00280949b1b0eb40574d8b88720bf41c04d898b9a11442cf85f09b0f0b342e685850be1158e2b1855308ed0dd60ba81dd03b10dc61b883f906e917ce2e682cd0be51a4e1f386930c8136162fc860315cd360e2fc89989b03180c49d45e1887a17826bfc3590ba2114c28485f3051e135a6bec5cb0bbe1784297848d08ed35ee08b8033092a084c09c460f8c3a1836000860f0c1935e62e685850be2104429c4d77891613226bac2d10bdd0f4e08c84b902950f461e883d3084535ce08c84ad029535c60f682a09adf079412445f59a6e249c043890087d317342fa438d85d60c3c1dc830c87170e2c1c683e9084535b624b803f0615051e08c81469ad714bc2d3463d816e0a8203fc0fb00fd07260e481c30541032e065863c829b04640a64d698b9a17ca6b3c4b70299053e08c814e9acb14d423b40cb8dda1ad2063c0c70196007a6b1c43907ad35862e684530a2a17ca6afc1190972053a6aec2b105bd18be366862e9ab7172c2f04d598dc21a426abc4b90299355635a86a58dda1a92353c62b0d6d196e373865a8d27185c353464b8d261acc3254d538cde1b7431a45ef8b9a17ba6a8c4d109e913360ba81d68997132c22d84cc8da312bc2d246198c321b42128c251052a076a6a7c11b023a0a826a6c5cb057213c42f146338c3218a4057462b8dce18ca30dc61b0c5519b6373866c9a970bbc17884229a93137c0c74d4783ca05d415a82a09a8b03d421b81008d7b1b7c326460b8c161af422c46678da6199a331c6ed0cc5350e1df83d88dcb1b9c3724d418dda18f2322c6bb0c891bae37686ea9a7f186c31c4d3d81ea020c0818d3b815e34e631986e70c4934de69b8a07010a224a69bc0830112231269ac4d70536108a699c3590731) (q (ReplayFast.packedGroup 6 0x1782597c50908ed2cae0428102960f162c6e64b03844a06e257fc0b71c292bee5eb8c6f02b631923bfcc5f18ca054c5eb477d858a06fa36cc3b90ad9120e02c80e485f72dbc5d680371d2500be241802e8227013c089402f805e0bea088c02f09060442325c0f901f61df43bf801e8b77004c36c42fb85f2192c0884291882e0a446b44113894a044a095c47b05f100860108b6e808700e46c74021975a008458382fb00862d640a98b4680870bec2428e63033e00f409a812b008616ec13784c68b771214144840f08ca177c27a412b890a067c09a8e6300da00e42dd846509ea13dc2ad812b0772132a2ddc485033e04d4731806d00721b04263855b09f20ee409542fb85f62ec425686b1039a004c02f85bb02910bee20b84ff1d5a2cbc21082fb06730ce41cf42fb965e108420b84ff07450a5e06880f280db00fc731404386760a2414b8af3043a067c7134021975a0cec0108aff1752056c5ac4021975a2c0c248819f15f63a0c731803f007a008401c833b165e2bfc595804317522e2c58b8bb51d1a029c03682fa96072c0c5834b2f80b63aa2583c33b15fd2c0e5818ba886f7068c1bd8092960705845a34afb86762c1c57d8b4916fd2bee57d8eaf16052c1e19d8af51cc6000c3588b2f160e147c5814b2f9752058c5bd4af596ba2c0c57a815915f52c9e5978163164d2bce59e8af315ea054457d4e9381f63a4a5aecb5d1d612cf6759815d02ae2cf2759cb4f02a62d0a5bfcb7f02c22d0a5a4c16316913ac65bf815b169d2d760b1815716b93abe0af816315e52d26581815d16913ab625686c09d5303ec0e580a49d27068c0464d8f8922069c09b433b9d2603c45bd8ea906763ab45b780551b1d3ab65ac815116de3a845a34ea99d521214210841700ea014402b8eab8bae0e8a754c0f11d563aa45bd4eab890a12b403984c89d5300cc5a3815116b13a9e5bf8b4902a22d72752cea502be056459e4ea5968605545a74e9397523a4c5b74ea3868a01d2749cea1168e057c7494ea18066398a74fc48509ed1876242861c9d2b03e407d8e949cc7067c7314e9d8772024a6c7c421082e37546c783a29d37108420b80fb014a07441cc4e998842103c07d8093011a00ec1bf4d3784220f621e9c44d0219018603083d2951b34dc43240c3827a2a32000c001018516ee26884b305220a5c24285bb1a9236642c4824a9d2f16341f54e9588c2118c00f4e9381e22dea748c2ed07313a3e1388d488b7704642428297083a13446a484770b7616e429c4b358a9a177a17dc2fb16693a361998b8a9d17165c2f84e8989a236626d9c0f901f611cc6d94e878ab2177a742c26b05bd08c60b585c7031e387432c86eb0cc617a411881ba812b10ec15b80949d07084c09a4e818112040a342c4450b8e03d421686849cff05ec0ec4e7d8aaa159423b4e7b885a34a20c8c06b016506360c8827903190fd622783f5074534a615480830205348e1a983869827348c609832d1a5139e622c82f70c290d7e201835f079539de2c684510be139d622780dd07dd39a62cf8e689ce70b4c6b44e71896e0522737c2b31ab539b602d81469cd705ac2708089031d39a6071824a9ccf19bc1024e6588a217ca1adc35b00fd398e24881368d87119c3614e618ab6086a72fce57037d397622985f29cb7124409a4e598b1e17c272bc6450cd1395609e81b8820b198469f81049ca705ac0c74e518cde1972191c3230739393e2ad85de8287050c6da46ab8c261aaa726c4bf1a37088c09e825919a2391c68d4e4b81a20882087c2bf089603642bd810f0472392633c86409c8f12cc0a44e4582a63312351c63b0d45390e0d781a91c83124409c4e3f877e0fb271ec13d046d38ee0e086670cf538e60f1813d0cae199c0dd4e37823e06a271ac28f035538ce1ff83729c63354c1044e2f854610bc04480c1020938b625681489c5706a40bc84f29c5303442ba824a9c4f122c09a4d8d810e02740868d8d1c4b18a4321432586760c926eec56f0ad207946ee4e23816e07ba0e9c05b03a5388633281be9c3f199c32b42fb87920bea357c05b0d5d38763408659031d386e24a81349c33125c01f81369c2f00e409b4e0d892e383270ac53103dd384e22985f09c23052c35d814c842f00f424a82170271383e24b803f061d383601f830c8d17122419e803b0d15382e10881389c13033410e435586aa135a703c1e50495381624a81389c070794167824a9c0303346a140bd81ba02f26ffc48b026d37f61df8dd29bf7125c09c4df9868613226fbc19d026d37d601981329bb3113c6ec4df380ae0cec03a4389806a0d0403a43838706102c1c44df18dda0d4c203839883a7074c259814e8d5f074c3574def8a9a11da6f6c2c905bd37ae32f86569bd3079410c4de7896e052a6f2c17d08ed371e20b8421073535262538dc69a7b0b746164d35890e12a42db84c692eb0d4c1bf467d891e0c3a240c02b0cf90bee24082fa92cf076c14a82468d671acc65146ed86a60e02373c0550d611b7632384048daf015403a432580ae0c921abc35700fd094616782508da71b4c12c825512d91b4e4ba825b12cd1b0624284c88cfb0da433e46bf8b8614bc2e0411382261b32327c41108320e6a089c6990c9e044a359cca702b23262358c1cd0d5f12cc0a5462f880e1aba000c62f00010c9625583248d5f) (ReplayFast.packedGroup 6 0xa407980bf019a351456a86310c6e18ec331822f0c521ba40e0850102de141428d8521027e02c42a1853d00d21aaa014c0ed0052320203bcb7b1a7202b2014c3e118d201446d580a5187a001403b802900ea185419383190d320c4c66d4f8b857a04f42fc893f13320ab404e81070c7e190c32086e50cce19e40e08eed0a3615d46e685be9e1b15d42df4af795ee2c8e7bc8f75057a04f42fc8b21127e2b744cc8065055a3a4c31f862b1e1a03ca590c5f915ba2664749844b013a190c5c586670a42070257bc0e901ce3de47ba82b5027a3e3410c819d03263e2c57b4b0d96462c841504af781ca005407c80a505422bdc59180a716193e360f380e51f1701642fc8999013a31a27c4c0db0f1e1e2c47982ad1e4e35e473b8f2f1f0f18fc3158d45017e3be4597c45316ba2cbc6b44f858c0627827c1ce631f0317e44214f7f8f1e1e2c7314f7d8c3619a27bdc60314a93de62fc8a589eef180c54d423b855a3be478880bf03c2351411d86750c613dd62fc8a9e9ee714bc62f4f278bf2279278cc1e904353bee7888e629dd307942c78248844f13fc6b440db84da0ad44cb822703ca0b2416f81dd14ae0b0c06d844d1d7e3c14283864502761bd412486518aea17a206dc997056a089c16482df03ba295c04e82c303ca278c7938ae91b122b6c74986430cce09dc09d82490b1e036a13bc1c10372146c0b480210541036e4f181e510760ad412482470b3a037c07380e901b6086477d8af5025e131a113c997056a2a7415f822705be0b341658ae914ae3c8c7824227932e2a7415f89e3056a077452b8f231e0a2ba41668997153a0afc52b8f0515d20274087827f03c209dc0dc822f0cd218c43288645020e3c641138ae5127a12fc7a28ee902c93c1604e8ebf0a0e3c14321410f813a0afc0878ae51e32190c33381c109fe3bda78cc09d1d26043456d84411e3138ee2298e3a821f0afc12c810f15b6114471dc5f11ad215d427f8e3b1c793dc620b82a09edf016403e4f6d9c8e39c42f74f6b8c5603fa7b3ce471ecd193e32783ec9ed339c46af814700be0fc27b3cd5f1cda0e72791cf2315393d96068810a9ec7141c72f4f6194aa3afc4ca4f5f965634a45024f5d92aa2eb44c34f5b9b8a3afa719ce3301e53b6e2b08eda9eb335047abcebf132d3d562b080cd043d3d4e5d68ad29ea313fc2f44e69856a39a410c4f4f80ca03ca7a6c4d90bb93d2e6ce85c29e93163c6df85de9e8f196405785271ca53d1605f80cd020210cc5694f438a1e11da191c513003e028c1914abf875e2afa7a0c2190542047c0b481889e7f05f47664f3d820e043406c844115ba0c641cc4b3d875e10bc59e4f3b89fe070279cc57507d13cde25a83a29e6b0c641a3422f9a820274117840102193cce5d6893a9e6329544ca8e9315b13cbe77889a49e5b352c6be4f2b8aea08da794c9fb175a2a4a280c1710a0206fa793c5cd0b962ba2792cd6115d13c8e4f1813d14ad3c8649d8b2b15893c7e4d2809d12913c761ce8d5703b53c6e2048419070d3c662c685f09e2f35844f24f1586d6340a789c5d102f20a82788c2b5025e157c10d422f81ee3504331822f0d013afe2268ebe9e1f286c24c893e9e1b02fc6a24f0b80a201d2784c58f1c253c1e34689549e0b199c0e04f039dde241a780c8e9013a241a77fc62b1a893bf6076821e9df70ad41508219025a367a77cc12f0abe087a77bc4531ad118ce31986429deb255424c88e89de727b424c89069dcb3b944fd4ef192923a4c4ed4eef91d23a4c499462185860432051c0a30c413bb60dc827f04753aa67548b069dd731b47368cbc9dd3047c10c4e93813a0b0c7494ee78cbe18da772c499122d3b8e48b8b2b151d3b86074834a9dbf33bc2ea8cf29dbb017c0a545698ad20872759c4391d653b6e10f8e1907b53aa62af8ea885ff13bc17f4ed9852a0a1c10d4ed788c6118414a828702f6087410d803d018a007a76ac1e90a713b4e10d821d007a04da768c7a30f4a11da767c4df140935e60f485511af110c6218892c9d9b0d6426b4ecb83ce007a117c1b9045e041a764c6e5027d3abe2ce8eae9d8f0a840b4818e9d8b075c76181d89d330a540f381db00ba007a1c2c40f08423a641c24de59a9e37941504dff807237fa761c05b02993b060f482a09d7f02740864ab9925a2cac55c4ebd94aa02744ca4ebb8542353c0bc84769d230bbc7484eb9939a2cac4794eb788a617b275ac055028d3ace17e837e9d630bf41ed45118a2211da757c59908ed0d560bc83549d53170c2df84c5160d3a4e225810c9b170ee46c54e8d8772378a6fbc0391bed25d617e89749d070364225810a9d0303341ed4499886e34a217fc2ff093139d623b8e63028a0922734c2950361398e2c4859308ed38ce03280b29bc304f46674dcd8a76158409f843115a93636227839e88270c641f843f985863632194c32908250d7e1fc835e8b930b44734452d878639d20b9c5c90a59045608a81729b1f0aa45da4b7f856e2dfa5bdc2ad16f52d762298b5c95ff083c57f4c5f859a17cc6f085f0976b10d47404bb1856e03342b3821c975b10cc6944b2b886a2caa5d4c56107b11a4e349810a9717043471280b096ff156c2ee4b7b886e040a5aec50f0b1617b25acc3af015d2d2624581b0968f10d40428b3d815e188c3128d410d3638cc08644f189e2))) (q (ReplayFast.packedGroup 6 0x142475741a78052017c2d082b5059a0b7c111876b0eda257c34c81a712f239344ca422384463db401485a1056a13c4282897917f604f46648259097e3342664c09d057e24ec5628827075e021406c80af15b2188c22886631e7635a25fdc2b509e21f143e4890714aa28fc12c84bf010a311c0d184530bba35fc6b48b678a1e39f22d0c2b50aca13b42ee450580520ad42ad8e7717f6177c08e8407034e1f24414809d027a0364282405f80be2d9c0148cdb184200a415a84f116ce017c16b8cc90586027466d8d01107e2a7c4218ac9127e07941d78085168e02bc26c86230bba39bc6a0840f020e3a4c78980d115ba39f42d0824a9a0302741618029056a13c475f863f0c8618ac33385fd1e42141c13c877c99e317f454d4cdb97f604740f287f5034d332601487c50f9229640d385fd14a92d9e5b3876d0ed6017c01481a7184326642fe899496cf0afc01482b509e22d9c4d28f1f13ca273475f83af0c8618a4057808511e52d9e111805f199204640a48e6d028e11a4256800d000600a415a84f116ce069c49f808f14b22b245738085013a12fc6104cc980be332452c8029056a13c456483af027a0274421883f057e069c49f8ae7168e096428d8cd5199a0e546334cc996ce017a5fdc2b50ab62dfc0cf821a96cf0afc65f80290f8a1f2466481a7856a156c5bf84ed09ce067c10d81e90b8611dc25485be80bf00a415a805f12be266428381a71bda25ca0d3c94912be0ad4111813d107a32f412c89950ab6353416f8981051a069c04288e8907b05247238eb5095a2fec67881631a01069e15a8cbd187209644ca855b16fe069c10d405f80be00a415a84f105be0aec1648a2f153e2a3c48b809d1d7e17be04283f5875e18ca02fc029056a0afc02f89a51e3e279475f863f0c8618ac3338507037e13c413c8eb880bf088c2f780290276357c0a48e471ce239b40a38eb5095a017c5b3809d07ea29542ad85bc8bdf20f46648a590bde2b9a664c5fd057e295465fc13d1e0920f601482bf056a156c6a685df0bba0b7c203840b084a136427684e7051a087405f85bf0b8615d425484c90a2e0ce404b883d127e2b24632c3af168d20f615f844d07a618fc32186450c56199c37a85e91642040441e82791caa28fa590c507120d20f604280fe86730ce41d1423b855a2caa014c23b059608ec16680288cd30ab46a2439186360e72014c23b05aa00a206dc5f9127d00a611d82c9005204ec73980db1e4e05247368eb5095a360c7bc809d16cd035e1e085870aa23b52014ce7304760b2415d80db1eea3c9c1c88d831ef213fc09e809d038231943328669072e0e543158645197e33047498ebf020e0b9456e883d01ae034c49f802916f602ac5f4439181b608ec1648f751ce63c9c1c88d831ef204f404e8c648723036c11d82c91e4e3dd473982bb012e360c7bc813d199217e449f851f0a42146c6628cc1168e331c1c88ac907722ac4360806b0952336c5908ea981d20fc2739c2d7047539a62288e729aeb07840e4423b84da08ea606cd611b092f6e1958c0c847708ec0ee8bda9ae70794123423b84da08ea66dc13d17d131be374813e847708ec5edc2b505bd2f5e203840b07450fd64d28a2f04b233d42bd83f514992f561a983a296cf2f5c775816318dd2cc65f48c65014e30e257bcb671696055c57c4af189520fa2420c07d1b5606ba2f7c13d04b232f225bc319048b113c1cc423b85ba036c15a823b023201842f781e51082091412584b70296004c02d805515ee163c5788b3112f12bc62c78bd517b22bc25eac58f0b9a079415a8f1305423abc0c98ed909262f64593806b06962f525ecc6031d792f563018aac964f2f545ec815f17b52bde0f282b515ee2c9c2638b31825e121c10d4b2795ee079415a8b270b6e3c4c0108f791b06175404e8b3095ef079415a8af71e263614593c1e51df52bde7bc8d83013a2bc65938af0848b17bc06d823b00be09146b986b11aea1402420c1e502760ad44d28f1f12920b0c2fc89e50b9a362479786430cce07040dc84ff02d23dc42f945ef8476036c0a48e471ce212b42f785018b82361211dc23b0a02036c42081e5048e0ad407480e7043204bc0c98d850b9a25e457a82a0908307941248f111dd2091c15a80e901ce087410c85b7022e2bd47898f828a0308ec06d85f913ca3ba47c2423b8a0208ec06d8f771b0a21047bd4979898e1b6c25485ee908304f42a18603013a0af4418883312760ab441380d915b211446b485f109fe12bc2cb81c10cca18ac6a28b7b1e4202fc040850908ee04bc2778e68904f114c28245438c06265229ec05100ea00140524505857e041c32186410cce19e40e08eed09fe3ce2280c23b1f0a036a11dc0db1f1214046bc8e770a8639dc6bc853d0a0a39dc6bc82bd047625e404e80d9104e24cc41482ad08a62cbc6b48ef909fe21024bccd790ed61db42298b2f0be2117477c8ea901da25e40358bec9083070405f8eff0cc91a6627f8e5c84770af411d809d020e190c32086670cf2070477684ff0aea17ba11dc2bd1af223a43b5876d08a62cbc2f885750475150e3e287c9145e29344af8907057e036422582ad1f0e042a29ece771af204f4282c7f50fe625cc54b89171d260ab47c3450195ee3dd47bc82bd027a3e2c06885f9107a210449f8999055a10dc04e80d301ae) (q (ReplayFast.packedGroup 6 0x183474e8ada8d1b08bc6b08d831f7a3dd41558029057e17e45f58f0f13ca18c431b863b09be19d432f86e90d1a06346e6827f02ba054c79585be9d3b1a5c18c83130c9e3a746294fbd80523e0a6c6c22f1ac236347ddcd8515ca3ee62fe8ae89b1b08bc6b0826d0052363450c8a9d17de24f44cb8ae91db60afc22686310c6e350431483d3021602cc04b80d101b20e941da8adb155e3ede18c864e9b1b08bc165826d055e08bc01485f9143620fc421893f17d63c3c4f282ab00ee18dc31d84df012e18a432f86e9004237340c780b302d20e941d783b51d822b2455885c306a616fc26284c31f5236342d4464f889e193a7d3c26d1f4d3e2649d8fa31f113ed617e8d629f67123427a4fb182f60d6a1f4c45107d108d67248234826f08647c981369f5f11345c54fad892213d27d5c5830bd115460f2855f0aa239d26e1c5d11b853ea6286851308ed3d161df843905fa0f5276dc2a900523d4c7a28eda9f4f08bc66dc2af19b53b062e78ec09f4b3e940ec4e7f80f20234006817b1cfe3e960ea84b302993e8e50b80831275393e15b8e4e86fb177c1be80929f4336b447f808514093e7e1d284b69b5b020c6d6422f84da08ba211c3c30845395e79c8e5713293e766a08663020e06e4068813b048d3e662708f989f37124410d4f99810e2cf27cbc08716b1385e7c98e1704313e567b08ae69cb30b4472c4f938432125410e4f6381a23d3a7a3c4ff0be5395e04e8ae71e8e395c75f4f598bfa285a7abc09d1ec63afa788c21b09223b4a72fc4ff1cbd08be0148f11056e3d647ab8f11045e0adc2ef843d124a00a447f80870bba136404a892d120e24fc1628f9111d13d5e0148f571e220adc11780950bba177c26c843d1f1e28147c98f5914353e4e0428029012a282c16289551f23027459e4f57805227b40418f11056e08bc04a85dd148a13645d686370cbe063408f821b051a3d5a7c7c2a9010605ac5b38f879dce063a7afc08302d606227adc09d044d3b462298d690a12143c7684f11855e00a47888f59859a3d5e0ef82de9e233c447ab4f5389323d4a7a3cae7058a141c0df4c218c06285a581c5fd15c9183e2e38b0288630af41628a9e845f08bc218860f18423d1c3b5876d12e93d1e166816b0ace0abc04e82271e8e1d1c3a589749e8f196431882a901062d9c0c78f0789b21782113c2c31a82198c08681bf0882089a610c4310c1e159c2ad8f3918423c1c04e816b0552020c7a38ad508662eb425186310c6e198c32f81bf0a3a063a7a3cebf0c7e3cde3158bad0bfa2b42783c93f1deb17f449d4b6785522eb455c460f8ab61f143e4860f12eb2d9c72e460f94aa17f452c45c985ae30fa218c5650aaa159c2ad82af005223fc3d287a312aa27b450b8a0b013a0b0c21985fd14360b34218810d0c7e190c315866708a60b346b48c5f09fe17840df82791ebd0f9e2bd83bd01b20f9a218c44116ce35a2117c53b00523d6c78882cd0c1e05ac11789971e6e3bd47738f06845f00a429d8f5b02d63c4404e82c3086224f45f782a912ea35041178e93153a2b6c0f285c892eb0aa431186310cb202bc5d68d291656394c1d283b515a6109456384d912ea2aba218c2c3013a05ac21881e50b923e2c78186030c8624ec3338ee9027606e2218c2ab058605ac29d8f8b122e08bc26f86030dc624ec09f85610861183e788802914320b3401487a30f4a180c50b855f0aa22cba037c60f00dd3c460148f391f0e3c447c6893d15d2265c7ac8bef055202747a34f8d9f0e036c7c5c16b01063e2624c86370cbe1a327c3ca191f0717e450d4b0396063afa7becee703112c0e31f86430c22199c5814f7781ce08627b8c15f19893d6e52b890713da3bcc21b82ad09be31be31d8c6e9eaf3de452b4f439e72278c4d088f313ca252479dcf5b09313ce616182c513312fbe50c808312792fae49f808314352f765f58bdd02be2fba79bc955010623a231cc0f50c713cbe31f86430c5618a40568c5d13c62dec4794c5d827a319c0ae8c5c9e23188c6a08f111eae2ba2788c6250c56188c6a08ef51d7e3c3a77fc41b081a0f5a77dca57120e27b47798ef981063b6631b8ed58cbe063275aca9d1dca2a7c4b986311ce70b1472acd411d7d391631b808302d6197c0c44c1f8106307a578c4a715e138d62bd8ded877a1a4e225869296cf14245b34d5f9b56000c6d14d4d9aae0e8a5fdcbfb194e39145fc4bfb97f6056c0b08c988287037c0a14d01814e2fca678c09d1dd5336e16582de999338d416f4bfb97be05545f4402984da00a25a3c30f1c1e00ec0d44029856a00a4547c2cb03ba0b7a328cae704b22a7a2d1c55b16fe1364295837309760ffc32885bc8a0b17f44f042779e6e168a0d3c4b30a2d017e6788a9e805300a415a805f059a025427885a1034e1e3c3c589a51e3e25244ea88f3139a0b0c0428bfb1679069e014805f0b420b340d382770ed61db4111897284ef017c1668029056a13c416f85a1034e336c4bc8505012a172c161809d151e07945a3813b023209dc406822284ef0ebc13b80850e96088a13bc0af1efa09da5a3c1e5056a09246b9859901ce03a410c821d15ea064c6ee45ef92762b142f78f30951f00a42d082b509e20b343fa87f3151e245c1d78b4717f713642ee8e6f0aaa101c6b48d7f1e8514163e287c9145e088e2298d690be2) (ReplayFast.packedGroup 6 0x63432c8d410bfa26540c2c44d058e042a0c1c1e51c2e0324073808d1b6a092c07d817b048504de21080790b4608bc15b81e517620b2c2e582df0bba39bc2aa8565080e102c2078ddd0392071c0e28d730492038c13b40798b4600a421082b7045e025403c8137087a178427584e50bbe15540c18999143620fc4218a9f13ca2b5449f82bf08ee01ac5d68ab10c620d4c7d483b91a823cf404b83908307168c014807b005210842d182b700f204dc2f08f5909b213ac11782cb05be02540c281830a0a072c0c686611a7e17f47998ad08397054c0b08c3b1b9e311a0c1c421012a0dec021805f058214140e580a903063bd20e5ccb502a605846668dcf1a15060e2fe8182830b00a421085a3056e01e409b843d0bbe17847ac855509ca13ac1178095101617f441889e1030a01ac1dc8aac830b017c16085fd106627840c1847700d6025c28983911559060e4ca8ad107a637145d64137884200a40498fa1026e286c4f28ae71592194425f84e1188e31240c284851b9104de0148fa10126108404a8f59026e13640c1818508da1b520c2c4f71d3e15942488c47189a30b40b085af13c1060e4058b670c6e197c0e5818c826f00a40498fa11eb208bc1658421056e0b7c2e585dd1cde101c205840f026e312402f82c103060a840e3851b1895060e0148fa101262c442e381e1041a30b40c281830d0218c42fe8f20826f00a47d080930842025440582a916ce089431b865f026e05a40c481cb82ba141209bc421056e172c6a785dd00ca0254150820d041e10842b28555045e04dc79f86ad012e02840e580af074a0e647488e991cfa010418d8306826f3ea42fe883280f3108404a8029045e0b2c15b8079143620fc4218ad5127e2fac3168bad055210f42f084e50c6e177c26c8e7d0c52197c28980b3015a063c1d2809702d23c7203cc5a3005201e403dc5fd1f4501e609b8c45026e108415b829b087a177c2aa85e109b213ac11782cb05be172c014837b00f6047414a8029045e20e403c81d1006230142908bfc826f00a421085a305360adc2f0843d0bbe3d642aa84d909d608bc16582df012a172c40580f505520c8c04b8b3d026e047414a822501660e941a983811e3a0bac7d442259e6e189209bc5c7026e2bb402f82a103920b040b48bcb044a387209bc0ed026d2cf60148421012a168c4058323012e0a6c15b85e1087a177c2aa84d909d608bc16582df0b960dec03d811d052a20e236bc0310dad20e603c8f1d00163ea2191c0ad0c4618946a0862b1eba0bee16383d280f301e40468f1d00323ea203dce1700f60bec150429b845e0b2c21082b705be168c01480931f423d6414d8bcf01da04dc1918bd50bb90c8e0f481e100be0b040148fa101262c442e384210aca08346168323189213dc36ac4650b4a313c2f384d118950c8e0c281830c22189429380b2853700a42d180931f423d6411782cb08420adc16f809510160aa45b386370c52197c05980ad074a025c14d85df0bba101c205862f1e222f541cf8d5703d22f2c368805f04562f4a14dc4210aca15540148fa1015a025c05983a5045e0b2c15b82df0b961b5414a829b023605ec0e38f41073a032406282ed06463792405c83911e51b5621085650aaa00a47d0822f059602cc05683a5012e3c7428684f70d1a39bc40586d49073245c12c893a8dab101c20584250daa18a405980ad074a025c31786ad05da3ea22d1c029045e0b2c21082b70ab62dfc2ef8839012a0b7c203840b087a0a540f28bd50b462cf44cc8a1b153e2b5456482bf1a723e6259ec02908420adc2ad85df087a3e840498c45045e0b2c2108029056e156c41c829503ca177c21e8fa1167a00a421082b70ab6177c21e8fa11072079c0f28295023a1094205840716fe136411786d50cbe063408f815d043e1e3c06480a318192cf621082b70ab6177c21e840b080e2dfc26c8095005208bc4aa8a0b140a0b1c59e8d39812e30367a586ac8b4700a421082b70ab6177c21e8fa10126025431685a3179d2f560768ea1043d18b650d8ad5159224fc5d68d390d19168e0148421056e156c2ef843d1f42168c212840b080e2dfc117862d0dab1bcc31b86431a52245c47482c1089a0f4c0858097045a3d44356462d8c5202cc05683a5012e3d2c1cf45a388420adc2ad85df087a1094205840716fe136404a8029045e25545058a05058e0ebc59e80b3012e188c312862d0d5a1bac34d86d509fe168a581c439070e10641ee4137826e00cc10c4835812e1ab66a681da8c1b076c6ab8bd4884320d41178f25106a2c0c41a822f13c6183413082af005220ec41b82cf03ca20e42a88dc3083a103c20b84210042136428686ac906b08bc7d3860d04c20abc16781e5005220d46108d851b020aac2e68083093218dc32f8c0d082e17cc2f881cd0a1635cc07381371f26002c0048eae981b098415782cf03ca07247a080e71ae520d61178fa70c1a098415782cf03ca00a441c8835045e0b3c0f280291f0630346e184df0bf200844f24c0d859e17e441f88430aa120e6769821b0916170a41acee90dd307346de468d875e021c059460d9b1a08bc136860d0d1a2b946b08fb88d1b3034117460d845e00a434688351072286454e8bef127a278c4cb8edb00ce01a403582bf0c622abc6b08d4115d20f4c22680970132042c06880d301b2)))) (q (q (ReplayFast.packedGroup 6 0xb0c04e8917086e00a453082a704b62a6c73b8a971d26112c31f862b0dca3b8c6a280bf018207fc549813f1d62149c54481b980d62e2a0a4c2df059a3dd205bc05d0ad606e42d1853f03c616bc16b80b70b9a3db40a482bd027a38ec5a7809d17b217546a784530eda334c6c38c5f090a170a0a4ca5512be39dc15f85bf149a15d40a3c0d9089608e4724810a816f3de409e82bd1b0a360c0a38169016e39c40a484ad0b7902de2ea80211b0a00a45a88cd30542067c64d820118fe039c05b8b230b7e161c0f745af85be0b347bc8d83027a33c22d1c029144e04f42d182d70b5d183e00381ee8b5f00a4513813d057a25ac04e85110b9a3db42ea8b4f1c76334c0f0864c8b47289c775809d12d515ae02e81b9005215ac51381e3054e257c15f8cf305ae3de43018f6d14aa335c73b8a4d01b2112c64b810b01d218fc603866d0af3054c102456b827a33cc66b82d71ce205247b684ad0b7a36120dcc02904aa0964513896b14fa04f404e81b905be0b3428841b985ae144473b8a7701b2209a02ec53b00ba06e44d089e30ad623ca0dcc05d0a7606e44fd8a9d0ad6245a0dcc02900ba386c0dc853b00520b2c2bc81e304aa168c50c8bef127a04841518205185a2d0c5a286710ce6024c32f8d3f031a06247a980fd0a4e148c0b480bf196a32b4150868b1c2a02ec6b145a38a76358406d84578af20a9c12a81e31f06048422b84988af300a453f891113e615ae04184df055906e602e81b90aa9134e014813d144e078c2694555805226c44d089a513c626ec47981e302d60aac24c82bd0b8a18e20dcc05d03be06e22a5c1211c89142e15385c503c61a0c1408e390cf234fc71e85e71e1d134e15389ed1de6048422bce670c690d260148a7f1222289c4b589f315023ce479d41b980ba00a416f82bb059a06e40e581bf197a04f451389ed120e04840418ca30ae617220e5ceb5145d06fe01482551222289c4b589f3150203d4154809d02d6183a0dcce71029212b4233845b0b8215aa02eca8f00b901de6a9820680bb072c16f853b005201dc0b4805d136226944f18949137623cc78f83d3054e078c2e280f70586089c21b86570dc6199c09f851b037d01760b484571eda01740878a5680bb05e408d81690052134c02e8a610fea245c4b982a7013a089c31884531a8a17c46b480c10c0614bc2878a930a922a6a02ec195032e064c0bc8177023605a415e813d0a16025c6cb80a500ba06e422986650be235a4315852f0a1e0e5412785bb0706121c5ee834900d6247411d8aa68a1704f415e85c50a160a9c12a8b4d0d3238e2285c13d005225ac04e822718ba31ac31185270161134e2e28029144e1f244838a2f12be0a9c0f180f5057e0a0469f8d450182180c2298a4514aa361c2ae8b2e88af00a428585c51eea3de479c813d028e25ac4748999054e03d42838e38828f171407b809d0a2206e415381e31c3d01de0e582df09a601dc0d8848d028e1e2c3c783d308a63dcc2f84147891a13640148021028e17346a782a10a6238542b5801d165d051e014850b1eea115c0a38f79027a360c04e851104aa2d4463382a1014a005470a4511805214062fc8a8088af142c014800f1c2a0a8420d84151ef2115c02c805d07da2c8a03bc53b010201dc4f188f31e3e0ab42aa8b7a80ef134c2808f6d0346020401485110a96043c6d58076821f00a453f8a9d1e46265c0f1810e80ef14047b685cd005201dc57982a115fe385405c80f28aab18dc31484fd8a4e02ba03bc5011eda1734040853b00520194076803100ea15546a782a10a62385405d8015003a023c7da84fd0af2245c4b9809d00ed15e609e8e770af23cbc03b8f028af33c0415683b9165e149c29184c519bd155620e8e951b4236cc7da85708a9714ec0148a270f8a1f244838a57145e0a9c12a81e316f618d433784531afe081c2f88d690182180c29784af148a29542a4c55d08ed14462e6800f1c2a068420e841715e63a942f88d6901d2015c29784af07da169c2db8ea68a03020401483d30a1614047368dab00b20174028800f15e638541508b23083610541f6450180523dd47bc813d08ae051c6c1809d18ba319c03b82551221115e7ba8029001e385422b8e71029212b428044d38052045c24a8e05000a002c0038003014a38540a3802909a6173415084170be214bc597856a89a70f4c269850b94ae2ba4162842089a73dd47bc8457827a2c3404e8d82839714ec014828f05760b3416b83d3035613642108f75039606a404080db055b10dc1568c6f16f5072e0218e05006600140018147014a2cc40e5813d04aa289a210ca571e462ba47828996835706bc0d580391c090f4e79389e28647295c18dc09d132d0a6e226810a84ef01d4079422f802e00240474225844a2b9c2bd8adc844b15e42c18ad8841f152c22b8548839730fc6808c6c838b142c288418389a60e8a014c26d005104de63b8c55014e304203dcf110bb900a61178d61005101e600c800b011900a611782cb08420adc2e5802900f207945d8818300f6286c4f2893f17d62b541548bad0c6e197c09b84d900423b1a09bc02913ca108415b85e1127e286c56a8bad0c6e197c5f5862d15921384624815d031901ee01480790b4604dc03d8029045e108415b82cb03ca172c16f84d90a0a00840e48d7301a2039c10c811f1eb2) (q (ReplayFast.packedGroup 6 0x180c4f2854313c10a164a489e311e6268424c8631134a3c7c7a1816b044d07fe47989a1093218c416482df050a07fc4a489a1134a3c7c161816b1f39072e01489b1054e23cc16481cb03ba26942fc89e51b123bc431f862b1d72351428580bf13aa3e142c78dbd0be2170425385bf082215747da84c883b312441814167891604e206fc0df00ba12cc4cb81d903ba3c945f78167127906e60e18d4682cf00a453f8a190242059c143818c82cf17f457282c7089a00a453f82a50cb219743308d410dd6194c69f861b021603f406880bf1e9e02cc294852102ce04ec0dc42878bfa2b94163844d005229fc50c81210a36149c2708523158e0a1c2f48575063601ac55783b90b7e386c65a431b858e113405985110c4604ec6a08f6503710a1e163844d005229fc15286ef0de61bd431586290c8a03f4059810b017e3d8a0ecc0df00ba0b2416f8285050e0ac45f78f25005229fc50c812103b20bec31f86430cb618a427e818c83b30b1c226802914fe2864090809703aa076409d84ff0636063432c8d410dd6042c71485e8863700a453f8a190242149c2708523158e1444035831b155d144605981670ca6189a259c0df0a22077425945438b9a163c6de85f1038e105c15081ed038a16fc24385c08a23037c02e82c905be0ac4259c4b30bf2358449f44b39ac200a47c1850108af048426f845686370ee467c8e2719690c0e019813884772a0412d8ae6837308841ef857515b611242f441078c0629f206fc0df03be01741648029020e29fc41b883b14ae24f44cb82a5013a08ec5748d8915b63a4c31f86430c5618a4595850b158e2b4c21c81b900d62abc17e835304460ee4277837e84770b0c04e802914fe0a94283844d1d7e17f4782863f0c861914572862b0cda18a433386f51656142c3be85e9158e2b4c13f85750b7e14ec0dc81570af106e621c80ad016202041d283b50dda0bf4557410780ba0b2408385f9127e3c246c0410780ba0b2406f831b03be041c6c481b9038208ec5bd850b0102150c04e8d890592114c2f985f10a1e14242cc8603106220cc2f78ad108ee0d4c21c830309de0e1a11dc6311a82180c79841c185923c220dec1c104fa06f20dccf091ef5041e02e82c901be0c6c7bc8d8503be10dc15384010a2208ec5bd850b01023ce42fc8d83107e210c56e8ac915aa0274083844b087218fc37284b31bc63a341d281b9156114463188d410bf2360c7498adc8967136427484ef027e398c25944018b2a038c1ef806107e10c6e01485110c063c2453e4149807204e206fc05d059200a418d80df14fe295c49e8a19132e0a9407a842102d6027416186590cbe3e746a081e1021a100432b40df82923e3416482df050a037c610816b0c063e220a4c9ed09be0522083c09d1d263afc086810715ba11040688ad50b2a187a299c15d18c512ce29d85be81bf163c6de8249049612cc06f814a884304847af431b80ba072e1648d5c837f038c227861e81b7244412d893a80bb036c47989e3005226c402e828305620b6c4d085550106137c1568457040207f46418c3f006e39fa06dc05d00520ac416d81cb00ba0b6c158802901b6244448b88ff04aa04846518e1b1cb63b7a06dc05d0562108402e82db05060a1c0df82b10636358415880da863700a44f98083063630fc2b98e7f1946000c0188fa517e605840a98ced197a12b476144d38aba170a0dfc05d00520ac416d81bf039729fc54e825507a506fe02e82db005206fc4888907122e04f412a8f011dd506fe02e82830562152c16d8533037e28bc4fd8ee5039625cc0b58f5b0c6106fe06d8f6d197a04f40df84d28a6700a4299454b8052108412a8533944e3e2c4f9450b854a10cc060810087a729fc50c8bef024230fc2b98ca284730afc74140b784b62a6a02ec0b713c601740ffc5f91e2d01760ff80b7134a26ec4f1805d036e0b5c1e98f8512920af401489b103c639dc4ed8ef101b2190433c8f0d047107fe05b89a513c623cc21b802913620a9c4dd805d04ae27840db82d707a639dc778863f0c561b9475c8d4516f602fc0ff80c1010204fc4ea84d91d622c0c2df85c30606162c26441b785be0b341e940b7816e017416582df03ba06dc50c8bef127a265c6b08ae9089a2a7415f802914fe0a9412a81e30bfa2b942858d291ea603f421280bf07b216fc2e18d430a6614fe25485a88a1700a453f81210c6218dc31a8d410c52197c337810b031a080c0688527017e38ca0dbc0b705960b7c0ee8421036e358406d445781063b6424c40db9f06048406d8f8308ae020c24c85d51db106de01481b686370c6c210c02914c2245c4fd8ee509be048477c431b805209540dbc5f91ac22a020a4c0290292289a087c03f1bf502de05b8a9d005229fc12a81b705ae2a7452b82bd021e10820dbcf2314ae0c6c77540b7805202dc0db8a6113f628bc7728917054e152a0dbc0b700ba077c0db43498c6a19bc10141bf8baa05220dbc2df05760b340df834919e62d942ea8149027a142c7758cbd036e20f20a4c9ed02423bea05bc05d016e052416b8917086e00a453082a7145e25cc7ba856b0b46151429f8a93153639dc2df85c3152e162c749863f0c563b8c6a280bf1d620f6c18184c88b4728bc4b9809d005229841538c750c062a6c2298e771ad22a5c1ca8e931a1e18fc2938ec88ad7) (ReplayFast.packedGroup 6 0x396c010863883730acc2e58e6f0bba103c29d8e1b041235d461441298566189c13482cf004e048411886110e961d1c47482c7089a186c6d6812903e606e40a285c1094e130c0ed891d012e01ac1da8b8a8c371134163802705660c6c01087470e96189c2e582cf005218b40c68e5b0cb2198432d8d410c361b3c08580d10442024c492868d075e055c0b186398a5630a42f381c3048630da110c2b304d204a40f981450441184601381210566081c31382690b960b3c01480830c5a1364010818d1a9e19643308d411a7e2eb47ae834f103e1842316c2b30b96178473785dd0126103c70d85570a9a353c619851b09c230d44068fa884630acc3138269059e00a4290874b0e8e23a41188dad0bc204a40f98e5b1966179c65884a70b8108c6159831b0e8e1d2c3138269059e00a4118818d1cb619646168d410126184617d812903e6025c0dc81450a26076a290c5cb004e00a4041823109b2396c0108c2d1a9e024c1bd807902da07cc65a84670a423ea465842318bc217740498e1b185903f607e85fd14aa285c0b58e5681fb077c01485f901fa289c4f9891114fe0acc3138507058a0a9c1188a6081fb17e40ef80270b8e03f41598627040e0c0c139861104aa27ec48b8a2f03f225ca308c2b305be009c014862d0bc210f472d85df194614ec09086108c5b3e8404985c88c4f0acc30ac2c91d09184647f89fb14160f4e0f1807681fb009c2e38029127a286452b80f5054a05ac28382c501fa38e41e982691539183e15982068c1b161c1e083ea896b12d436f41ff8dde19942f4857503fd17be0b582a30c21176e13f81e312e6097c51745af8b5e2b1c2708a188b5f137476745a385722cd22aac83b0aaa162e15c82a089fb0e546f1449d892213ca03bc2a500ee142a224c0170022029202ec4e709da3aba013c49d1ac2009c158802900ba13c447989b1139a3c7c1528448836f078c27e405d80ba278430189e280bb017401382b104e606da02ec05d13c63e1429bc2690395017616e805c8a0b28fc16189808a0714dc1e181ee893b2794281849d004e0ae40ee82cb0a0a15e613982de8ae706ac2ee456b83da09222aec911010a29aa2aac473003a07ba2a5c015000e023a298c5fd14f914a629884308a072794479802913620a944a48f1f05f618fc3158eb9004e0ac4278849d8bf2278a224c0850a05100e29d8208869f0a942858ab8850b11247d54251857213c2103c43b1d0d07fe13f81e1050901de0608076806300c404741fb88b6145a0fac13b0379009e01389a082e72c1c0b6c43d03f503f604180f501f904a62c981f2804f23cc0fa8949004e0b1c78b402783ea07fc15989490f1200a44d8878d01060aa46b089e504a2273475c843509c20ebc31b8635094618a432f869f0cde025c04c809b0d1a063c0c6837106e6009c0b4827f02da04a41a78403093a081c0fe8172893b0304294849d13a9081e159809305520b2c103853b0bbe1774203843b13aa15044f085430d5a367413985c28a8709a4622425192920acc21e85df04a22eb44ea85591ac214144f24251856610f42ef853b0bc213640418d6113ca113401489b105520b2c31886370c6a3504375865f0cde0bec085818f012e05a413f8529040e09444dd8239045a276c2f4844f09fe1832128cd6113ca11346a0810b01a20bec04b82b30a0a178427584e5087a177c3c7878b0a9a07cc7bf8fa9028a0942294c0c113aa156428244c189b239ba24ec43b0bbd07d60ff81f513da255404e851111fe12742608a1a8a2300a44f988ff054a3e84502850396560ebc69d44c1859a0acc01489f3087a17842ef84eb098218fc315850b1416154c76844c185860274749810d142211047458ed0893b27b4161802913e60a9475f863f0c562cac2858a05141610f42fe8a170ab2116615985de83f713ac2ab85da83e710f42f085df09ca13ac6f740fd83e603f20fcc09d010605ac0fc862503f6148405741f583fe0acc0fa874b11d21d1c4838f0102d6097c49f82cd044e114c3118d690be23e5c2878509124a10f46be41f581060aa40ff82b3005207d44b58a27013a05ac12f8a81059a089c15386591ca5097e1618f5683eb07d44d241738bfa113416386311a82042c12f86c902e618dc30c86310dd617a4295849d066613020b9c5030bce05cc22c425f8cfe1854069825e89fb150410343fb895611da0fac1ff03ea0acc16684531ad217c427f850f0a120fec0fd82c30ed61db46be8425087a128c1d7898087f702743b5876d1afa10f421d898109c23e3a0fac16b01063ce40fa86250c7e0fec4cc809d1d263e5c0fd80af15ba2b2427f83a5076a0d4c25b8ab087f705ac79c81f50c7e020c15481ff05663afc1fd8f5d087617f42ef85591f290fee15986370cbe063c26c84e10bc226020fdc16b1c4207d6041862b03f20fec69440fd81060aa407a8d2901fa0fec0fd81f51bd606220f9c2a303e512ce7298ee7176910c621d856e8637136427085e112490c0e2188a2f05822962118c16b01060aa407a818f046219841fb8d3f1a510a9e26c84e10bc229aa0fcc2a901ea18ac32d861101fa07e40c442878a6a183a0f9c6310c6e1a0432f81f2850b092409d81ba83e709fc0f9818883ff072c4f1827304ce27842aa85f71e2d072e06f805d13c6072c3c7878b059207fc16d82850bf2))) (q (ReplayFast.packedGroup 6 0x2ee07a80f711d102a621d83d480d315847044037806e26644f28029150224fc15281b9056601a41288ac9075e2cac04286370c5219540578097013a29640ba81dd05960dd416f81d50a26094c139826702760534573800d000612fc0478e3702c901a601b802913ca06e415980fd127e266405480bb047601a205dc037127e00a40dc82b301fa02a41658a8113ca286c0908beb040e18b456a84d91db22eb2034c0291502279450d8121056603f45f5893f00d22b9c25f80bb012634f461540bb82420acc152843d0bc2177c26c853b031a196432e86611a82194c3378d3f02ca0814081813b03c209ec0f183f7153e042c13380d11b6901a616580291502279450d8121056624fc139852100d102a60148a8113ca286c090899914b2077c79c8b3f03f101a654089e51436048407e820719462b5407780c118f500de0148037017614042fe8a7f14fa0944014896b14d60ac42ae8069144e01de16581dd0af101a61638ebf013a0fd2033c2c10509017e04e8b8a806f02ec15885fd037213c4033803712762b141528b2b075e021431886371a821bac31480af012e265475e82c7089a042c0ba82cb06ea075406882df09fe099c2f4805f1aae15d41f88224806f0ac427880270052081c313827305be0aec1658077022a0a941a78269046e18c431b86350cc6186433780a91906172401b8ddf1ba1019e05d82b1037213c42fe81dd00ce24ec5628a55054a2cac16286311a823d82033c0bb03ba0ac40dc84f1004e081c139811500ce0c0c2ed8077054a0d3c11b86310c6e18d433186190cde01a4054c25502ba055c0b180a9145d01a62788207046e09a40344077804e241c48b8cbf11d101a601382a5069e01dc31a853b0cde177410181a302a6170c7168c3a80cf0ac427881dd040e0454139802705920684033815d02ae058c0348207022a0194152834f046e18c431b86351a82198c30c866f0152257c163844d052e042a08ac243069e09a431886371a8218a405983af0a0a28fc75f898080cf100410384f10b96009c0bf8029017e03b40ed81eb02ae019c1348069920e23a41628f0480cf009c10381eb02c6055c0ae806700d2171c11e80f5054a0d3c31886370c6a34fc6a086630c3219bc35080a90f861f1c51f8a4512be293421a83bd058e113408582fb01aa1a1c04c861306a2045414081f7079902a628382c5037606f413f80a9041204a429541eb848609a45e841a184e6077420082b10592081c27885cb004e171c0f5825f034208dc4928b21120e24b447489331dde08f41d7842f058a0ef407b844d1e0a190c323840502b618641b2852a847b24944838f0107ea3bba0d0c20709e2009c0d08c250156029c1348c8518b62c841ca8c8a83432ccc03285cb033a068463e815318fe08f4079425f804e0b240ee8029017e076c2a18269120e23a477782c51e0a097c31f815304f209fc336820284d30d3c04286310a0a28fc72a898083b700dc6d081da83d707ac6438243046f0d3c06082368487249448388e91e020ebc1628fae80ef0d3c03b82378c622914739898684630b1475f41eb81da2ffa0edc1a1006e07ac06741b9804e06e47dd40fd9c36396c2ee40bb805203f405d85311f760acc01381db00be078c12a85fd12763e8c50b82a502420c6c568843b1cde177c26c853b031a394410241db804e17f449d8fa3142e0a9409081db1e422b1431b84e11da9076e15285fd106620c415982cb087a178427284eb0bbe13640c686590cc2350469f8103175a0fdc56885630aa6099c0a28995058e0bec085809701a23ea44b341298a763d3205dc0fd004e00a42fc812913e6244453f82cb05660aa404185cb040e0a9c5388021175a18c431b86750c52197c30c818f031a05a413e827f0542076c53080bb14d61a341d7816102a614ac2f3815d046d02ee0148a61122227cc159820714e22eb43188d410b9610f42ef8e15017600a44b5823906a6374c53b41db859600a42fc8a7f0b960acc01389f3054e008448882a90106081c5388bad0c6e197c0c781690542063431487e10fc607b40ed815d016602b434683a5076a025c5358a6502da07cc7d4839083b709a401485f914fe27cc15982a712220aa4041820714e22eb431b865f031e09f40b4818d0c3218a43188d41004e00842e587e10fc6076c0688221012629ac34683af02c2054c2958c3b0bce090c62741db80520a6c4b5412981fa04a411881da86370a940608349175908c601385c705960acc103823111fe27ec50580f5054a078c12a82c10182142c03b86310c6e18d429d86810c52186433785dd0bbe05a410184d9080e102c21e8fa1140a14441d780970166058435684ff0a5508c615982cb0b96009c0148121054608c43a587470636245c01081e304aa0df46d6843d03e6177c29d82050cd619c46a0865f031605a41508e1511d208e449985910a590df612a81e305660c6c1518121059618b40c68e5b0cba19bc10282730a760df461642318546009c09082b3040e0b2c01480830c5a13640c6865d0cc219bc69f81031e5210940f182550bbe14ec10241db804e06e613980de825303f429b85cb004e00a41598627040e04a447f87a50f46282c4aa82a50182142c163844d0c6218dc31a8d410c521864337810b01a208847d08093140a0ebc059854302ba055c0b181b909b2) (q (ReplayFast.packedGroup 6 0x2e04464853b049e0ef42da8d070c2e0d84344412584122362091c02710fe236425f88a903be2244090860311b60acc07e81b9194d03be20784c10041035621d85630bbd027e01388dd115221fc431887501de094c12a825b1166236404f862703b5027e22682c7004e21fc38f871b1152027c0ee88910242035415982071192142c31886371a82197c08580d10442230c27080890319035601381ca813f0b2422682c7054a03d401387190e3a077c44f84010562141c46885f911b6081c12888c911860304219850b077a18c431a81f71a821bac350816f02e20bec08585e9013e03542c0857d079a0f2c2a38e7881df009c45488dd0246049445981e301de0b2c2fc88db05660b7c13981f881df009c459887f11ba227c1028507027a03bc46882731ed232f2092c123004e0b2413382df0566076a091c02711ba21d4431887f1152048c45981e3024a077444881210bf2236c0fc82b3054a081c46480c10692142a092c027115222cc46e82c710c60a9407a85c710fe227c2838e3902d217e446d81f90b96009c46e88b310fe227c45481e30a0e03bc468813d03be0ac44318273040e23247b480c119aa31fc5a786c31c460b5c1504123804e218c43f871f0e3622a446e812303ba224409085f911b60acc07e82670bfa236410388c9018231f407382211186024c0448c2c82470b24013887510c623740ef889f0562141c13385f911b607e444f844d058e0a9407a887f0e321c7420088d1040e2324060850b0c6218d431581f71a821bac33781ff02de05c417d810b0bd2080c04f80d50b0215f409281230d55089636d84a71b5d082630188da840b009c46e802703f317f446c41f7858a171c318862b03fe1a020edc8dd039717e446d41c983c617ba0cdc23f039104a61668e1281b731e463840b9877618ba05bc0150905016e12080b8806f381409c84910bb900c60788bfa804f00dc02d80270062037c15882cd05be09cc0dc80f104ce00a42e68d6108a63db42f88bfb016e2bec75e84bf19f502de00a811516de0a8403e8199000638142ee405b806e0b3405b805b01b600dc22985f30062037c15882cd05be099c0138d611eda03c405b812915f63af425f8cc50c063c8a094c027072a0e5c1a68129029701ac5fb4129955a180c557405b806e0b347098031006e0b3406f82b105be03c413380b7004e00dc1668d6108a63db42f98bfb095e132c4bc845f0b4e0c64094839500b61dfa06dc48b12f102de0188037059a037c1588578815b3c4c143813880630b740184015802a003c052405b97b20c8a018c03101be00dc02d819b033e00a416681cb1cde1774203843b092a369c2f8405b806e0b347098037059a037c01381cb03ba00c4014805b015a02dc2578ef6816f00dc1668f6d03720ac406d85f309fe07e40ed8255016d036e20384511ad6177a056c03701be077401382cd00b63db401882b1039606e42e980290b9a112422985f309fe12bc284814b081e07dc0fc80ad0bba13b40cb82a10aaa3592056c43b04a20d3c3188d5f012e009c014853b0bb206c40b4807d001e000c06780ad0da609541138a2e815b009c7b6802903d6036c05641f994c229f47268a2683ef241c48b8e4d1275036e1a780c10c62089c52240ad91d225ac4b983d3130d016e01b803101be0ac40e580290b32082402d845d09a239bc21885dc80b700dc06f81dd059a009c15881cb006209440dc859d00b608242f585cd0296103c6a780ad0bba136402e876d0e961f2440682c3013a3192056c037059a009c06f82b1039617342ce803103ba09440dc805b03ee08242f5814b0876109401481db01b617641028027005207e403280e9048e0a540d88081015a188c312862b02060d3c13c896b044e289a0a5ce6f029613640108d4e83b7076c75e84bf1a21082672e803683ef16742cc825105620b342248d5f08a617cc28481f7036213b402e85bb003202920fbc2951ede091a0a5cf2d1cde0cec579405b804e00a40a5800d0006015402d808f03ee07e4102cebd04b625ac04e8a2683f32c9c0b1853283ef07dc75e84bf188e029c60041f798c231cc0b08b2683d731fc644815518f9076e6338c6102aa31ca0d0c397072a0d12018c2dd0061051e229838f0be500c606f82b1006e0b3401485cd039606840ea8031033e064c09c8e6f0bba001c207854d03de0a82018c037059a384c06f82b1006e0b3401381cb03aa07740d08f6d005217342ba858500622bcc6a7814703d62cba0a3c0371cee00a40a38b2e806300dc2c280df0562009c0e581d5005206840ee825103b600c40f5c7e304aa1fd20edc0370b0a15d406f82b1059a009c0e581d504a239dc01481470061075627685570bb900c615882cd0b9a00c4597811b1a9e0cec0d841478eda1f8c3e487f510520b0c0a34031845e00c400c8b2e8343070401b41298996375c4bc40df806e0b3406f82b30052009c07e81a102520b7c078827303722fec6b08f6c83730b341598979090e12142ee414783c6051a0d0c037059a037c159812902cb099c16f4129825200da05cc0b9022904a66b081de822b14d40f74107857e051a06fc0270052037c1398115020e29fa08ac027006e0b3408a893d1432265c1528d6114ae10840b5809d044e196208ac02701be09cc6108273004e115c6c040ef8582160c14286f11c79) (ReplayFast.packedGroup 6 0x2df47068d7b1a6d120e5d5831b00a20114193841f082a122c75543a1894e0e8a18dc033053f0c9c03a4045864e1214247824d09062e3c20a82ed022e10342e8841f053e125c25a8bc306362d7c1938e0d1ada043c02283a1178101160f8821300890e860f8841b0a760e841088045808a2e0a247c483171a0ea4258851f1765120e2418333064e12161048b0089072eac126c1170916093218dc5d10b9e0bb418d412b805604aa23cc45500510fee28f8b76849b17442e782ed07f5024601c819d012106d623c824c8047008c0128b08822717442e68517036a044a23dc36b05f101162d6804488bf17442e5819f1f59112e5d5832f16010cb65808b95065a2e321dacb9506562e321d4c5d10b9e045c175849708ed0c5e24f84a116a90bee23d832b1b750a0616685f084bb09740a04201833a37fa088c4a5062d037e2db85b9090a044406f843104020a0446d860111c6163c6b088b7114639c46f04281840216dc2dc848b090a044406f843111b60a040ae82fb0c02238a17dc58f116e112c12a8efd11590a0646d860111c635842c788a3116e39c409e8c9c840316dc2dc84c509161214244811101be0bec1da806b0502163c2c682010862112c77e80271ac203b41ed83a904aa28cc54c89770586110c02f444b97c605445f68d611ce10ea611e8a7914c6110c22a86b51a8208e44b74201822201ac2db85b90916121424480df08622ffc6828d1719563bf407683a9190e0f241008a728503112c01384a90b6e16e422e84c509161214244811101be0bec035828117fe16e4262848b090a122406f84a90b6e117408882fb004e112c21882811dfa2a1c6898ceb1956146c0908d151b262882140c3b500d610c41408efd150e0954552859515c6110c4a2842d08aa1adc315850b08222b5c05f83da85032f8c60b828102a2146c5f68c19039a145a225c601004d0bee218844b041e0bec4fe8a670242328c12a8a8b0b1e2abc3008ab6889710c445e8575155e247c4bd8601156e163c2c68a8b15560afc06c82390c7e190c320862b0cce19e473d89fd03ba28e404e813d1dd90ec6161809d088e2e2a1d4c4890b6e03b41ed42fb855e0bec16f4325864a2f9c601815117e10c96192815d02ae3282192ccaf02a6334a0cdc3b1076e22ea06fc111090a122c2dc85b701be0c9465c8d13075205440f38ce3033633f2192c111090a122c2dc85b708be120c0ae815103ce112c0cd85d519fd066e2548055029a16541928489090a13146ea86e70dae2f5c69140df822216dc2428431091616e40cd84dd09be117c24181510896123c06f815d03cd123e10786070b5d120e2ea8cba88bf175468b444b8baa339206fc4a900aa05346f3858f03ba222c50485fb01bd066e0888485091616e42db84a900422ebc65c8d13075205440f38ce319fa01540a68de705b6066a1d4ccb902ba344a107c2b1199104460888607004e21fa0f3cc170baa306a088c5b7090a122424584c50b72079c08841fd8c0227aa088c43113a2271c2d583bb075232d46978d311a42342427081fd05e60444324820e83cf13142db84850862271c24489e30762112c4eb843907b60f5405f8419077e0e1c4ee8081088623dc0f3845781fe11363538454889710c44f18427138e0ec430089eb059a163c73b89bd13ba110c22a86b51a8208e44a644499ed61ada218c2b30bb910ae0f282631c110a9e21682a70843182443242a7885a109c42f860f054d10461528100826b04cc09a800308b605321fbc2651dd10f9e22583e683ab0ae40ea40a181423ec21fac50d1e7d0f8e0da8d1a858f0afc1638a34846f0a1411b8c0b066230521e9c0e30dc10e662228447129d0e461388f54817b031405e437d888a111c221899286cb10541cd435189260c3a1a7c445088e21ea19dc09d0c410c8e22783ec83ef10440fb431b897211da181cd6707d50bee146828304350b166ed83a28583105420f8398854f10ac2168866853710b425142979c1a06741c14285850a34941968d2a850f0a14605832b181d0a1619783331a3d0a066758bf702ba329205ec3c3017909ee5fa8157198109a606883ec84bf10b42148427124107e620381f8848716c412641e7885610b447b40bd83ce02f2120c42b085a10a44944005800a000c052423f856a3aea11ec42b085a109c497423b9e2a343211bcd271a5a0cbc6084221891e0c1a104c057006601d2103c0cb021508160198f0a82c30814104820702aa05845ee4209840a058c0ac8bdc840f2f840ad8c9a840b0814103815102ba2f72103ccd102a63002102ccad193e055c5f24203840632f4662816317d1080e1018bf902b22fca101c15b02ae33b20ffcd4f1d960a820fcc40b073107de20c83a283b73e4c2b441cb88860f8a0ddcc7117fe029c62241738a16371411c41718a9e15220b7c47308c215ba092c08909c23b646c7412396ba114c09184e51afd048e0f98173050617c204fc08909c212ca02ec09f1ac2114c2f985090a1e009c43f889f11520b342f885750be613fc431805d116609540f182bd027a38f433b867b0c56199c0dd816b11220ac443a81e30e3e1c6c083850b11a2232473b80d502490176013886301ea21fc38f871b11520b342f885751b12396446888d9097e096c09182b104ce21d4225812500ba09446be81b901aa177446184251a32))))) (q (q (q (ReplayFast.packedGroup 6 0x114c0244055810a2062029c3b70e51012e1998bda80930bb41788e96808f0bb417887691d2e1de2022c0e30da100fe22d846509ed00ae23f802a807313440fd84f28047008c0248b9c804b16441f54023807e00e408780230ac2084c5be83a9008a012c01f8217166e00e4087821316fa0ea424d80451ada0cfc19e833516022eac5ca802502c6011c1f9404b8b96173417e804b0b5a16cc5dd84a91755012e5568ab50bf62aca011c039021e00fc1098b7d042e173c14585cb0532383470781db067e0cf419a837906ee16ac5808bab172a2ebc0118163036900fe01c804b092e075c206841b07b200fc1c6404b8072012c01f84970719012e01c810f05160a6470440498072149c5d7806d16e100e601c804b049a2dac0258039049a01241d280550ba2107c20a85cd04862e6428e82fb1735012e0258baf00920e9402a825c80972eac2928049809200e45ca4049973a0124126804b00a6146c5df4053871e2e72025cb9d0a46012601c80491732117c5b54049849a01245de845f16e501261c7820107f500e602480550072012c1218b6c8097012401c8053173e2e8402585191745012e01c804900a62e7c0258311083e10540958b5702b6056457e80f116f1014e0248311058200e402483110ba2129c20f84150b9a145c1cd81d116d900e602480550622174420f84150b9a0bdc01c848b094e014c28b839b03a2149c5ba403985ee044c024805500722dcc12e8bbd08fe01141028b5f05ea02441248b1a80730bdc01c82050092015412e804b0622107c20a852516c2056c5828211073500e6024805504ba0bdc0898311008a0a74357803909021a3c34a86cd0a4a2d8201cc6af161e2d2c01c804b00920c440ad814115f10926348802a8227012402a85d10b9609245c7848b022609245c7804917120c442e8841f082a173428e8b9316d20bee25382f98a2e07441cd42f78622012416042f586220a7620f8364849301245c4805516d2090c2928b90848717442e58491033e13ea108c03302830144751411389e62e42025c049009601542e885cb022612745c841138092012c5c481130a4a2e3a095c6af0735044e024804b1712011428e8b9316d2129c102811316a5012e024805505ca01142e885cf0b96173408b804b005a084423f812b0916090c1b389c113a21e143c089d305f211dc347849b0986129c25489cf0a3a136c5e385770c1504ae108804b017e012402a840d0b96106c0a0849507ba09242928ba5079204aa124cb9f17820d9c1e489ca8283084423f804b005a012402a82e5008a17442e785cb0b9a045c1248b9f06ce27443c2878113a60be426d84770d1e147424d86bd177e182c6cc84af16be2f0c2bf814084930844292849f042211fc024805505ca01142e885cf0b96173408b82491bee2c5428c836b00562e8c4e887850f02274c3478d5909b611dc362860b095e0bec2bb8ba6849301245b64211809201542e885cb042212745d042118092015410884950ba2172c2798bae8423012c05f8eff00920c44022821109760d144e183c91771084602580bf1dfe012402a8311008a092414e83c913860d14108825d8ba2172c24e424986d2272c47883c901822f1412e8bc1135e3a3c124404b881a106c59b821707aa012a14ecbc500862c7a025c04b048701245ce412b93ae13744e5402b805611ea025cb37009201542e885cb02560d9c1b4804b091613cc108c48b163a37dc5ba404b86d20d9c10b8045009608444e182f505ee03b41218b13163e2c6c57785b1008e0ca417d4243842e010c5c28bbd178a090c582421180920c441a2404b842e012418880450b96075c108849100962f1212ec311058109265c387850ba2173c1498299022e122c23b84ad095209245b18bc9045626e2095c04900aa172c4e885cd13a61e1402289c1062217442e78117068a122c23b84c30bee273a025c3450095030e6aa84548097271c4e18545135901260258bab01862ecc1ca80490d2e3564095852304022dd2095c0450ba2172c021849108be13cc1ae8b0f02562da2024c045062a012459642058ba217340e681a68403117c5d741d7807a382a061c04b175614645d7845f16e1012e5b8845f00962ebc24586db0a362eca025c04b08be030c24585d10b9e045c261847703ae172c2e6881910aa13745d741d78b9617e4300883a8187080412e80c300960eea061c48b0bae011414e82930b9617342658d7703ae0c5c10280650b9a141c57b8b4b04d6030a18bc9c90a0e268a12ec48b0bae2eca102ca3b0bf228e2100cb0109160c4420f84150686175c10283a280a717442e584f28097107c206845f04020e1a022c04b008a0c9c0298e0d0659015620f840d0702010c1bf405380aa014c01e80cd02cd015602983270996012c0228055021e0cb202ac40d08362ea2029c053009601142258b9680a7012c0228b01065e2e52025c0450066012c0b3810f00a60ed45cb4053808a012c087803302ce014c1958baa80a70ed45c7404b8636014420a8013008a174420f85cf022e09740258b9709160e8423b404b8636014c0228b3900aa2d540288b2903e20a4c14c8317090a094c0ac8229048e21f44a3809d097a012a12ec31b03e20a4c02980550b96173414c8483090a094c1238b5b167608a40ac825d137a17dc4df4485808a0c9c206841b076a) (q (ReplayFast.packedGroup 6 0x103c2f88d4f04b901ee15b855b00f50a1e15c85a303aa356c27381ee83f312bc6ad84d103f108fe26884b103dd081e223820708a90006000823e83ff00040ff40d580020352091c001024505c6000817083e700040f94285800215420e2c001038909d60008b2e84d300044ba42238002088a051c001014509860008eae84bb0004583425380023a22126c0011ce9091e0008e628427000462f40c78002031a108c0011cf908060008d9e83f300046be41ef800211da00fc001003d06361328d6e8163008c5a58b4102a62be202ac2cd07d1014e06f84c8809b04840c640498a5e15aa00cc2631c05004e350869c800302c402481f9002607740004013840207e400980190c021f6200cc20103f2004c1008019009a18043bc404d84020edc02482c3013a04343218629015e014c026860104a2015203cc2c900f1002e166800a82830b2c0ee84cc800301241588615000211a416581751d890136300804d0ea901e61308e0680930804024820100f20e940a0860f03de091c00986010f6a1de43aa8447089a34a20f7c01303dd04ae359812b02a23dc20a0c201002605020fcc201009301240008e5c80931824024407980020bac0fc82ed00f237c20fcc46f08c213dc00082ed03f20804029c053028107e60fc8e6e83af0b740b0412b997a055467640b586be1a1a04fc1211855014e00986070c122122026c01300990126300884e808f0aa404f4019888a111c3bc400b85660b7a000c2010016006405880b50002011c00983b70eaa014c40c808f010a3152023c2eb00920bb41a2846908c2131a000c2010002004c023804d8c121d3a023c0b10402000400980b500920ee402380850a2a08441d286090ee2013422382c301cb18cc08640478c122042000c3a5016a01241c983b90282172c10080b50c12213c3cb80ef1a961d5440c8047000102d6300820081630804300872d0402004c304872280930804095880500260122054c1dd03ad014e17782eb028210f412880790701013610082110c121dc404e87228093080409586091005007615782128027004c029804704e602a412386fb009a02a438a84550d6e1ae431586190a1609342ad870c8027014c02380a9048e0edc00986b908a9004e1db8053008e09cc05482470c3209342ad80130eca1cc40f5875e8027002c02980a9003a09cc1db8619049a156c0678629016a09cc024801d002607046b080e501e60194058809d0f761efc39c81730f7107ae226850a816b09cc166805305660b7c054804908c20074009800b103a1d143c387690e2e0edc05a80cf0fbe04e428580c10c6e186412684531cba070414086b10fe216dc12a81ea849b0acc2e184310bbe12ec26c84071e8e14aa05ac2b308de1184727855b16fe10f47a484d9101213dc3f8808503ba0afc7c887c080a7094c13982cd009202d441784430ea210b4029872908aa1ad435b8d410c56093473d82af0f5e1dd416f8e9303ba1f4a129c0b5009220bc3a8842d05d60bc4411806d0fd2094c6b180bf0eea10443188d41047207043ff4253816a205412986311a8202d4024882f03821ffc11c877484a70a945958728849b1d4428587e8849303646f64247885a109c3a0419b8756066a121c32f1811087634f86b88197032c22a421384de0b7a02fc2c300bd084630487cc840b142c0fdc6a3079906de0858dc50a1506d61668e7682df10f4727414f856e0872083c1e304ae15ec083414d83ca098407fc2c9048d02d6303820080db1584740404d85da004c1778019074a114c6b08d90808f110422284470886011a016c2d107ed000621d843d084a0bb400582eb0032023c036881f0e2a021422a8c5118a61ad435b8d410c5603fc595802d04ea0a9437b82e10eca042c086804d016a0264000406d884a0534036808501121c7c391870508aa1adc336814f04a609b4133870d0e220a9406081b6829f1adc31586b50d4a350420382ed05e21bf4285870d029e1c4415f83e7021609a438b414f8dfa103c206846900260b240f286bb0e1238441618f65048d01b6005843d0032023c21d8425003a0bac628806d18b20f2461380cf089210940a7406d80da0bac005843d0032023c6288b1901ea10ec212816f0bb2315c1b086870d6a053e23c84550e3d01b6175800b087a00640478c51084a0ef41e38c2700da115c414406d880e01b20a6c00b087a0064047843b003a0bac0a6814f18a20f1c1e28c27036a31620a7c3bd010a1c7c38b804903dd05360fd8085029a0bac38f84690026180439681c11ac21c44384814f0e0204f466c414d810a0224382871f084a0dac1b18205029a07be300872c829b1c7c21d82b3084a103c206840708d20074009800b08e60b342f98e5909fe053438087110422033c0f78c81054204f40ba87088423156c13785c308aa12ec35c86190a55081638f80f501820f2438684550ab61ad45db868683f707ec100c0270e3d07ee212845505d6002c21e8019011e314458c80f5084a1ad435b86870c560d8462b85d918b20f2407f41db8ae2170a0ebc2cb1b2904ae0058013053e0c9c234846105da0bac09584c9050906d62ad80ce81531564054412b864e11a423082ed05d604aa0a0c1411f0220ea0a0c6010c0e2152054c2eb05e202a2095c28709923052089c2b3012310f42ef406d85da0bc407383ec8093) (ReplayFast.packedGroup 6 0x6d44164331888e1b7417041298e9204a43a183350e9206d419841298e5e1d2409483358c021d4a094c74908860bb439f81290b1e0cc2199c7270bf61caa13ac43b04e90cc6304874c862f1824426426588a609d20a7c265029d0c16013871c80270b8c17482e7085e0dbc00983ca85ef0b8c1738085086a0dba063c3531bfa0efc07d80f9018e03841908e3e818f031c00b830507ad08162a0820485df167c1f842ed85d20b9406c83e50d52191c11c42eb855e366a14fc02911b5061e04281870675053e0f2814e850f1114223898c845f0b34159843d045d07ce0f98ab10c0e2ada142c28517fe054c655428582a2055c5f141f38c0217e4557418389a2060a004c00903e508be004822e84eb0024177426980120bda130c009062d0976004829e847f002411f41a580120692127c00905d907e600481f8849b002414340d580120352091c009024505c60048170848f002414241c580120712118c00904e9088e00482688427002411140a38012028a108c00904c107be004825c839f002412641c98012091a08cc0090425031e00480c6822f0024108401f8012093a00dc00903dd005e00f80098012073c08c8117194a330c0a9815117ee03c46754009802e002437f4017839e006c1588b6f002e072203dc27100f5073e17581cf04620cc20e7c2310232045c16e82d705b6005c17584171ad20ccc5798ea5039e3a9a199c6070f210cc6303860110a10cbe30380268463002437f82db0b9608c201ece19007a0f6a012c3bf089e0c7c01243039aae0c0a0f9c2b303e50cb621e85e2849701441c441ed8b1207b4125432b886603041e6432981be134a0dfc595037d0a1613282848333008c0cc40a5857e0292025c33100950bee13582fa86370ac454742d189d20d5215ec2bd1dd90936167824c850b0b3c1424297833e0a5a034c27100d1088e1688222862f114417685f0862b182447a43118c12220217ec60113b10be630089e885ef1144177c2b3059a08ba16cc3bf03f50a2e06881fa845f0bbc2f9411d8d26046e2ba8128811b0e4470c806c802f046c08e85cd059a0a82008c5cb0b1500262e580090022005c15c808d1a9e0c5417581dd04a203bc32583b70f061d5c399822b810a08a2046c2d7045e08aa00bc009002e02342e582b304560b5c1758d4f01de0a2c3008d610f290a2e0ef822a8507111c1fc4233854a2caa118c2d701de353a018c031025508ae08d8117056606a400d422985c2061e04e863281ff09ac20040cf877a0812052c0d91c69006e07f801b030e0a0c08e811704de086c10c80e70ab602941668119019e16dc09581c98f2a0a2c3c84187814a006c07f82c9059a0a0c2358475023a045c2d2818704da3dda0c3c11904da033e06781870456324a0c3c233045232f2067ccf504523252052c01b01fe0b24166880103e20a0c05285ab04de0be43fd85fb0fe5029616482cd0622200200dc01b01fe0b342fc8607107d006e07f801b05961d6c3ac875d05921d840528756803703fc16582c9059a006c3f587b110021f543ca80a58232045c09e81211931006e07f82cb0022005c05280f705920aec00d80cf05b20c440c382310e4217fc38d418783c6171c31f85ef030d033e00d80ff0596004400b80a50592002404682d9019e1e7438781c90e790b660048017011a1e6c385873b0393027460f40cf8b8e03dc07f82bb03c6033c31f82310e4a1c0c30782f70e25033e07f82c9057607242f7860f05b1006e07f82cb002e002400d87990f9e1edc38383170c1e1ef40678737011a020c17e431785961f2c2ff87c483931fec3d581c90fcd0c463fb85ff0fe50bde0f180f70546171c0b585ef0d0218fc31882310a161be216cc0ff05960b343d8879b0eb21e643cf87350a1618c46a082310e05061e3d385ff0f4503fe0c380ff0b9a0bdc16c88310bee20fa17bc0ff030e172c2e68851108a17fc41b42d98c0a17ec425418784e6061a145c5fb0f15061e07f828b05bd03fe08d811d01fe0acc18840ff81fe046c08e82d9062103fe18b818701fe046408b831b0256136417b832906820d0c1c184df09c2204a194c009002201d218dc32901fd0bde00480170119061e07f82f705b20c5c00480170652061c046832a830f046408b818706350cae08c811718722f340a98c2a8653137c3c842f78236047418840ff96de353c17b82af0dfe0b643858329022e1c0c074812101fe1c3c12a8caa86531bfc16c8117023211c423184f506490c6e5ef8ca302ae326217bcb6f05ee353a18bc7ab0c0e1e8a17bc47108c613d40048017011a046408b8c411952331c16c8cef02a20bda18ac11b023a0ac4188cb6f05410b161c582c481ff046408e80fe845f002400b808d04a208ba17ec0c118450bee07183de85f3047408b87f71cc21f6a17bc77b01061cca17ac40b09ad05062b38e00811f021c0428902801b355c0a04003801a000c04742f1889e0c6436c42ef83f217c2176c59b0b2e07ba170c447067508b60418f871cf507ee18c8322820307ec08042058866030410241a58a1e14240f74199833206941504229845a08a4665422b992a08ac64741cf894e11c40e784631bf200246f9811b0022047417082db0542173420a841f05f10bae013871a85c33a6c6e342c188a6361a0e7c1cf059a145a14fc07300e2007a14ec5df080e))) (q (ReplayFast.packedGroup 6 0x16547b485910b86113c0da82b100660efc2b081710ba205e406383bb033606b417a819f033a35b410b82d71d9a0f5c20780ac80670b742e085951ed206d411e823f03b614f418086bf0b8216441c680330b2a3da4104815182a232740ac8cb682a3057c0a88ce084131afc2e08591071a00cc2ca8f69041232ac0aa8d10841333442918cd28067064c0ce82091c1a00cc78d8357066f038419141db847a170c15881db06030edc1e683050c0e26a211fc2dd0b8216547b481b50776066c11f853d035a03a4327820905eb32d417a815f02a2337a17acd0b02aa333211fc5c3056206b40edc16115ea008c0c9849505ae076c106c20d0541016e18c860d00b607f6261824d046210242ee85b7078d016e0ea85c10b8616542c883670ab63c4c1e0805b03f500ee25b8f3500720c3c707803b036106b630381fc811707542e086bf0b220d9c118824d02f20bd203ac03b060206b2006c3970019015e22780c71bb215b46d886c300ae0cdc11f808b00e903e607c863c835b38ac0d641118d8e04420edc6bf03b50f663038aa487ab0a145f643d38c0e180456b43cf892a0d9a0d7c1ed035e060c27943c78b7e170424383c6879b18044a740599b56016419083f087970d9c2e043c7889e17041f58dc1063e1322024c595009107b60d78491035101262df85c1090e15c423380491dba07b2056c3811b6202b428b43c58836140c15043c18782140c789801a822b0d9c08a8f12876b10b40f54141887605021d4c23116fd0e8e06f85c28743082409543938c02261217fc12f0abe131417f408b81160e0a1bcc2b908120f042ef83791ab50e4630088ce847703e4211402f996a310c11d802f1a050e3627784e90035090e1e086d08097304c02582431a390e0628b803907010806100807e8717130c262801a87130c7c2c883f0870f161c118438182f206c21b7c1f706450066071801881c303841b7437989da15ba1b8c31907a501567238e7100a90dbe06e801686db181c30488de867f182443b43358c0e18244cd43338c02181c4cf42e38c02181c471416585920592110c221067e3584110813304a203d419982e3069218242238ac1030e293a199c6091269088609982b300ee03d4099836d05da0df4110825105c60cd40c3833286db04cc1b1c1d506c50da6132833e86c70b3408c43498c12263a19fc6090c022b8219ac6011585029e61e80a718d10cce3008a52866318245274317839216fa179c1d503dd087621482f308aa08741b842e7810e13840c7423189da139c00d413385ce2b6c11882e715b603d40998d61076e284c5288317053624da18bc09d13210c1e152810284570eb4115413385ce2b6c1588307059607742bc8132860f0b9c56d80f5126e10b41db8a5113220c1622380cb05c10bde0ee826d19b50bb63008938857b04f40de82bd09fe15d475b42e99b8a39ea173c32f01e90b961728087010a23f2172ca030106248a171c3b7157d09e630089de844f188c31282270c5609e4595406f8b9e35c2009c01300dd07d60fa814c822f077408b42c18c022852118c60115c5088630089928397181c57141338c122b7a07ac8d10442072c46b82cd0266235407a81d50233114c08c40f5911e234407a82218c12234a07ac1cb11ae03d443081cb11ae04cc46a804702462302108cd8f0182078c09082550691072e30088d08267181c46841198be21614118411784de336a07acd61113900f60998e1b00790356159857881870ae412883070442124c2ee4013822e0b340e581190582004c06183050ede111c0d2846708da03541308821105603d417684590ff208446df41298a12098208cce5d022f046406183170609035615980d48027117422d80c305820acc06a81cb1042004c21880f5822e0cfc3f2401388ba0b0422d82b301aa030c0e5882101ea04a4276849109d612343d4880f0112004c05f80c10fca09b410f42c185820c1207ac30501ea0b0630480c3060a181c42340f581860c1415981cb075603d440741cb8c120c1207ac43d09d6356a061c0c305820b8c42985c502520c1421680f505d20b9c139872b05ca1ecc24c81cb0c610b960948305085a03d417482e706361ddc19887d685c70b0418280c302520ba417385fb0d0a0b8c31f863b04e60ccc73d87ad06361dcc17087d08397072c34342c1818604a4182842d0566183c16086370c6a18ec34f86a105c620941728817087a393c2ef87ed0a760d8a172c129060a0eac17b872a85c704a4182842d01ea0ba417385c7088a1012160c60f01860c14160860110490b060618129060a10b417182e70a1604643f68b7f1c9e136421e881707560db434d86b702520c1421684550397111c3bb41198c020c12061c1b5060a181c09482cd01860cd4307881b06d2393c5bf826f0ab635e4203843d0232124440381d5043e0eac3d080bf0112004a061c3050c0e030a08dc273059a114c1608231065217c2061c36f060a030c1d5811b0ee60bb40e087fc82370704091876305da1fba061c36f023604a4182842d05d20b9406181ca86df0c142218447036a1d9a1b5c5910b7d0da640d87dd067f0c14094850b018218d4350833e86cf16442c3801a86cb0d4c6c5436382520b8c17480c1079d031e21c80c686c30c641a983b904890d7e1dc8eb286ab0c84191433f85c60ba421383ca866b) (q (ReplayFast.packedGroup 6 0xd1418780e905b1012e0078003072e0e54029804b001e000c00a82b102ca074c1cb83950336012403680ac8097003c0018015000a0e5c1ca844f05620b3416f80eb00a609b41918e3f09960de418482370c120092022c4d1094e145a017c07d1b5606a2012c607156500560018397072a003c1588005002a009429e80511b2e36ac01786db1a922d22017c44f068a00bc6d886c3061e0efc16c804507d500be22782cd0be2038c02c4025800600143578397072a003c15880530336132c16e802f1b620c2c025802505ea2bd40f982d70046067c0c98139007308342ee402f85ba003c0018395072e014c265819b000a1abc22782b102fe362402c8da301ba13b413a80c30b4200dc0258075136e27144d68257005d000e001800f1a920894158844f059a17c469a85dd01b9000e158800302ca00e2024c0eb07e2090c19140399ed200e4001800f0d861b44024806f071e3aa2037c00f015a03a4078864f1f6e0e82024c00f00721b0c3688db100062dbc7b4844f056202b4101826d05aa03ac1f883ef063e0f0201cc44f0006003c15882cd05be03ac078826d00920e3c1dd83231c7e0d2c1bc803880930b340078049033633da02cc2cd0251007e164806e8007003c15880a71b621b0c36d801f033a068c00186b101ba02b46ad85dd081210ec2b7826d02c2055403a401f814e1b0c6d8801f001e0ac41ad8059033e03746ad85dd081210ec2b780bd025a005c070832103f602e202cc00f014e36c436d86c3003e0ac40d88253015a0b740b0807501d201640fd40a7889e007c00782cd0be2142412780a70a96038e06e8d89059a173415882690b42103c6d440a78562038c098812f006e029a071c2b1036213b4053c00f01b9007e00782b102f2065c227801f0a2e0c7c25780dd1ab610241f5401f851e05e40538193032e06540bb800f04c2143c00f85a101b9007e227801f0be1037619a86090c0e250452d822b1595007e00782dd003e037403a81fb00b2057a03ac3bb033601d206ec0e902bd007e227800f05620edc03882750bba0de400f804103f60eec09b80650c12252c1d889a68083039c074804101c102b630482f88157181c52d40a79ed236240d3408b8c12181c3008aea80eb132c17a40718c12181c4f3406380c23da407182ee80b301c403984190786080412e4053869a0d1c24486da80930c64227834d1e6a2bc46e540399c1e01d433e8da4804b27142fe89c880370c74031400f856201dc158801b04e60b7c147802504a2113c01c800f0632130c30683a9046215ca007c3bb001d00e6012801b056209cc16f828f0b82170c35f8591006b156c11881aa805700ac09540258562006c13982df05260a3c146844f00a60c6401a83bf004a031c0348dc1065200cc02481af03060524107403580a60ac400d82730c2a06d47b4803500720d0c0d68bf719d6055c661403984e60ac400d8058806b0ac400d861504e6014c7b4844f0632183416f828f036a00d4178803909860e3403c81ad076e01b613d8ce8807317041a6859100e20e344204035889e0c643068035098a0e2c5a383591a663cd41cd803900e2210201ac0350b85014e00d8273036a01b402985bf090e13241c480e9035a052c0f9406d8562016630a8f69036a06b4027cceb19f6056466140499abe0014721403b8bba0e1c2df401b80360944158844f00760eec18c860d04e607f400d825100760eec139844f0562022c2e081f9081e0b5c02d4035868a00d41a6403b80360b74003c44f05620b5c07f8007001e016c261840f0499003e02980ac800f113c0ea85cb011617042e181f906ce156c2078179022a016c003800f01ba03e413b403386ce05c42df402b8b820f3c2e1401b80660b7400d83bf078e34d402981fb00560cf407383da805706d401982dd00360efc1e38d3500a63d140d6831901be0d9c1ac85951ed2009422782b1096e0e6c0028da30702059c036824b00b20edc608401b80660b7422781b502fe0f840a8832706321314261860d00360124267802b06ba0ee4178838d00f200ec69a81ad02be067402c8c1b03ce303c60b8bed08fa138c02783130d2a1b2a02cc05902ae33740558c3c80b334240558c4480770bc41e3805908123a32015c03302a206d41e9802b06860d0401d8d35014e0684076811083430edc698411187920edc64640a7876e348201dc02b02a203a4209402b836a06b40198151098a113c18c860d0986006c1ac817905ba012419382b107c200ec19e815f033e067476683950376029c5e88c0b181e305c5f681110055029e0ab80a682bf057c1ea815d02ae32720afc285199d054611e803305ba113c0da830100a616fc1e380ad090e102420d841d0776175c2648389095a0b14002853d00b20c3478d819f03e601ac1ea40538b22014a056c5bf078e121c20c84c9063e129c1224079868201446d5838280933da476e8595059201e4024403380660c6422780ad05ba170c2e0859102e20d642e88e3f0b2a3da40da81ad01d20d2c57a83d0815b00cc18c82dd0b8216547b485910d7e02b40a8836107720bc41c6834d00a236ac27e840902ab03a40fd4151863217042c886bf0b86113c21f81510046067c0c9819d092a383c00d834b06b23b3411d81a106b609720a8c1511a2232ac0aa8cce806b00d41a840ad836a06b2019c2dd0b82) (ReplayFast.packedGroup 6 0x3c40b58165028105ae30088c682cb111c19d863f0c5639ec3008a088283180449540f182b2000c0da817b028203c43188d4105c2182446240f18c1203c20acc003088e05fc0ac82e3067601ac31f862b1cf602ae30380aa82b30abc0af816502de17840b5815900c505fe228822f02f706d400182c3088e0db402b8e65067602740b58e5e80db01b40da817b072501b6036803708a208bc19a417b82de04be0da8332821f18044ad40a787660c12025c04b021e2894053895d088e181c3008a2b145a183c0bf8897076e115435a8d4104720704511410f814e012c0da86011459029e02586091451012e053810f03061804097842d02f6259452f8b7f02de075406b84e71486294c0988005114a28d406c804a8307174c03f40f9875603e20bdc12f04e201fc5bf8e4f0ab605bc01f8407081636dc0bd8601114905ee1db817b012e0e7c1dd83390b8505ee2168601094627c2097c6011219043e30380a7025e00d4138810f02f6258c48588a3076e0afc06c842d040d05e606c8206825f029c16681df0039043e2ad8e4f01c22dfc0ea8407051a139c09781ef0b7a129c2f640dd874e0872053c0a70072111c087807d015210b43048a4f11420edc22a86b50d6e3504315823902f20374518410f888e05040bf807d015211441178003021e0eac22a86b70c56363c30489ee82ff10b4213890482f707045194179921239ec4f741778d4e39ea0bac6090c0e2a0a02dc60100b505c6300891482cf18244a04045812e170c022833882cb10f4727804882bf10f41288e4f00dd056e1d9845482b313640174069856a01a20abc42d0852249a0aac16b005d01a6138856100d210ac2e185bf03d214fa0a8c55f0745053e0f1813d0472036411a4103809a3b9c081414b8296053c0ac816317e1053e67381571839052e68c8c0302b6334a09cc40f082e04e41484149855239aa080c43303ca37a410d80bf0a7604020a3c5df1ab61234109413983f217c209bcd5703ee113c181836e8263156c1358316818b15d40688dec802f0314064801681af035c2ad827106d60ea2097c40909ce08c42ec82f30a7104b629d80ce82570ef410241299dce0132033c067047104560448f7d1b1d044604e8085044e2d62087c609148103fe3048ac081f30edc44d40f1918a2aec5038bad124d03be300886880c7180403140eb9ac200e2074c6010395019e32286f500cd038e42f8d8f1119038615a85cd0ab62dfc0ea84e7053903762d0821281b705ec05c40cb8ab6053a036c609130500de0368036818f18041ec406b8c0201aa037c60100dd030e300889481730b3c6cd40b18c0223ba055c601128901b62f285ff00d902a63048908814f18244b0408f8d4e00aa03fc6010c0e297a03ec6090c02297203cc60914d901d6304895680df182450f406b865e2882032c04712b5018e304894280bf1824551405b8c122a1202cc607159d015e3038609143901561d383b480a30904307825e800b0eb4002404f811e21a4044889480770b24175403580060882017c2a9045900ae2168454804b0adc2b285dc801b12fc1f1400788521894314869b0d720dcc1ff845480070ac400181dd05960b7c17b816501d60b2c0ee817505622dbc1e282cb03ba05d41aa8323001a3e92001c02b00060124001802b004a001a015c1b50006001c228802e800f000c003806300aa0122003c05700060124227805700060ac413982e3009e03bc003831900b6183414782d7006a1194261802a806b00d401d40078006015c171825104e601441dd800680af0b342288d6900b217c42cb84af036a000c158836d04a208c42d083790bba124c24a8d350622015c18c8ee103f5015e03a82dd0061015607f8f6880a70b0c452405183360eec67b404f8c022212024c6090c022382017c27506d9009630782e2801f180443d40058756231a001c00303ba2dbc18d82cb02ea0ac400282f702ca03ac1e2800d064500160018d610636077400782b106ea02a40b28d570091000e02b805300a2003c001825100e2001401282b106c20ee4357802f108201540ec826d009d014e0078003000a0d841dc831900a500160018353089e015c29e8097004a094400782b1099601c401c8165066a001473682c30162080c5fd80c705aa09b4075810f047a390403788411ad20d541ca840906fd015e00182f100d60194012800304a2003c01c8335088e027402f8b25074a015a035c0250006094400782b100e200e42658165066a3da404e8afa80af0ac407882df059a015a012c02500060944007836107720c6401c8053066a019422383b700bd01566a48078804b000c128800f004a06b40f9833500720ecc03583b0804b113c00784cb000609442e682cd1b1235a402a80c700e2009429e8395052e075a012c00f0006094419a8039013a111c0388d8900aa132c16e807d00ca017c06d83b3004901f622785cd018e0b346b480591b120d4c1588af502c2064c0ce812f052e04c403f83c5028e0cda037c1f3066a0ecc22380cb0219000e0018e65001e18241db806d088e180452e8acd030e250a036c6011339012e18282c7040d00e630480aa802b172c158819f0326005473785dd054204c40968528806f18244ce40158b96067c0c98039006d000e001800f05620e541cb8015000a012c29e80511b2e36ac42081ed1a92)))) (q (q (ReplayFast.packedGroup 6 0x44024801f0566003c077860f0066142c3188d4104e600242f0843d0bbe14ec06780f502ee16442e08ead09560bec1f880d10292061415f88b8800b004400f8049001e03bc30780330a1618ac35b86350d4218c406082a701ee0d3c02a803d02d6014c01a8039011e171c00240538022030a01ec01101de007c024800f0c1e00cc01e80d100a50156008801f0092003c3078033007a0344029816b0c0203ec4524053803e0044024860f00660acc004843d0bbe14ec067838901e900f628586311a8205240c28052806700441c8401f802202ac15282e3011609cc199844700fe0c6c0358e7b0c623504040805909f2024c00f80c704720afc099810b089e03441fa838900660f4c10881ac806700cc194861e803f0044171808100b20eb4045827300fe0c6c0358333088e007c1e98055016a07cc1b88132803f0044045827300fe0b8c18d806b010213e41fa8059075a39ec31586b70c6e18a4041842d03e206fc07480a903e606b401e8121013e2c2c0598115185a0b6c0b18169003e0e2c618408180220b8c045827300fe0c6c0358e7b0c6e18a43188d4101060ccc2238081018e08e415f8133021a025c17881f3076606440d6408180220b8c045827300fe0c6c0358e7b0c561adc199844701020f4c0c181f306e203a41db80b481030044171808b04e60c6c0358e7b0c561adc31b865f010610b40df80e9015207cc07f84d9009a06b203fc0110666111c21682e300fe0cec31f8d410c561ad41198e7b060e142c02c806b01020f4c01a80a906ca07ca05ac443017102be1198e7b036502a6221815a811f0ef405a845480eb09ac0e485c0806302bc71281088023004403a836300ea0044158817b03ba00d4018808f01520cbc0ce890a815300440ee8035088600c41db832f0152046c1da898a81530edc21680390236275c54a814f1491023e0e0801080eb358400880750566077c0bd40759ac200c419783b7002206d40998443038201d447680b912b101d61db811b047a114c140857500ea242c161819a80eb00e452480cb141900c60088031056206d407a817b03ba0d8c303801110f2228c441814f038222da018cd61006100e622181ea8063181c00881b501ea00c430781c10072215c436887310d6011c06788710a76044a01cc60f036a03d401c885f10b221741de82c301b2047201cc039111a05cc4444039807208e40b9863f0c56048c07140399132011c09188b0806306d407a887910ce070408d88b702e62332008cd6100ea00d4221803904a2023c05482cd00ea3db401c81b904a200d422180030272037c07584531cba143c2f885a70a5e14d421880110332065c01840df8c12072c45a814f110102a603a80a904ce0c6a054c075006a110c01c82510152023e19f81a3076e18240478982815300e403a803504a2037c30481570426061c27684310a7602a422180cf148e05fc55d40eb8c120c544d3817f139d02a61db83050151037e03a8035007210843048213030e13b4465812d086101d66b08075034601d407580390c120edc054822904ca10f406f4159876e0c1203acd6101d600e40db8265081210ec21e815900ea18244b0898901f6260a0acc42d088e056430480df060e18c46a082e11462291c52082bf00aa05241458a36836f3624075803904ca10ec21e815900ea0edc05c8443069105660ac82e5076e08a41984159888e06dc0dd83b7011f023c11940eb884200e41328d61087a18244508893008e231201cc36d066a111c6b0803905c205641b683b71a821ad4015405780ae03ac1b681d185c2027416186430cce1a646dc41b7867637140db41cb9132041c45041bb948204ac51e41b7854a2cac06581b38a1628020d8c60912d9017e300805e835f180447c41ab8c0229ea081c2a50112138408141a98c0e180454341a78c12244a0d1c60911d5068630389b2833f181c4b7419d91ee23b40a78918804b098c0f282b7004a15947cd414f84aa0b0c0a7419b925e092448c41958c0226aa0c9c6011369061e15c81478876051a00bc263002d060e213815a822b0aa408a400586ba00120bfc3af030d04e6144813880db07c4036417b859a15e20bbc2b3001205b42f084e509860f2a0b3c60112f9052622381b682870ff419540fb9c5e3b9c0a440df8bea2a3206dc895075a2822011c1e50286370c1238ed31dae008a01dce4f081e101c0b78b7f0ab6172c2df85c301be36742f9803f09ee11b426a803b0b51032e1748e92814709c415b85cb002e032a016c6e9005900662ca801880e7113c039825d0632028c05086d90125005e0f28143002e03ec06d4165842a06ca071c0e3117d05663038166825f18243038aa082230b4c0e281c71d8103fe1a9835e81e30bc40e88360817305dc015402383ca02e4011821a80db00d4025806500da03c422383ab01fe23f40c380f481ff0a0c07a40f18096019409980f11246280c07f8b7f09b2055407a40f182de10f41b4406d855e03d409988e7006a254c02381551e0e25fa032c06d0096019400181110c020eac078804f0451044616681b5000618240978111008e224a097c42105062402078c601112a011c434406580da012c032812f06690196078803701ae180403288ee81e306d400180750c12011c475406d80da03c402540598c0201620a0c6010c122b32078c00302b2) (q (ReplayFast.packedGroup 6 0x7641a80e4800b004c00d8011002a393c212800502b2012a00dc01100260054137801b05ee00ec009801504de006c008800b01de0bdc0b7809316fe00fc0b58e4f080e10242ad85c30d823a7c6ce8601112a0494050831903f634cc08f833d0081006e0098011002a002c0b7816b07560044009801500160014032804b003216845bf84e702620b0c0368e4f084a18040bc88b8803309bc01d4015888e002c0098011000a01241368063002a01bc0af831b028205fc0254015801601241db800b0092018c22380b88017004400982af059a04e4136800b002a0b3413680e1036a00ea00ac0190b42005472e82231e32069200ccd610026004413681df00150046008833300260064008808b05c6000c034823d000a045c025803507a6029c0f98305075a016417f83a505c2190c333809d055e007400d8614803b06b41718005009602740638f6701b204f464880b718d1006e1618117003e04ec03081bd09fe0b441ce8dd500e90066009801105c6111c045826f055e01ac01782cb011a00741e980ab175a18c43158d410d6e060c0f98023026602f400c80c7057e0434085809701a203c418c807303f603cc049836f0836107406480a1039a071c00d81fe8047004c00882e3011601ac017808d07a60b2c0558bad0c62350404182a904de0abc1de80b504720e941d680c700b2008c0808b1700860e12017c01300220b8c002806d0096032c0554011802200bc19a4011802600ac01980030266004c002836d04da0bdc02582e1013a01c432186410cce19e4008812f03ca0abc72e821309fe3e4c07381f48067015c017c013005709bc1668453023205441404013802600e4015802f06c600ca015c02b002600e6002860112e100ae01981b50056004c002895112d20edc05a88e48067004c00281b0805f004c002819e805700bc009c033056600e401e801304a20edc0028051060a01dc0254013807a00cc15980130596183c01c8447000a09cc16f804d02e200ac0c986370c5618a435b8601076e29d44fc80b503060a6c04181ab14d2025c0598177012629bc1b8812502a6057461d81cd026d01366b080138072001402582e10c7e18ac009802b800a05c473d860113f1004e01c8005006600f41db804b05c2350435a84470056048c009402b805623ea01ec00500b6358401c8033088e0014025803d04a201e40bf81a6807b00e4002804b05c218fc315803d1cf6069a01ec0050c1227d201cc033000a1804457804d000a18044578609115600e41b188868073001430088af0c1222ac42d80470246229a019c005035205d401c82b1006607740bd4033800a06a40ba81a1006606d4099804b05c2027432186410cce19e400881c1000a00f201cc0050352013400281a900720744019404d9ac2012a01ec60714c500e6002860713ed00ce0028607115900be002886e803f0b240a680c50319004e04e82830536243a008c0d90579001600880330026018c139831b000a180448140058026007c0088063005e0acc0f8803304e60c6c07e81af024200143008011012624ac0278c2e805f004405840058c02007c15985e109b200440098063001200cc0d78121054607c4139831b01fa0b2c2bc860f007200141db8cb506f60ddc01782ed014201041c4402f888e109c22a86b50d6e350432d82390316246c13e81450b26392c0854013803e00cc0028011007a09cc307831b005e024c009810f00221804057862b0d6e111c21680db08a9004e002803d04e60c6c00f860f056600bc057862b0d6e18d433786370cbe18a40f880fd054a00440418053018201341e6844703061804009404d824201340c484d904fe100c218401381060a942168011076e128c05980b50136026402a8103024a0b9c3c989c904f2049c13e83710026052406989be80ab274c5548ac302420dc461682551521014e01e82730636007c307802f085a01fc0818052805f007c3078273000a0acc0088009087a177c29d802f00aa142c06786310c560b046a086b702ee16442e084ab07e203440878447030a060c4ff402f803e0acc21e85df0a76178426c80090c1e001400880831cf600bc318863704fa350432f804d079a0e6408580d100a6033c1c4827880a7004417e403d885a007c1598005002202b401e8141046618c46a0810300de00d418d826700be08e401b403d8022178412884d900de020c0948e7a806700cc300801f0022018c3078039084e0014486815911dd00e60088601126100ce002801f002200cc307805300fa00f4300850b0c561adc2168039076e256c001837d08a900e628586311a8210b417080f913e200e401a403d80220a1c01e807f046618c46a0833b0c02263203fc0110c022af203ec01100fa18044b28047130901f673d86311a820b84300842d0022290c081819480a7007c019860f04e60acc0088251001217840b6843d09ca177c29d805300aa033c16083670b82077c25582df07e20aec0688149021d01560088601141d014e00f82b3087a177c29d85e109b200cc3078273000a055473d86350c561a8435b803d019e014c0a1818280a700443008a3b02ee294a01ec0110c02292a019c005003e0acc008807d0066050411986311a820b8401b40338022178412884d902aa01ba002c011009209cc07782a7000a0c6c029803302d6180408188848067) (ReplayFast.packedGroup 5 0x1c0078015008e008c0ea850700062dfc06b84e701ea04c40338034801f005c2fc8012800f005c0098033000e0b2c06a800e8033358401940118022005e01580028023000c009816f001f17e400a40098086006a003c005000e00b415985cb00420774011801d05ba003c00f82a90032005c013812104b60494008801b0062183c004816d09ca02440178467039e14ec060850b03c238c200cc01d006a095412c80270036156c5bf8e4f043e1024203801901ce0fb42e183190c3900b602280068043000c00e803d00420b7400782af005a37a410f80370ab615942b3802f055e00fc009800b022239a407a403785ba003c157802d0432078410f853b1bd200d401e81dd004600542e282ab0052007c01b82bf086e0ab409f86e31a821a0411c818101ea32bc2468d510bf239a4009402d817e010400a801f059600a4334803b0bf218c40098d410059010602082af05ba077400f8023012200c404980891889010600f80cd005e10cc15781dd001e0b7401e8049017e00740108023059605940b481c302fa0104044803100963ecc0b7803f01da004c0dc8160809703b419240498532172c2e88b851f66086a022c0150bf23584009402d9cee00b407a8239006900f60ee802309b200f426f80150566178200bc0171bd1010e2fe801280830aa4082818e801f0b7400281dd001e386c6fa8e271cb60074020814b039a04d421880150c0617e400d8dbd00250106011803d09be0054159832c802317840188125003d003e0078d61002601042fc80108083003c6b0801303ba008c08f801f024a00c40b7803f8bfa006a01ec03109c2008a01dc00f002200e6301801a8007000c02e4037800602ea01ac003116500ce001889e8063000c461402f80062322014c00310e9009e00188a88047000c448401f8006218a00ec00310fd006e00188d8802b000c46d401380062372008c003053d003e00180288017000c014887511b2029445940078006009c44f4005804e000e0088013002a05bc002800f076e2dfc26c8e4f0816101c2ad826f0016025400d8003022e0df4300898511de263404280dd02ce001c0228b5880370044009801502de001400783b716fe393c20584070ab609bc005803f0b863674360860111de256c14d809706710056002800b006d003e002800b001d00160088013002a09bc7278b7f0ab605bc205800505ee00fc00c85c31b3a1b047cf8011002600545bf816f0036001417b803f0ab609bc00580a30032170c3608d9d059601ec14a8e4f0816101c20484470c02007c481891b1256021c15f801c803f111c00f808503f61ab406880970061007e50488350535))) (q (ReplayFast.packedGroup 2 0x6c2d0823112f20714000801d086200cc105800c8023002c6c48013000e00fa005c0070036010c07a80070022009c00b8095005e002c0128212802f001c00b801a802303d4003801b0022005e30180148023001c00d801f025600bc0148107006a0acc0a3400f808e0062003c017002600440188029003e) (q (ReplayFast.packedGroup 1 0x400380388003002c003801f002a0024228822f0062000400780228003001c00580110006002416684510be2165c2cd8e6509fe005409c85cb006a) (ReplayFast.packedGroup 0 0xa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23131 : (runProg 6 (evenMask 217) (s23131,get4 s23131 0) p23131).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6511 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  intro h24 h44 h56 h64 h76 h80 h84 h96 h103 h108 h120
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u76 Z809 76) 80) 96)
  have u78 := (R u96 (R u80 (R u76 Z815 76) 80) 96)
  have u72 := (R u96 (R u80 (R u76 Z820 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z822 76) 80) 96)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s23131 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4510,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1327,Z5474,Z1327,Z1327⟩,⟨(R u45 Z2304 45),Z6833,(R u45 Z2304 45),(R u45 Z2304 45)⟩,(R u64 (R u56 Z3272 56) 64)⟩,⟨⟨Z247,(R (R Z4796 u72 72) u84 84),Z247,Z247⟩,⟨(R u29 Z1483 29),(R Z5646 u112 112),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2530 49),(R (R Z7220 u44 44) u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3589⟩,⟨⟨(R Z694 u16 16),(R Z5099 u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1754,(R (R Z6004 u44 44) u108 108),Z1754,Z1754⟩,⟨(R u56 Z2791 56),(R Z7674 u24 24),(R u56 Z2791 56),(R u56 Z2791 56)⟩,(R (R Z3988 u72 72) u84 84)⟩,⟨⟨Z1101,(R (R Z5280 u79 79) u112 112),Z1101,Z1101⟩,⟨Z1972,Z6511,Z1972,Z1972⟩,Z3016,(R Z4277 u84 84)⟩⟩,⟨⟨⟨Z35,Z4663,Z35,Z35⟩,⟨Z1359,Z5508,Z1359,Z1359⟩,⟨(R u109 Z2326 109),Z6895,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3359⟩,⟨⟨(R u103 Z342 103),(R Z4823 u72 72),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1499 93),Z5705,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2579 49),Z7496,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3710⟩,⟨⟨Z894,(R Z5158 u78 78),Z894,Z894⟩,⟨(R u103 Z1809 103),Z6118,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u64 (R u56 Z2848 56) 64),(R (R Z7741 u44 44) u108 108),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩,(R Z4038 u72 72)⟩,⟨⟨Z1135,(R (R Z5322 u84 84) u112 112),Z1135,Z1135⟩,⟨(R u103 Z2028 103),Z6612,(R u103 Z2028 103),(R u103 Z2028 103)⟩,Z3045,Z4347⟩⟩,⟨⟨⟨Z87,(R Z4707 u112 112),Z87,Z87⟩,⟨Z1402,Z5556,Z1402,Z1402⟩,⟨Z2382,(R Z6977 u24 24),Z2382,Z2382⟩,Z3463⟩,⟨⟨Z478,(R Z4870 u72 72),Z478,Z478⟩,⟨(R u29 Z1566 29),Z5804,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2652,(R Z7570 u24 24),Z2652,Z2652⟩,Z3774⟩,⟨⟨Z960,(R Z5190 u78 78),Z960,Z960⟩,⟨Z1860,(R Z6356 u24 24),Z1860,Z1860⟩,Z2962,(R Z4164 u78 78)⟩,⟨⟨(R Z1173 u24 24),(R Z5373 u84 84),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u109 Z2121 109),Z6664,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R Z3103 u108 108) u128 128),Z4400⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4762 u72 72) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u96 Z1440 96),(R Z5593 u112 112),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u113 Z2509 113),Z7084,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3533⟩,⟨⟨(R u76 Z547 76),(R Z4902 u72 72),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1659,Z5861,Z1659,Z1659⟩,⟨(R u56 Z2750 56),(R (R Z7612 u44 44) u108 108),(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z3868⟩,⟨⟨Z1005,(R Z5232 u79 79),Z1005,Z1005⟩,⟨Z1930,Z6432,Z1930,Z1930⟩,Z2988,(R Z4206 u79 79)⟩,⟨⟨Z1254,(R (R Z5409 u84 84) u112 112),Z1254,Z1254⟩,⟨Z2189,Z6795,Z2189,Z2189⟩,(R Z3208 u128 128),(R Z4450 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4600,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1332,Z5480,Z1332,Z1332⟩,⟨(R u109 Z2314 109),Z6840,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u64 (R u56 Z3281 56) 64)⟩,⟨⟨Z267,(R Z4801 u72 72),Z267,Z267⟩,⟨(R u93 Z1487 93),(R Z5667 u112 112),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2551 113),Z7242,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3595⟩,⟨⟨(R Z746 u16 16),(R Z5112 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1760,Z6036,Z1760,Z1760⟩,⟨(R u103 Z2827 103),(R (R Z7705 u44 44) u108 108),(R u103 Z2827 103),(R u103 Z2827 103)⟩,(R Z3996 u72 72)⟩,⟨⟨(R Z1116 u24 24),(R Z5295 u79 79),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1976,Z6540,Z1976,Z1976⟩,Z3029,(R (R Z4293 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4676 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1368,Z5518,Z1368,Z1368⟩,⟨(R u45 Z2331 45),Z6946,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3395⟩,⟨⟨Z360,(R (R Z4833 u72 72) u112 112),Z360,Z360⟩,⟨(R u29 Z1508 29),Z5760,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2603 113),(R Z7507 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3724⟩,⟨⟨Z901,(R Z5163 u78 78),Z901,Z901⟩,⟨Z1819,Z6136,Z1819,Z1819⟩,⟨(R u64 (R u56 Z2857 56) 64),Z7770,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩,(R Z4044 u72 72)⟩,⟨⟨Z1142,(R Z5338 u84 84),Z1142,Z1142⟩,⟨(R u56 Z2042 56),(R (R Z6630 u44 44) u108 108),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3051,Z4359⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4724,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1408,Z5570,Z1408,Z1408⟩,⟨(R u45 Z2394 45),Z6987,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3493⟩,⟨⟨(R u76 Z499 76),(R (R Z4884 u72 72) u112 112),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u96 (R u93 Z1580 93) 96),(R Z5810 u112 112),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z7574 u24 24),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,Z3800⟩,⟨⟨(R Z984 u84 84),(R (R (R Z5203 u79 79) u84 84) u112 112),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1867,Z6378,Z1867,Z1867⟩,Z2969,(R (R Z4171 u78 78) u112 112)⟩,⟨⟨Z1179,(R Z5381 u84 84),Z1179,Z1179⟩,⟨Z2156,Z6704,Z2156,Z2156⟩,(R u45 (R u29 Z3124 29) 45),(R Z4404 u112 112)⟩⟩,⟨⟨⟨Z153,(R (R Z4767 u72 72) u78 78),Z153,Z153⟩,⟨(R u96 Z1446 96),Z5616,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u113 Z2513 113),(R (R Z7100 u44 44) u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3542⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R (R Z5068 u78 78) u79 79) u112 112),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5868 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2770,(R Z7635 u24 24),Z2770,Z2770⟩,Z3879⟩,⟨⟨Z1042,(R Z5241 u79 79),Z1042,Z1042⟩,⟨Z1937,(R Z6456 u24 24),Z1937,Z1937⟩,Z2993,(R Z4232 u79 79)⟩,⟨⟨(R u93 Z1287 93),(R Z5416 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2230,(R Z6806 u24 24),Z2230,Z2230⟩,Z3237,Z4464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4612,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1347,(R Z5494 u112 112),Z1347,Z1347⟩,⟨(R u109 Z2318 109),(R (R Z6856 u44 44) u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3323⟩,⟨⟨(R Z296 u72 72),(R (R Z4808 u72 72) u112 112),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1491 93),Z5679,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2555 113),(R (R Z7325 u44 44) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3633⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5122 u78 78) u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1765,Z6057,Z1765,Z1765⟩,⟨Z2831,(R (R Z7712 u44 44) u108 108),Z2831,Z2831⟩,(R Z4004 u72 72)⟩,⟨⟨(R Z1121 u24 24),(R Z5301 u79 79),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u103 Z2010 103),Z6552,(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z3033,(R Z4306 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4698 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1375,Z5529,Z1375,Z1375⟩,⟨(R u45 Z2335 45),Z6953,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3451⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4840 u72 72),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u96 (R u93 Z1528 93) 96),(R Z5782 u112 112),(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u113 Z2613 113),Z7518,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3741⟩,⟨⟨Z928,(R Z5177 u78 78),Z928,Z928⟩,⟨Z1830,Z6158,Z1830,Z1830⟩,⟨(R u113 Z2928 113),(R (R Z7800 u44 44) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R (R Z4124 u78 78) u79 79)⟩,⟨⟨Z1146,(R (R Z5347 u84 84) u112 112),Z1146,Z1146⟩,⟨(R u56 Z2047 56),(R (R Z6638 u44 44) u108 108),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3067,Z4366⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4730,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1412,Z5575,Z1412,Z1412⟩,⟨(R u109 Z2420 109),(R (R Z6994 u44 44) u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3508⟩,⟨⟨Z512,(R (R Z4889 u72 72) u112 112),Z512,Z512⟩,⟨(R u93 Z1592 93),(R Z5844 u112 112),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2708 113),Z7582,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3829⟩,⟨⟨Z991,(R Z5209 u79 79),Z991,Z991⟩,⟨(R u45 Z1879 45),Z6408,(R u45 Z1879 45),(R u45 Z1879 45)⟩,Z2976,(R Z4184 u78 78)⟩,⟨⟨Z1184,(R Z5388 u84 84),Z1184,Z1184⟩,⟨Z2170,(R (R Z6724 u44 44) u108 108),Z2170,Z2170⟩,(R u109 (R u93 Z3151 93) 109),Z4415⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R Z4775 u72 72) u79 79),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u76 Z1455 76),(R Z5633 u112 112),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u113 Z2517 113),(R (R Z7121 u44 44) u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3568⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z5079 u78 78) u84 84),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5958,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2780,(R Z7639 u24 24),Z2780,Z2780⟩,Z3883⟩,⟨⟨(R u29 Z1057 29),(R Z5246 u79 79),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1947,(R (R (R Z6468 u24 24) u44 44) u108 108),Z1947,Z1947⟩,Z2997,(R Z4244 u79 79)⟩,⟨⟨Z1307,Z5430,Z1307,Z1307⟩,⟨(R Z2239 u108 108),Z6813,(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R Z3260 u128 128),Z4492⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4620,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1354,(R Z5501 u112 112),Z1354,Z1354⟩,⟨(R u109 Z2322 109),(R (R Z6865 u44 44) u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3335⟩,⟨⟨Z302,(R Z4814 u72 72),Z302,Z302⟩,⟨(R u93 Z1495 93),Z5696,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2574,(R Z7489 u24 24),Z2574,Z2574⟩,Z3651⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5136 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u103 Z1796 103),(R (R Z6075 u44 44) u108 108),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u56 Z2841 56),Z7718,(R u56 Z2841 56),(R u56 Z2841 56)⟩,(R (R Z4029 u72 72) u112 112)⟩,⟨⟨Z1128,(R (R Z5306 u79 79) u112 112),Z1128,Z1128⟩,⟨(R u103 Z2024 103),Z6584,(R u103 Z2024 103),(R u103 Z2024 103)⟩,Z3038,Z4314⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4703 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1383,Z5549,Z1383,Z1383⟩,⟨(R u109 Z2360 109),(R Z6959 u24 24),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3456⟩,⟨⟨(R u65 Z446 65),(R Z4848 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1535 93),(R Z5797 u112 112),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2617 113),(R (R Z7547 u44 44) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3761⟩,⟨⟨(R Z933 u84 84),(R Z5182 u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1850,Z6260,Z1850,Z1850⟩,Z2942,(R Z4136 u78 78)⟩,⟨⟨(R Z1169 u24 24),(R Z5354 u84 84),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u103 Z2057 103),(R (R Z6644 u44 44) u108 108),(R u103 Z2057 103),(R u103 Z2057 103)⟩,Z3087,Z4372⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4754 u72 72) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1422,(R Z5580 u112 112),Z1422,Z1422⟩,⟨(R u49 Z2505 49),(R (R Z7019 u44 44) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3527⟩,⟨⟨Z531,(R (R Z4895 u72 72) u112 112),Z531,Z531⟩,⟨(R u96 (R u80 Z1644 80) 96),(R Z5854 u112 112),(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨Z2734,(R (R Z7590 u44 44) u108 108),Z2734,Z2734⟩,Z3847⟩,⟨⟨Z998,(R Z5220 u79 79),Z998,Z998⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6422 u44 44) u108 108),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2984,(R Z4194 u79 79)⟩,⟨⟨Z1198,(R Z5402 u84 84),Z1198,Z1198⟩,⟨(R Z2185 u108 108),Z6737,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3201,Z4420⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4782 u72 72) u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1470 29),Z5641,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2523 49),(R (R Z7152 u44 44) u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3575⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5087 u78 78) u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1735,(R Z5984 u24 24),Z1735,Z1735⟩,⟨(R Z2784 u120 120),(R Z7661 u24 24),(R Z2784 u120 120),(R Z2784 u120 120)⟩,(R (R Z3978 u72 72) u78 78)⟩,⟨⟨(R u93 Z1077 93),(R (R Z5272 u79 79) u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1963,Z6504,Z1963,Z1963⟩,Z3006,(R Z4252 u79 79)⟩,⟨⟨Z1315,Z5442,Z1315,Z1315⟩,⟨(R u45 Z2299 45),(R Z6823 u24 24),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u64 (R u56 Z3266 56) 64),Z4503⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4580,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1328,Z5475,Z1328,Z1328⟩,⟨(R u45 Z2306 45),Z6834,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u64 (R u56 Z3275 56) 64)⟩,⟨⟨Z261,(R (R Z4797 u72 72) u84 84),Z261,Z261⟩,⟨(R u93 Z1484 93),Z5650,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2532 49),(R Z7227 u24 24),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3591⟩,⟨⟨(R Z695 u16 16),(R Z5101 u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1755,Z6006,Z1755,Z1755⟩,⟨(R u56 Z2792 56),Z7689,(R u56 Z2792 56),(R u56 Z2792 56)⟩,(R Z3990 u72 72)⟩,⟨⟨Z1102,(R Z5282 u79 79),Z1102,Z1102⟩,⟨Z1973,Z6512,Z1973,Z1973⟩,Z3018,(R Z4278 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4668,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1360,Z5509,Z1360,Z1360⟩,⟨(R u109 Z2328 109),(R Z6905 u24 24),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3392⟩,⟨⟨(R u103 Z345 103),(R Z4824 u72 72),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u29 Z1505 29),Z5706,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2590 49),(R Z7501 u24 24),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3715⟩,⟨⟨Z897,(R Z5159 u78 78),Z897,Z897⟩,⟨(R u103 Z1810 103),Z6120,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u64 (R u56 Z2851 56) 64),Z7742,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩,(R Z4040 u72 72)⟩,⟨⟨Z1137,(R Z5330 u84 84),Z1137,Z1137⟩,⟨(R u103 Z2029 103),Z6616,(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z3046,(R Z4350 u112 112)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4708 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1404,Z5558,Z1404,Z1404⟩,⟨(R u45 Z2383 45),Z6984,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3464⟩,⟨⟨(R Z483 u12 12),(R (R Z4871 u72 72) u112 112),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1567 29),Z5806,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2662,(R (R (R Z7571 u24 24) u44 44) u108 108),Z2662,Z2662⟩,Z3793⟩,⟨⟨Z979,(R Z5191 u78 78),Z979,Z979⟩,⟨Z1863,Z6358,Z1863,Z1863⟩,Z2963,(R Z4167 u78 78)⟩,⟨⟨Z1175,(R Z5375 u84 84),Z1175,Z1175⟩,⟨(R u109 Z2122 109),Z6668,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R Z3104 u108 108) u128 128),(R Z4401 u112 112)⟩⟩,⟨⟨⟨Z139,(R (R (R Z4763 u72 72) u78 78) u112 112),Z139,Z139⟩,⟨(R u76 Z1442 76),Z5596,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u113 Z2510 113),Z7089,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3536⟩,⟨⟨(R u76 Z548 76),(R Z4903 u72 72),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5862,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2759,(R (R Z7613 u44 44) u108 108),Z2759,Z2759⟩,Z3873⟩,⟨⟨Z1009,(R Z5233 u79 79),Z1009,Z1009⟩,⟨Z1931,Z6440,Z1931,Z1931⟩,Z2989,(R Z4219 u79 79)⟩,⟨⟨(R u29 Z1255 29),(R (R Z5410 u84 84) u112 112),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2210 u44 44),(R (R Z6799 u44 44) u108 108),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3209,(R Z4452 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4602 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1337,(R Z5489 u112 112),Z1337,Z1337⟩,⟨(R u109 Z2315 109),(R (R Z6841 u44 44) u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3318⟩,⟨⟨Z292,(R Z4804 u72 72),Z292,Z292⟩,⟨(R u93 Z1488 93),Z5670,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2552 113),Z7244,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3613⟩,⟨⟨(R Z747 u16 16),(R Z5113 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1761,Z6046,Z1761,Z1761⟩,⟨Z2828,Z7706,Z2828,Z2828⟩,(R Z3998 u72 72)⟩,⟨⟨(R Z1117 u24 24),(R Z5296 u79 79),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u103 Z2004 103),(R (R Z6542 u44 44) u108 108),(R u103 Z2004 103),(R u103 Z2004 103)⟩,Z3030,(R (R Z4294 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4683,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1369,Z5519,Z1369,Z1369⟩,⟨(R u45 Z2332 45),(R Z6947 u24 24),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3397⟩,⟨⟨Z366,(R Z4835 u72 72),Z366,Z366⟩,⟨(R u29 Z1509 29),Z5777,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2604 113),(R (R Z7515 u44 44) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3733⟩,⟨⟨Z906,(R Z5164 u78 78),Z906,Z906⟩,⟨Z1821,(R (R Z6142 u44 44) u108 108),Z1821,Z1821⟩,⟨(R u56 (R Z2863 u24 24) 56),(R (R Z7776 u44 44) u108 108),(R u56 (R Z2863 u24 24) 56),(R u56 (R Z2863 u24 24) 56)⟩,(R Z4047 u72 72)⟩,⟨⟨Z1143,(R Z5339 u84 84),Z1143,Z1143⟩,⟨(R u56 Z2044 56),(R (R Z6632 u44 44) u108 108),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3052,Z4362⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4726,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1409,Z5571,Z1409,Z1409⟩,⟨(R u45 Z2395 45),Z6988,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3495⟩,⟨⟨(R u76 Z500 76),(R Z4886 u72 72),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u96 (R u93 Z1581 93) 96),Z5814,(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R (R Z2679 u84 84) u120 120),(R Z7576 u24 24),(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩,Z3810⟩,⟨⟨(R Z985 u84 84),(R (R Z5205 u79 79) u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1868 u108 108),(R Z6404 u24 24),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2972,(R (R Z4172 u78 78) u112 112)⟩,⟨⟨Z1180,(R Z5383 u84 84),Z1180,Z1180⟩,⟨(R Z2158 u44 44),Z6718,(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R u109 (R u93 Z3141 93) 109),Z4410⟩⟩,⟨⟨⟨Z160,(R (R Z4769 u72 72) u79 79),Z160,Z160⟩,⟨(R u76 Z1449 76),(R Z5620 u112 112),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u113 Z2514 113),Z7102,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3563⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z5070 u78 78) u79 79),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5872,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2777,(R (R (R Z7636 u24 24) u44 44) u108 108),Z2777,Z2777⟩,Z3880⟩,⟨⟨(R u29 Z1044 29),(R (R Z5242 u79 79) u112 112),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1943,(R Z6460 u24 24),Z1943,Z1943⟩,Z2994,(R (R Z4234 u79 79) u112 112)⟩,⟨⟨(R u93 Z1292 93),(R Z5417 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2236 u108 108),Z6807,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3254,Z4466⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4614,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1348,Z5497,Z1348,Z1348⟩,⟨(R u109 Z2319 109),Z6857,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3325⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z4810 u72 72),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u93 Z1492 93),(R Z5688 u112 112),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2556 113),(R Z7332 u24 24),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3639⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5124 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1787 u39 39),Z6060,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u103 Z2832 103),(R (R Z7713 u44 44) u108 108),(R u103 Z2832 103),(R u103 Z2832 103)⟩,(R Z4022 u72 72)⟩,⟨⟨Z1122,(R Z5302 u79 79),Z1122,Z1122⟩,⟨(R u103 Z2011 103),Z6556,(R u103 Z2011 103),(R u103 Z2011 103)⟩,Z3034,(R Z4309 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4700 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1380,Z5530,Z1380,Z1380⟩,⟨(R u45 Z2336 45),Z6954,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3452⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4844 u72 72) u112 112),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u96 (R u93 Z1530 93) 96),Z5786,(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u113 Z2614 113),Z7520,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3756⟩,⟨⟨(R Z930 u84 84),(R (R Z5178 u78 78) u112 112),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1834,Z6190,Z1834,Z1834⟩,(R u113 Z2933 113),(R (R Z4126 u78 78) u84 84)⟩,⟨⟨Z1147,(R Z5350 u84 84),Z1147,Z1147⟩,⟨Z2048,(R (R Z6640 u44 44) u108 108),Z2048,Z2048⟩,(R u64 Z3070 64),Z4367⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4731,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1413,Z5576,Z1413,Z1413⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z7002 u44 44) u108 108),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3510⟩,⟨⟨Z524,(R Z4891 u72 72),Z524,Z524⟩,⟨(R u93 Z1594 93),(R Z5845 u112 112),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2713 113),Z7583,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3830⟩,⟨⟨Z992,(R Z5216 u79 79),Z992,Z992⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6412,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2978,(R Z4187 u78 78)⟩,⟨⟨Z1193,(R Z5389 u84 84),Z1193,Z1193⟩,⟨Z2179,Z6729,Z2179,Z2179⟩,Z3158,Z4416⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z4777 u72 72) u79 79),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u96 (R u76 Z1458 76) 96),Z5636,(R u96 (R u76 Z1458 76) 96),(R u96 (R u76 Z1458 76) 96)⟩,⟨(R u113 Z2518 113),Z7122,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3569⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R (R Z5083 u78 78) u84 84) u112 112),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1723,Z5974,Z1723,Z1723⟩,⟨(R Z2781 u120 120),(R Z7640 u24 24),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3884⟩,⟨⟨Z1065,(R (R Z5253 u79 79) u112 112),Z1065,Z1065⟩,⟨Z1948,(R Z6472 u24 24),Z1948,Z1948⟩,Z2998,(R Z4247 u79 79)⟩,⟨⟨Z1309,(R Z5438 u112 112),Z1309,Z1309⟩,⟨(R Z2240 u108 108),(R Z6818 u24 24),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R Z3261 u128 128),(R Z4494 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4651,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1355,(R Z5502 u112 112),Z1355,Z1355⟩,⟨(R u109 Z2323 109),(R (R Z6866 u44 44) u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3337⟩,⟨⟨Z305,(R Z4817 u72 72),Z305,Z305⟩,⟨(R u93 Z1496 93),(R Z5699 u112 112),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2575,Z7490,Z2575,Z2575⟩,Z3672⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5137 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u103 Z1797 103),Z6080,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u64 (R u56 Z2842 56) 64),Z7719,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩,(R (R Z4030 u72 72) u112 112)⟩,⟨⟨Z1132,(R Z5310 u79 79),Z1132,Z1132⟩,⟨(R u103 Z2025 103),Z6588,(R u103 Z2025 103),(R u103 Z2025 103)⟩,Z3042,Z4318⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4704 u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1386,Z5550,Z1386,Z1386⟩,⟨(R u109 Z2361 109),Z6960,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3458⟩,⟨⟨(R u65 Z452 65),(R Z4859 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1553,Z5799,Z1553,Z1553⟩,⟨Z2628,(R (R Z7549 u44 44) u108 108),Z2628,Z2628⟩,Z3763⟩,⟨⟨Z936,(R (R Z5184 u78 78) u112 112),Z936,Z936⟩,⟨Z1854,(R (R Z6268 u44 44) u108 108),Z1854,Z1854⟩,Z2946,(R Z4138 u78 78)⟩,⟨⟨(R Z1170 u24 24),(R (R Z5358 u84 84) u112 112),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R (R (R Z2082 u72 72) u112 112) u120 120),(R (R Z6648 u44 44) u108 108),(R (R (R Z2082 u72 72) u112 112) u120 120),(R (R (R Z2082 u72 72) u112 112) u120 120)⟩,Z3093,Z4376⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4755 u72 72) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1428,Z5584,Z1428,Z1428⟩,⟨(R u113 Z2506 113),Z7042,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3528⟩,⟨⟨(R u76 Z541 76),(R (R Z4896 u72 72) u112 112),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u96 (R u80 Z1646 80) 96),(R Z5855 u112 112),(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨(R u56 Z2736 56),(R (R Z7598 u44 44) u108 108),(R u56 Z2736 56),(R u56 Z2736 56)⟩,Z3860⟩,⟨⟨Z999,(R Z5221 u79 79),Z999,Z999⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6424 u44 44) u108 108),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2985,(R Z4198 u79 79)⟩,⟨⟨Z1200,(R (R Z5403 u84 84) u112 112),Z1200,Z1200⟩,⟨(R Z2186 u108 108),Z6742,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R Z3205 u128 128),Z4422⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4783 u72 72) u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1473 29),Z5642,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2525 49),(R Z7203 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3577⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5089 u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1736,Z5986,Z1736,Z1736⟩,⟨Z2785,(R (R (R Z7667 u24 24) u44 44) u108 108),Z2785,Z2785⟩,(R (R Z3980 u72 72) u78 78)⟩,⟨⟨(R u93 Z1082 93),(R Z5275 u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1966,(R (R Z6506 u44 44) u108 108),Z1966,Z1966⟩,Z3009,(R Z4254 u84 84)⟩,⟨⟨Z1321,(R Z5449 u112 112),Z1321,Z1321⟩,⟨(R u45 Z2300 45),(R Z6825 u24 24),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u64 Z3267 64),Z4506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4588,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1329,(R Z5476 u112 112),Z1329,Z1329⟩,⟨(R u45 Z2312 45),Z6835,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u64 Z3276 64)⟩,⟨⟨Z262,(R (R Z4798 u72 72) u84 84),Z262,Z262⟩,⟨(R u93 Z1485 93),Z5651,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2549 113),Z7240,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3593⟩,⟨⟨Z696,(R Z5108 u78 78),Z696,Z696⟩,⟨Z1756,Z6012,Z1756,Z1756⟩,⟨(R u56 Z2794 56),(R (R Z7690 u44 44) u108 108),(R u56 Z2794 56),(R u56 Z2794 56)⟩,(R Z3992 u72 72)⟩,⟨⟨Z1113,(R Z5284 u79 79),Z1113,Z1113⟩,⟨Z1974,Z6516,Z1974,Z1974⟩,Z3026,(R Z4280 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4671,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1362,Z5515,Z1362,Z1362⟩,⟨Z2329,Z6906,Z2329,Z2329⟩,Z3393⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z4825 u72 72),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u29 Z1506 29),Z5707,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2591 49),(R (R (R Z7505 u24 24) u44 44) u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3716⟩,⟨⟨Z898,(R (R Z5160 u78 78) u112 112),Z898,Z898⟩,⟨Z1815,(R Z6124 u24 24),Z1815,Z1815⟩,⟨(R u56 Z2852 56),(R (R Z7748 u44 44) u108 108),(R u56 Z2852 56),(R u56 Z2852 56)⟩,(R Z4042 u72 72)⟩,⟨⟨Z1139,(R (R Z5335 u84 84) u112 112),Z1139,Z1139⟩,⟨Z2030,Z6620,Z2030,Z2030⟩,Z3047,(R Z4352 u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4722,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1406,(R Z5567 u112 112),Z1406,Z1406⟩,⟨(R u45 Z2385 45),(R (R Z6985 u44 44) u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3465⟩,⟨⟨(R u76 Z488 76),(R Z4873 u72 72),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1568 29),(R Z5808 u112 112),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2668,(R Z7572 u24 24),Z2668,Z2668⟩,Z3794⟩,⟨⟨Z980,(R Z5192 u78 78),Z980,Z980⟩,⟨(R Z1865 u108 108),Z6360,(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z2965,(R Z4168 u78 78)⟩,⟨⟨Z1177,(R Z5379 u84 84),Z1177,Z1177⟩,⟨Z2144,Z6680,Z2144,Z2144⟩,(R u45 (R u29 Z3115 29) 45),(R Z4402 u112 112)⟩⟩,⟨⟨⟨Z141,(R (R Z4765 u72 72) u78 78),Z141,Z141⟩,⟨Z1443,(R Z5612 u112 112),Z1443,Z1443⟩,⟨(R u113 Z2511 113),(R Z7095 u24 24),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3538⟩,⟨⟨(R Z564 u79 79),(R (R Z5060 u78 78) u79 79),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5866 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2768,(R (R Z7615 u44 44) u108 108),Z2768,Z2768⟩,Z3874⟩,⟨⟨(R Z1011 u24 24),(R Z5234 u79 79),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1934,(R Z6449 u24 24),Z1934,Z1934⟩,Z2990,(R Z4228 u79 79)⟩,⟨⟨(R u93 Z1281 93),(R (R Z5411 u84 84) u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2211 u44 44),Z6800,(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3211,Z4459⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4604 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1342,Z5492,Z1342,Z1342⟩,⟨(R u109 Z2316 109),Z6848,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3319⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4806 u72 72),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u93 Z1489 93),Z5671,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2553 113),(R (R Z7265 u44 44) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3620⟩,⟨⟨(R Z748 u16 16),(R Z5114 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1762,Z6052,Z1762,Z1762⟩,⟨(R u103 Z2829 103),Z7707,(R u103 Z2829 103),(R u103 Z2829 103)⟩,(R Z4000 u72 72)⟩,⟨⟨(R Z1118 u24 24),(R Z5297 u79 79),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u103 Z2008 103),(R (R Z6544 u44 44) u108 108),(R u103 Z2008 103),(R u103 Z2008 103)⟩,Z3031,(R (R Z4295 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4687,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1370,Z5520,Z1370,Z1370⟩,⟨(R u45 Z2333 45),Z6948,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3399⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4836 u72 72),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 Z1510 29),(R Z5780 u112 112),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2605 113),Z7516,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3735⟩,⟨⟨Z926,(R (R Z5173 u78 78) u112 112),Z926,Z926⟩,⟨Z1822,(R (R Z6144 u44 44) u108 108),Z1822,Z1822⟩,⟨Z2916,(R (R Z7797 u44 44) u108 108),Z2916,Z2916⟩,(R Z4048 u72 72)⟩,⟨⟨Z1144,(R Z5342 u84 84),Z1144,Z1144⟩,⟨Z2045,(R (R Z6634 u44 44) u108 108),Z2045,Z2045⟩,(R u64 Z3059 64),Z4363⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4727,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1410,(R Z5572 u112 112),Z1410,Z1410⟩,⟨(R u45 Z2398 45),Z6989,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3498⟩,⟨⟨(R u76 Z501 76),(R Z4887 u72 72),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u96 (R u93 Z1583 93) 96),Z5815,(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R (R Z2680 u84 84) u120 120),Z7580,(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩,Z3823⟩,⟨⟨(R Z986 u84 84),(R (R Z5206 u79 79) u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1869 u108 108),Z6405,(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2973,(R Z4179 u78 78)⟩,⟨⟨Z1181,(R (R Z5385 u84 84) u112 112),Z1181,Z1181⟩,⟨(R Z2159 u44 44),(R Z6719 u24 24),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u109 (R u93 Z3147 93) 109),Z4412⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4770 u72 72) u79 79),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u96 (R u76 Z1451 76) 96),Z5622,(R u96 (R u76 Z1451 76) 96),(R u96 (R u76 Z1451 76) 96)⟩,⟨(R u113 Z2515 113),(R Z7107 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3564⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z5071 u78 78) u79 79),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5954,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2778,(R Z7637 u24 24),Z2778,Z2778⟩,Z3881⟩,⟨⟨(R u29 Z1051 29),(R Z5244 u79 79),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1945,(R Z6464 u24 24),Z1945,Z1945⟩,Z2995,(R (R Z4236 u79 79) u112 112)⟩,⟨⟨(R u93 Z1293 93),(R Z5426 u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2237 u108 108),(R (R Z6811 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R Z3258 u128 128),Z4467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4616,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1352,Z5498,Z1352,Z1352⟩,⟨(R u109 Z2320 109),(R (R Z6863 u44 44) u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3327⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R Z4812 u72 72),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u93 Z1493 93),Z5691,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2557 113),(R Z7341 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3642⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5126 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1788 u39 39),Z6072,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u103 Z2833 103),(R (R Z7714 u44 44) u108 108),(R u103 Z2833 103),(R u103 Z2833 103)⟩,(R Z4024 u72 72)⟩,⟨⟨Z1124,(R (R Z5304 u79 79) u112 112),Z1124,Z1124⟩,⟨(R u103 Z2013 103),(R (R Z6576 u44 44) u108 108),(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z3035,(R Z4310 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4701 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1381,Z5531,Z1381,Z1381⟩,⟨(R u45 Z2338 45),Z6955,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3454⟩,⟨⟨(R u1 Z408 1),(R Z4846 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1531 93),Z5787,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2615 113),(R (R Z7539 u44 44) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3758⟩,⟨⟨(R Z931 u84 84),(R Z5180 u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1845,(R (R Z6206 u44 44) u108 108),Z1845,Z1845⟩,(R u113 Z2934 113),(R Z4130 u78 78)⟩,⟨⟨Z1148,(R Z5351 u84 84),Z1148,Z1148⟩,⟨(R u56 Z2049 56),(R (R Z6642 u44 44) u108 108),(R u56 Z2049 56),(R u56 Z2049 56)⟩,(R Z3076 u44 44),Z4368⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4732,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1415,(R Z5578 u112 112),Z1415,Z1415⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z7009 u44 44) u108 108),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3512⟩,⟨⟨Z525,(R Z4892 u72 72),Z525,Z525⟩,⟨(R u96 (R u80 Z1638 80) 96),(R Z5846 u112 112),(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨(R u113 Z2714 113),Z7584,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3832⟩,⟨⟨Z993,(R (R Z5217 u79 79) u112 112),Z993,Z993⟩,⟨(R u109 Z1905 109),Z6416,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2979,(R Z4188 u78 78)⟩,⟨⟨Z1195,(R (R Z5398 u84 84) u112 112),Z1195,Z1195⟩,⟨(R Z2183 u108 108),Z6734,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u64 Z3169 64),Z4418⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R (R Z4779 u72 72) u79 79) u112 112),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u29 Z1468 29),Z5637,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2519 113),Z7125,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3572⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5085 u78 78) u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1729,Z5978,Z1729,Z1729⟩,⟨(R Z2782 u120 120),(R Z7641 u24 24),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3885⟩,⟨⟨(R u93 Z1070 93),(R Z5255 u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1950,(R Z6476 u24 24),Z1950,Z1950⟩,Z2999,(R Z4248 u79 79)⟩,⟨⟨Z1310,Z5440,Z1310,Z1310⟩,⟨Z2241,(R Z6821 u24 24),Z2241,Z2241⟩,Z3263,(R Z4496 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4652,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1356,Z5506,Z1356,Z1356⟩,⟨(R u109 Z2324 109),Z6869,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3352⟩,⟨⟨Z308,(R Z4820 u72 72),Z308,Z308⟩,⟨(R u93 Z1497 93),(R Z5700 u112 112),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2577 49),(R (R Z7494 u44 44) u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3674⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5152 u78 78) u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1800,Z6084,Z1800,Z1800⟩,⟨(R u56 Z2843 56),Z7733,(R u56 Z2843 56),(R u56 Z2843 56)⟩,(R (R Z4031 u72 72) u112 112)⟩,⟨⟨Z1133,(R Z5311 u79 79),Z1133,Z1133⟩,⟨(R u103 Z2026 103),(R (R Z6604 u44 44) u108 108),(R u103 Z2026 103),(R u103 Z2026 103)⟩,Z3043,Z4322⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4705 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1400,Z5552,Z1400,Z1400⟩,⟨(R u109 Z2363 109),(R (R Z6964 u44 44) u108 108),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3460⟩,⟨⟨Z455,(R Z4866 u72 72),Z455,Z455⟩,⟨(R u29 Z1564 29),Z5801,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u56 Z2645 56),(R Z7567 u24 24),(R u56 Z2645 56),(R u56 Z2645 56)⟩,Z3765⟩,⟨⟨Z941,(R (R Z5185 u78 78) u112 112),Z941,Z941⟩,⟨Z1856,Z6350,Z1856,Z1856⟩,Z2952,(R Z4142 u78 78)⟩,⟨⟨(R Z1171 u24 24),(R Z5361 u84 84),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u45 Z2084 45),Z6656,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z3100 u128 128),Z4394⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4756 u72 72) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1437 u12 12),Z5585,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u113 Z2507 113),Z7082,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3530⟩,⟨⟨(R u76 Z542 76),(R (R Z4897 u72 72) u112 112),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u96 (R u80 Z1649 80) 96),(R Z5856 u112 112),(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨(R u56 Z2748 56),(R (R Z7605 u44 44) u108 108),(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z3861⟩,⟨⟨Z1003,(R Z5222 u79 79),Z1003,Z1003⟩,⟨Z1924,Z6426,Z1924,Z1924⟩,Z2986,(R Z4202 u79 79)⟩,⟨⟨(R u96 Z1229 96),(R Z5406 u84 84),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2187,Z6793,Z2187,Z2187⟩,(R Z3206 u128 128),Z4447⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4787 u72 72) u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1474 29),(R Z5644 u112 112),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2527 49),Z7204,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3581⟩,⟨⟨(R Z692 u16 16),(R Z5096 u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1749,Z6000,Z1749,Z1749⟩,⟨(R Z2786 u120 120),(R (R (R Z7668 u24 24) u44 44) u108 108),(R Z2786 u120 120),(R Z2786 u120 120)⟩,(R (R Z3984 u72 72) u79 79)⟩,⟨⟨(R u93 Z1083 93),(R Z5276 u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1970,(R (R Z6508 u44 44) u108 108),Z1970,Z1970⟩,Z3011,(R Z4258 u84 84)⟩,⟨⟨Z1322,Z5471,Z1322,Z1322⟩,⟨(R u45 Z2302 45),Z6831,(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R u64 (R u56 Z3269 56) 64),Z4507⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4599,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1330,Z5478,Z1330,Z1330⟩,⟨(R u109 Z2313 109),Z6836,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u64 (R u56 Z3278 56) 64)⟩,⟨⟨Z263,(R Z4800 u72 72),Z263,Z263⟩,⟨(R u93 Z1486 93),Z5652,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2550 113),(R (R Z7241 u44 44) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3594⟩,⟨⟨(R Z745 u16 16),(R (R Z5110 u78 78) u112 112),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1759,Z6014,Z1759,Z1759⟩,⟨(R u56 Z2796 56),Z7691,(R u56 Z2796 56),(R u56 Z2796 56)⟩,(R Z3994 u72 72)⟩,⟨⟨Z1114,(R (R Z5293 u79 79) u112 112),Z1114,Z1114⟩,⟨Z1975,Z6524,Z1975,Z1975⟩,Z3028,(R Z4292 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4674 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1363,(R Z5516 u112 112),Z1363,Z1363⟩,⟨(R u45 Z2330 45),(R (R Z6910 u44 44) u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3394⟩,⟨⟨Z354,(R Z4829 u72 72),Z354,Z354⟩,⟨(R u29 Z1507 29),(R Z5756 u112 112),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2602 113),(R Z7506 u24 24),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3719⟩,⟨⟨Z900,(R Z5162 u78 78),Z900,Z900⟩,⟨Z1818,Z6126,Z1818,Z1818⟩,⟨(R u64 (R u56 Z2854 56) 64),(R (R Z7769 u44 44) u108 108),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩,(R Z4043 u72 72)⟩,⟨⟨Z1140,(R Z5337 u84 84),Z1140,Z1140⟩,⟨Z2041,Z6624,Z2041,Z2041⟩,Z3049,Z4358⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4723,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1407,Z5569,Z1407,Z1407⟩,⟨(R u45 Z2386 45),Z6986,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3467⟩,⟨⟨(R u76 Z489 76),(R Z4875 u72 72),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1569 29),(R Z5809 u112 112),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2676 u84 84) u120 120),(R Z7573 u24 24),(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩,Z3799⟩,⟨⟨(R Z983 u84 84),(R (R Z5196 u79 79) u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1866 u108 108),(R (R Z6374 u44 44) u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2966,(R (R Z4170 u78 78) u112 112)⟩,⟨⟨Z1178,(R Z5380 u84 84),Z1178,Z1178⟩,⟨Z2145,Z6696,Z2145,Z2145⟩,(R u45 (R u29 Z3121 29) 45),(R Z4403 u112 112)⟩⟩,⟨⟨⟨Z147,(R (R Z4766 u72 72) u78 78),Z147,Z147⟩,⟨(R u96 (R u76 Z1445 76) 96),Z5615,(R u96 (R u76 Z1445 76) 96),(R u96 (R u76 Z1445 76) 96)⟩,⟨(R u113 Z2512 113),Z7096,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3540⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z5067 u78 78) u79 79),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5867 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2769,Z7618,Z2769,Z2769⟩,Z3875⟩,⟨⟨(R Z1012 u24 24),(R Z5235 u79 79),(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨Z1936,(R Z6452 u24 24),Z1936,Z1936⟩,Z2991,(R Z4231 u79 79)⟩,⟨⟨(R u93 Z1286 93),(R Z5415 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2212 u44 44),Z6801,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u64 Z3216 64),Z4462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4611,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1343,Z5493,Z1343,Z1343⟩,⟨(R u109 Z2317 109),(R (R Z6849 u44 44) u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3320⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z4807 u72 72),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u93 Z1490 93),(R Z5675 u112 112),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2554 113),(R Z7320 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3632⟩,⟨⟨Z750,(R Z5118 u78 78),Z750,Z750⟩,⟨Z1763,(R Z6056 u24 24),Z1763,Z1763⟩,⟨(R u103 Z2830 103),Z7709,(R u103 Z2830 103),(R u103 Z2830 103)⟩,(R Z4002 u72 72)⟩,⟨⟨(R Z1119 u24 24),(R Z5300 u79 79),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u103 Z2009 103),Z6548,(R u103 Z2009 103),(R u103 Z2009 103)⟩,Z3032,(R (R Z4296 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4688,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1374,(R Z5527 u112 112),Z1374,Z1374⟩,⟨(R u45 Z2334 45),(R (R Z6952 u44 44) u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3417⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4837 u72 72),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u96 (R u93 Z1527 93) 96),(R Z5781 u112 112),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u113 Z2612 113),Z7517,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3737⟩,⟨⟨Z927,(R Z5176 u78 78),Z927,Z927⟩,⟨Z1828,Z6146,Z1828,Z1828⟩,⟨(R u113 Z2921 113),(R (R Z7798 u44 44) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R (R Z4123 u78 78) u79 79)⟩,⟨⟨Z1145,(R Z5343 u84 84),Z1145,Z1145⟩,⟨(R u56 Z2046 56),(R (R Z6636 u44 44) u108 108),(R u56 Z2046 56),(R u56 Z2046 56)⟩,(R u64 Z3063 64),Z4364⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4728,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1411,Z5574,Z1411,Z1411⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6990,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3506⟩,⟨⟨(R Z510 u78 78),(R Z4888 u72 72),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1590 93),Z5816,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2681,(R (R Z7581 u44 44) u108 108),Z2681,Z2681⟩,Z3827⟩,⟨⟨Z988,(R (R Z5207 u79 79) u84 84),Z988,Z988⟩,⟨Z1871,Z6406,Z1871,Z1871⟩,Z2975,(R Z4180 u78 78)⟩,⟨⟨Z1183,(R Z5387 u84 84),Z1183,Z1183⟩,⟨Z2161,Z6720,Z2161,Z2161⟩,(R u109 (R u93 Z3150 93) 109),Z4414⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4771 u72 72) u79 79),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u96 Z1452 96),Z5624,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u113 Z2516 113),(R Z7112 u24 24),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3566⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R Z5072 u78 78) u79 79),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5956,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2779,(R Z7638 u24 24),Z2779,Z2779⟩,Z3882⟩,⟨⟨(R u29 Z1056 29),(R Z5245 u79 79),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1946,(R (R (R Z6466 u24 24) u44 44) u108 108),Z1946,Z1946⟩,Z2996,(R Z4243 u79 79)⟩,⟨⟨Z1304,Z5428,Z1304,Z1304⟩,⟨(R Z2238 u108 108),Z6812,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R Z3259 u128 128),Z4479⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4619,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1353,(R Z5500 u112 112),Z1353,Z1353⟩,⟨(R u109 Z2321 109),(R (R Z6864 u44 44) u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3333⟩,⟨⟨Z300,(R Z4813 u72 72),Z300,Z300⟩,⟨(R u93 Z1494 93),(R Z5693 u112 112),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2558 113),Z7350,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3644⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5133 u78 78) u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1789,(R (R Z6074 u44 44) u108 108),Z1789,Z1789⟩,⟨(R Z2835 u120 120),(R (R Z7715 u44 44) u108 108),(R Z2835 u120 120),(R Z2835 u120 120)⟩,(R Z4028 u72 72)⟩,⟨⟨Z1125,(R (R Z5305 u79 79) u112 112),Z1125,Z1125⟩,⟨(R u103 Z2022 103),Z6580,(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z3037,(R Z4312 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4702 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1382,Z5548,Z1382,Z1382⟩,⟨(R u45 Z2339 45),Z6957,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3455⟩,⟨⟨(R u65 Z440 65),(R Z4847 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1533 93),Z5788,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2616 113),(R (R Z7546 u44 44) u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3759⟩,⟨⟨(R Z932 u84 84),(R Z5181 u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1848,(R (R Z6208 u44 44) u108 108),Z1848,Z1848⟩,(R u113 Z2939 113),(R Z4134 u78 78)⟩,⟨⟨Z1164,(R Z5353 u84 84),Z1164,Z1164⟩,⟨(R u56 Z2050 56),(R (R Z6643 u44 44) u108 108),(R u56 Z2050 56),(R u56 Z2050 56)⟩,Z3080,Z4370⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4751 u72 72) u78 78) u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1417,(R Z5579 u112 112),Z1417,Z1417⟩,⟨(R u49 Z2492 49),(R (R Z7017 u44 44) u108 108),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3524⟩,⟨⟨Z529,(R Z4893 u72 72),Z529,Z529⟩,⟨(R u96 (R u80 Z1640 80) 96),Z5852,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨Z2731,Z7585,Z2731,Z2731⟩,Z3833⟩,⟨⟨Z997,(R Z5219 u79 79),Z997,Z997⟩,⟨(R u109 Z1906 109),Z6420,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2983,(R (R Z4190 u79 79) u84 84)⟩,⟨⟨Z1196,(R Z5401 u84 84),Z1196,Z1196⟩,⟨(R Z2184 u108 108),(R Z6736 u24 24),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3183,Z4419⟩⟩,⟨⟨⟨Z194,(R (R Z4781 u72 72) u79 79),Z194,Z194⟩,⟨(R u29 Z1469 29),(R Z5638 u112 112),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2521 113),(R (R Z7145 u44 44) u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3574⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5086 u78 78) u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1730,Z5980,Z1730,Z1730⟩,⟨(R Z2783 u120 120),(R (R (R Z7660 u24 24) u44 44) u108 108),(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3946⟩,⟨⟨(R u93 Z1076 93),(R Z5256 u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1962,(R Z6480 u24 24),Z1962,Z1962⟩,Z3000,(R Z4251 u79 79)⟩,⟨⟨Z1311,Z5441,Z1311,Z1311⟩,⟨(R u45 Z2297 45),(R (R (R Z6822 u24 24) u44 44) u108 108),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u64 Z3265 64),Z4502⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4656 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1357,Z5507,Z1357,Z1357⟩,⟨(R u109 Z2325 109),(R Z6889 u24 24),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3357⟩,⟨⟨Z317,(R (R Z4821 u72 72) u112 112),Z317,Z317⟩,⟨(R u93 Z1498 93),(R Z5701 u112 112),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2578 49),Z7495,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3675⟩,⟨⟨Z883,(R Z5155 u78 78),Z883,Z883⟩,⟨(R u103 Z1808 103),Z6092,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u64 (R u56 Z2845 56) 64),(R (R Z7734 u44 44) u108 108),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩,(R (R Z4032 u72 72) u112 112)⟩,⟨⟨Z1134,(R Z5312 u79 79),Z1134,Z1134⟩,⟨(R u103 Z2027 103),Z6608,(R u103 Z2027 103),(R u103 Z2027 103)⟩,Z3044,Z4342⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4706 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1401,(R Z5554 u112 112),Z1401,Z1401⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z6971 u24 24),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,Z3462⟩,⟨⟨Z459,(R Z4869 u72 72),Z459,Z459⟩,⟨(R u29 Z1565 29),(R Z5802 u112 112),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u56 Z2646 56),(R Z7569 u24 24),(R u56 Z2646 56),(R u56 Z2646 56)⟩,Z3773⟩,⟨⟨Z959,(R (R Z5186 u78 78) u112 112),Z959,Z959⟩,⟨Z1857,(R Z6355 u24 24),Z1857,Z1857⟩,Z2959,(R Z4143 u78 78)⟩,⟨⟨(R Z1172 u24 24),(R Z5362 u84 84),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z2110 109),Z6660,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R (R Z3101 u108 108) u128 128),Z4396⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4761 u72 72) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1438 u12 12) u32 32),Z5586,(R (R Z1438 u12 12) u32 32),(R (R Z1438 u12 12) u32 32)⟩,⟨(R u113 Z2508 113),(R Z7083 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3531⟩,⟨⟨(R u76 Z546 76),(R Z4901 u72 72),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5860,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u56 Z2749 56),Z7606,(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z3866⟩,⟨⟨Z1004,(R (R Z5230 u79 79) u112 112),Z1004,Z1004⟩,⟨Z1925,Z6428,Z1925,Z1925⟩,Z2987,(R Z4204 u79 79)⟩,⟨⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R Z5407 u84 84),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨(R Z2188 u108 108),(R Z6794 u24 24),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R Z3207 u128 128),Z4448⟩⟩,⟨⟨⟨Z244,(R (R (R Z4794 u72 72) u84 84) u112 112),Z244,Z244⟩,⟨(R u29 Z1477 29),(R Z5645 u112 112),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2528 49),Z7216,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3587⟩,⟨⟨(R Z693 u16 16),(R (R Z5097 u78 78) u112 112),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1750,(R (R Z6002 u44 44) u108 108),Z1750,Z1750⟩,⟨Z2787,(R (R (R Z7670 u24 24) u44 44) u108 108),Z2787,Z2787⟩,(R (R Z3986 u72 72) u84 84)⟩,⟨⟨Z1095,(R Z5279 u79 79),Z1095,Z1095⟩,⟨Z1971,Z6510,Z1971,Z1971⟩,Z3012,(R Z4260 u84 84)⟩,⟨⟨Z1323,Z5472,Z1323,Z1323⟩,⟨(R u45 Z2303 45),(R (R Z6832 u44 44) u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u64 Z3270 64),Z4508⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23131 ok23131)
