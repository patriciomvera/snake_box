import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s27156 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506559) (lf 127555697704974) (lf 57349)) (node (lf 134702322458773) (lf 900806792530427934) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973385289) (lf 138550545711156) (lf 5973385289) (lf 5973385289)) (node (lf 136905641205941) (lf 747687708499165220) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1215997189164187654) (lf 1144008874291871788) (lf 8707908119275567382548) (lf 1215997189164187654)) (node (lf 9224227824150015983770) (lf 9298023796645367906344) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17114587295) (lf 123158187999296) (lf 17114587295) (lf 17114587295)) (node (lf 1024123) (lf 1130537662458789992) (lf 1024123) (lf 1024123))) (node (node (lf 417827) (lf 1008918477656555596) (lf 972878685722574886) (lf 417827)) (node (lf 8412634141899923931268) (lf 7896071249239915102252) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577847527) (lf 9150548943038434689100) (lf 16577847527) (lf 16577847527)) (node (lf 3408159) (lf 972867685371379720) (lf 3408159) (lf 3408159))) (node (node (lf 59926403964941) (lf 6420223629252828135454) (lf 1044943972181082182) (lf 59926403964941)) (node (lf 1062970472097464516) (lf 864786791604420654) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9298240007368016167116) (lf 12349300744) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3391829) (lf 1044916484389896204) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1335443) (lf 918841536971112478) (lf 1071984262045827086) (lf 1335443)) (node (lf 101717107957911) (lf 123155906297886) (lf 101717107957911) (lf 101717107957911)) (node (lf 761931) (lf 8855301946572114755638) (lf 761931) (lf 761931)) (node (lf 69826975162455) (lf 11141341222) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 12080816274) (lf 12214255651) (lf 12349259798) (lf 12080816274)) (node (lf 16980091053) (lf 9298077839840896450600) (lf 16980091053) (lf 16980091053)) (node (lf 1990885) (lf 8855446067257749012544) (lf 1990885) (lf 1990885)) (node (lf 9335178535360133824700) (lf 16510050422) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 99517413499013) (lf 15033172035) (lf 8781695105466144456742) (lf 99517413499013)) (node (lf 1646665) (lf 7896125292435443646508) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205487591464) (lf 17046683732) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3391789) (lf 12348686344) (lf 3391789) (lf 3391789))) (node (node (lf 11142328850567594852390) (lf 94568603549726) (lf 15838576720) (lf 11142328850567594852390)) (node (lf 1728595) (lf 9298077843139431333934) (lf 1728595) (lf 1728595)) (node (lf 140203907735727) (lf 138005084798984) (lf 140203907735727) (lf 140203907735727)) (node (lf 3408225) (lf 972868784883023884) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13221798021) (lf 1144003926154002462) (lf 828752501322055700) (lf 13221798021)) (node (lf 136901614297269) (lf 9150666011339979096094) (lf 136901614297269) (lf 136901614297269)) (node (lf 1728715) (lf 123157516910646) (lf 1728715) (lf 1728715)) (node (lf 140204310323383) (lf 1130533261996294212) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 963870385950048390) (lf 13087801408) (lf 9003074039953478221846) (lf 963870385950048390)) (node (lf 17114325175) (lf 9298122875837170237480) (lf 17114325175) (lf 17114325175)) (node (lf 7047258149) (lf 136352864600136) (lf 7047258149) (lf 7047258149)) (node (lf 3293443) (lf 12348145672) (lf 3293443) (lf 3293443))) (node (node (lf 127005875298439) (lf 117660831105108) (lf 127555697705040) (lf 127005875298439)) (node (lf 57729259970569) (lf 1135001672419541036) (lf 57729259970569) (lf 57729259970569)) (node (lf 9150666052579047833768) (lf 1117010363385823316) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3440955) (lf 1071965570347876360) (lf 3440955) (lf 3440955))) (node (node (lf 1974441) (lf 9297942726354516951070) (lf 1974441) (lf 1974441)) (node (lf 1761367) (lf 9150593962542034059310) (lf 1761367) (lf 1761367)) (node (lf 1657386792662138960) (lf 138004547862540) (lf 1657386792662138960) (lf 1657386792662138960)) (node (lf 3244397) (lf 14496235532) (lf 3244397) (lf 3244397)))) (node (node (node (lf 108862792450183) (lf 819749701120606252) (lf 1071957876316946452) (lf 108862792450183)) (node (lf 417835) (lf 8264925063722461151272) (lf 417835) (lf 417835)) (node (lf 1024093) (lf 900825484228100160) (lf 1024093) (lf 1024093)) (node (lf 1693419988130267224) (lf 127553751547984) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 156136825651220) (lf 109956800512067) (lf 12349374500) (lf 156136825651220)) (node (lf 614467) (lf 7527082324569524437036) (lf 614467) (lf 614467)) (node (lf 15369543845) (lf 9372081006510169096264) (lf 15369543845) (lf 15369543845)) (node (lf 3195149) (lf 1044916484389896200) (lf 3195149) (lf 3195149))) (node (node (lf 12416524453) (lf 1117010366271782998) (lf 16376070260) (lf 12416524453)) (node (lf 1663051) (lf 7527082325669036064814) (lf 1663051) (lf 1663051)) (node (lf 62129722466349) (lf 9372062999808240975958) (lf 62129722466349) (lf 62129722466349)) (node (lf 3162439) (lf 15838576648) (lf 3162439) (lf 3162439))) (node (node (lf 11363716799950764785684) (lf 819741999237611550) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 9076798002144061571222) (lf 900818887158333492) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727597867109) (lf 85222083919892) (lf 68727597867109) (lf 68727597867109)) (node (lf 3473785) (lf 1071939182068416526) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 77978150488493595035746308) (lf 756694358199435294) (lf 108857020432398) (lf 77978150488493595035746308)) (node (lf 9002839869819446395028) (lf 9298059819944828796958) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8120901705) (lf 1080962874132299828) (lf 8120901705) (lf 8120901705)) (node (lf 1117027414004498612) (lf 1044925283906158628) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 14161191059) (lf 900818892459933748) (lf 134150351650836) (lf 14161191059)) (node (lf 532541) (lf 900812290088566824) (lf 532541) (lf 532541)) (node (lf 1585320401457348688) (lf 139650862661696) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2056435) (lf 1130534364192292972) (lf 2056435) (lf 2056435))) (node (node (lf 1466531) (lf 1135019267223158860) (lf 1107986674543935526) (lf 1466531)) (node (lf 56630687899719) (lf 9298023798844391161900) (lf 56630687899719) (lf 56630687899719)) (node (lf 16577781927) (lf 9150593979034708475980) (lf 16577781927) (lf 16577781927)) (node (lf 3178789) (lf 11006148616) (lf 3178789) (lf 3178789))) (node (node (lf 11068532857727317475340) (lf 7527028273677414498334) (lf 8560262136579375169606) (lf 11068532857727317475340)) (node (lf 1062970472097464516) (lf 9150449847353957941294) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9298226494919463764140) (lf 108862053597192) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3408215) (lf 747687700647411724) (lf 3408215) (lf 3408215)))) (node (node (node (lf 872488965) (lf 89620801552414) (lf 15972810766) (lf 872488965)) (node (lf 135802102669479) (lf 139648580960286) (lf 135802102669479) (lf 135802102669479)) (node (lf 1007711) (lf 8855337975369133785142) (lf 1007711) (lf 1007711)) (node (lf 140204444672243) (lf 118759605100632) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 3691241495) (lf 100061195821110) (lf 7969885235038023893014) (lf 3691241495)) (node (lf 4362592287) (lf 123156577386536) (lf 4362592287) (lf 4362592287)) (node (lf 1990887) (lf 9298239982621621616704) (lf 1990887) (lf 1990887)) (node (lf 14093884496544365527102) (lf 90162369495048) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8412490009117514285188) (lf 16107724912) (lf 130853024677926) (lf 8412490009117514285188)) (node (lf 40136939708425) (lf 9371864818334892130348) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835915977) (lf 138552827412566) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457327) (lf 130854232637448) (lf 3457327) (lf 3457327))) (node (node (lf 16040452263) (lf 8855211861385427648542) (lf 130856380121176) (lf 16040452263)) (node (lf 16309182611) (lf 123156980039726) (lf 16309182611) (lf 16309182611)) (node (lf 9372026984762366017710) (lf 2056200) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3514795) (lf 12348686348) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1543577607) (lf 810740302842593320) (lf 8781388850795878055956) (lf 1543577607)) (node (lf 136901614280873) (lf 9372062969021915398174) (lf 136901614280873) (lf 136901614280873)) (node (lf 1663131) (lf 139650191573046) (lf 1663131) (lf 1663131)) (node (lf 9372063017957968363702) (lf 13154607172) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 5972877333) (lf 963875884313002048) (lf 7305658340891777351716) (lf 5972877333)) (node (lf 9371810785588483047582) (lf 9298239969427482083368) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7852564549) (lf 1008916274136907848) (lf 7852564549) (lf 7852564549)) (node (lf 3449251) (lf 118753161494536) (lf 3449251) (lf 3449251))) (node (node (lf 8486322021408760414342) (lf 131954482479188) (lf 1507408) (lf 8486322021408760414342)) (node (lf 57730333745161) (lf 9298122878036193493036) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040960235) (lf 1117015860944044116) (lf 16040960235) (lf 16040960235)) (node (lf 3408193) (lf 129749620490248) (lf 3408193) (lf 3408193))) (node (node (lf 3691421747) (lf 7379508364282998194206) (lf 3691421747) (lf 3691421747)) (node (lf 65426780905495) (lf 9298276001523035996206) (lf 65426780905495) (lf 65426780905495)) (node (lf 16175194345) (lf 2056204) (lf 16175194345) (lf 16175194345)) (node (lf 3408241) (lf 15838576652) (lf 3408241) (lf 3408241)))) (node (node (node (lf 9740205152082650513412) (lf 900827139401121836) (lf 882786896194338836) (lf 9740205152082650513412)) (node (lf 1548459) (lf 810740297540993064) (lf 1548459) (lf 1548459)) (node (lf 1826911) (lf 9150485886046581620800) (lf 1826911) (lf 1826911)) (node (lf 136905775456473) (lf 138005219033168) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1288063580368977934) (lf 1080973869248479299) (lf 8560181053094384680996) (lf 1288063580368977934)) (node (lf 1663171) (lf 7084369473998944649260) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 131955086458956) (lf 7047274567) (lf 7047274567)) (node (lf 3211535) (lf 738672804676943880) (lf 3211535) (lf 3211535))) (node (node (lf 1044936279962468516) (lf 1135024762163740739) (lf 8560181070686570725444) (lf 1044936279962468516)) (node (lf 44535388921925) (lf 7084369475098456277038) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104396091627) (lf 9298276037806919712880) (lf 139104396091627) (lf 139104396091627)) (node (lf 3342663) (lf 90162369511436) (lf 3342663) (lf 3342663))) (node (node (lf 134702591025331) (lf 7379562407478526738462) (lf 134702591025331) (lf 134702591025331)) (node (lf 1777753) (lf 112162266251316) (lf 1777753) (lf 1777753)) (node (lf 68727329169461) (lf 10403086356) (lf 68727329169461) (lf 68727329169461)) (node (lf 3375485) (lf 891802890870751246) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1335429) (lf 783715955963707422) (lf 1107994367903711246) (lf 1335429)) (node (lf 65424633258023) (lf 7896125284738862252062) (lf 65424633258023) (lf 65424633258023)) (node (lf 136903762043081) (lf 8855446060660679245876) (lf 136903762043081) (lf 136903762043081)) (node (lf 66528440377431) (lf 101166211096614) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 172051) (lf 98966985932852) (lf 8781388851895389683734) (lf 172051)) (node (lf 8389107765) (lf 9298059825442386935848) (lf 8389107765) (lf 8389107765)) (node (lf 15101305049) (lf 1116998268757901376) (lf 15101305049) (lf 15101305049)) (node (lf 14020088513050675216444) (lf 1099009161364930670) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 29139809902597) (lf 1335380) (lf 972868784883367974) (lf 29139809902597)) (node (lf 127008023060679) (lf 900814489111822380) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454243881) (lf 9372026965513663807564) (lf 62129454243881) (lf 62129454243881)) (node (lf 3309861) (lf 972868784883023880) (lf 3309861) (lf 3309861))) (node (node (lf 15906218155) (lf 8264898036627138740254) (lf 130855172161606) (lf 15906218155)) (node (lf 62128917192781) (lf 900815588623450158) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826572574767) (lf 118757658394632) (lf 69826572574767) (lf 69826572574767)) (node (lf 3277145) (lf 90165322481676) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1409392645) (lf 963877533244899358) (lf 7231799298206673846292) (lf 1409392645)) (node (lf 7010591510958326464662) (lf 1116979577060229150) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810643) (lf 918834385179476022) (lf 1810643) (lf 1810643)) (node (lf 140204444672215) (lf 138005085356148) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 100615985488019) (lf 1135007169977540662) (lf 1044917583902015510) (lf 100615985488019)) (node (lf 8523341879) (lf 139649252048936) (lf 8523341879) (lf 8523341879)) (node (lf 1925315) (lf 918844280784126024) (lf 1925315) (lf 1925315)) (node (lf 1148555360443547838) (lf 5368807432) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 30239724216359) (lf 16912769148) (lf 972885284000301124) (lf 30239724216359)) (node (lf 57730333745223) (lf 131952938975276) (lf 57730333745223) (lf 57730333745223)) (node (lf 136904835899561) (lf 139653010145376) (lf 136904835899561) (lf 136904835899561)) (node (lf 3391797) (lf 972885277557686280) (lf 3391797) (lf 3391797))) (node (node (lf 1433769) (lf 7084333437505344225310) (lf 130857453863016) (lf 1433769)) (node (lf 48933972254741) (lf 139649654702126) (lf 48933972254741) (lf 48933972254741)) (node (lf 1144045712696983726) (lf 16845832204) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3260771) (lf 972885277557686284) (lf 3260771) (lf 3260771)))) (node (node (node (lf 2617368583) (lf 918841537642201128) (lf 8707610881700160389140) (lf 2617368583)) (node (lf 1116998273120764072) (lf 7527046293573482151976) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 6510321741) (lf 1144014369366638646) (lf 6510321741) (lf 6510321741)) (node (lf 9372058511608756486326) (lf 1044943975603830854) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 153937533648916) (lf 1135014321366990912) (lf 91270471270436) (lf 153937533648916)) (node (lf 175926223028284) (lf 6715398563727063498796) (lf 175926223028284) (lf 175926223028284)) (node (lf 16443580645) (lf 1144024264971288648) (lf 16443580645) (lf 16443580645)) (node (lf 3383707) (lf 675621309442588680) (lf 3383707) (lf 3383707))) (node (node (lf 57727112241189) (lf 138546787287107) (lf 1108004267937939544) (lf 57727112241189)) (node (lf 128107668906183) (lf 9298167914032467279916) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040943787) (lf 1135039055815114836) (lf 16040943787) (lf 16040943787)) (node (lf 3522881) (lf 655368) (lf 3522881) (lf 3522881))) (node (node (lf 16308953267) (lf 8264952079822667284510) (lf 16308953267) (lf 16308953267)) (node (lf 119311441748167) (lf 7527136372163099492404) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986913395) (lf 1269774) (lf 7986913395) (lf 7986913395)) (node (lf 3228021) (lf 747678904554258446) (lf 3228021) (lf 3228021)))) (node (node (node (lf 5167489035) (lf 94563637682220) (lf 8707754996888236507156) (lf 5167489035)) (node (lf 1564843) (lf 7896026211044618059816) (lf 1564843) (lf 1564843)) (node (lf 8523604055) (lf 7896125303430559924288) (lf 8523604055) (lf 8523604055)) (node (lf 136905641238713) (lf 1130531064315183192) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1581215) (lf 1144024264971190339) (lf 8560262117887677497380) (lf 1581215)) (node (lf 97926681079912863791333380) (lf 8264961094718503436332) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927719) (lf 963882476215369804) (lf 7449927719) (lf 7449927719)) (node (lf 3424537) (lf 972859988789870600) (lf 3424537) (lf 3424537))) (node (node (lf 11611234443) (lf 1117024659922944112) (lf 1062957271447371844) (lf 11611234443)) (node (lf 59928820162573) (lf 819750795330633774) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104396091621) (lf 16844423176) (lf 139104396091621) (lf 139104396091621)) (node (lf 3490125) (lf 118753161494540) (lf 3490125) (lf 3490125))) (node (node (lf 103916265447589) (lf 7896071241543333707806) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287348809) (lf 8855355988668131672116) (lf 53332287348809) (lf 53332287348809)) (node (lf 112434528969722038816768052) (lf 882790749182656534) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 3473789) (lf 11006148622) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1335431) (lf 900809546275553310) (lf 135247849717774) (lf 1335431)) (node (lf 11437512784544503578646) (lf 9298077834343338311710) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136354006221000) (lf 7527136373262611120182) (lf 136354006221000) (lf 136354006221000)) (node (lf 66528440148023) (lf 1044926383417786406) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 5704687637) (lf 1135006073083625524) (lf 891813891356016662) (lf 5704687637)) (node (lf 12953559221) (lf 7896125290236420390952) (lf 12953559221) (lf 12953559221)) (node (lf 942187) (lf 8855401031261475225664) (lf 942187) (lf 942187)) (node (lf 1139548161054703836) (lf 15973179502) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 88255274414891845003001860) (lf 14362001475) (lf 11140726822) (lf 88255274414891845003001860)) (node (lf 963880284776317062) (lf 9298059827641410191404) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 66527500509225) (lf 15033172052) (lf 66527500509225) (lf 66527500509225)) (node (lf 3227943) (lf 1107976775717404680) (lf 3227943) (lf 3227943))) (node (node (lf 1062952877763674276) (lf 6641602572536254922782) (lf 1062977062656868432) (lf 1062952877763674276)) (node (lf 1513271052884082760) (lf 918829987132964910) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 140203907735787) (lf 138004547862536) (lf 140203907735787) (lf 140203907735787)) (node (lf 3490139) (lf 11006148620) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630683653) (lf 1116979577060089886) (lf 8559964871516177481748) (lf 4630683653)) (node (lf 9076653869361651826838) (lf 8855401012569777553438) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827027) (lf 9150503894947532996662) (lf 1827027) (lf 1827027)) (node (lf 136905775308983) (lf 107762542051396) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 118209782210711) (lf 918841539252813888) (lf 8707836062781040951318) (lf 118209782210711)) (node (lf 12953575607) (lf 1116985074618368040) (lf 12953575607) (lf 12953575607)) (node (lf 1876069) (lf 13422461000) (lf 1876069) (lf 1876069)) (node (lf 3187075) (lf 98312) (lf 3187075) (lf 3187075))) (node (node (lf 88859811120685952352403462) (lf 17046683715) (lf 108863999836230) (lf 88859811120685952352403462)) (node (lf 57729796874309) (lf 963864884029325356) (lf 57729796874309) (lf 57729796874309)) (node (lf 9150666052579048063176) (lf 138555109113976) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3359031) (lf 108857020432392) (lf 3359031) (lf 3359031))) (node (node (lf 1417385) (lf 783713202218582046) (lf 134156257230956) (lf 1417385)) (node (lf 102762089264516544363790356) (lf 1144009971320127534) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856913489) (lf 16844980236) (lf 62129856913489) (lf 62129856913489)) (node (lf 3211625) (lf 1044943972181000204) (lf 3211625) (lf 3211625)))) (node (node (node (lf 4765048839) (lf 107213658685480) (lf 101165002522644) (lf 4765048839)) (node (lf 1007677) (lf 9150359772062875484200) (lf 1007677) (lf 1007677)) (node (lf 8389369941) (lf 8855446061760190873654) (lf 8389369941) (lf 8389369941)) (node (lf 66528440295513) (lf 1130537660177088582) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1269907) (lf 13423108168) (lf 1044936279626416164) (lf 1269907)) (node (lf 1581247) (lf 9150368781461153497132) (lf 1581247) (lf 1581247)) (node (lf 15906676933) (lf 9150593976835685220424) (lf 15906676933) (lf 15906676933)) (node (lf 3260681) (lf 882786895388639240) (lf 3260681) (lf 3260681))) (node (node (lf 1333122667058085896) (lf 139651063988308) (lf 15570763880) (lf 1333122667058085896)) (node (lf 127556839325892) (lf 9372026947921477763116) (lf 127556839325892) (lf 127556839325892)) (node (lf 68726792478797) (lf 1144052852273938516) (lf 68726792478797) (lf 68726792478797)) (node (lf 3227973) (lf 14496235528) (lf 3227973) (lf 3227973))) (node (node (lf 64324987412517) (lf 7084369466302363254814) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804250415255) (lf 8855301945472603127860) (lf 135804250415255) (lf 135804250415255)) (node (lf 9224480056519836713138) (lf 747682760227078164) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3309943) (lf 1071938082556772366) (lf 3309943) (lf 3309943)))) (node (node (node (lf 9887797121270128132100) (lf 1080971124496269356) (lf 1071938082557263892) (lf 9887797121270128132100)) (node (lf 1466523) (lf 7896071247040891846696) (lf 1466523) (lf 1466523)) (node (lf 17114603743) (lf 9298077853035035983936) (lf 17114603743) (lf 17114603743)) (node (lf 1121531563521933496) (lf 16846094424) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1335331) (lf 13691805772) (lf 127554355527716) (lf 1335331)) (node (lf 112713432342661) (lf 7379562415175108132908) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040927463) (lf 1135019264605585484) (lf 16040927463) (lf 16040927463)) (node (lf 3473693) (lf 10066509832) (lf 3473693) (lf 3473693))) (node (node (lf 15771984011) (lf 1144052854756982908) (lf 127556503011396) (lf 15771984011)) (node (lf 100344827939109294114947084) (lf 9297978763947629002798) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127590605) (lf 90170355646472) (lf 139104127590605) (lf 139104127590605)) (node (lf 3244369) (lf 738671705165299724) (lf 3244369) (lf 3244369))) (node (node (lf 134702591025317) (lf 9298023791147809767454) (lf 134702591025317) (lf 134702591025317)) (node (lf 8120901719) (lf 117659824472116) (lf 8120901719) (lf 8120901719)) (node (lf 136905641320629) (lf 1130533258909286422) (lf 136905641320629) (lf 136905641320629)) (node (lf 3383707) (lf 1044926379994693646) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 90117) (lf 89620801413150) (lf 1507342) (lf 90117)) (node (lf 6936804533563976614036) (lf 7896107270340352737310) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8120901717) (lf 139650057355316) (lf 8120901717) (lf 8120901717)) (node (lf 139104664461493) (lf 101166076878884) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1543675923) (lf 1144021519279570988) (lf 8781695095570539806740) (lf 1543675923)) (node (lf 1548349) (lf 9371810772940340330536) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 131954281152576) (lf 1843297) (lf 1843297)) (node (lf 1040507) (lf 1130538761970434152) (lf 1040507) (lf 1040507))) (node (node (lf 1351843) (lf 1008918479804039244) (lf 1044936279760633894) (lf 1351843)) (node (lf 1026930679425286276) (lf 8265006130714777223212) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911047) (lf 9298122895628379537484) (lf 16040911047) (lf 16040911047)) (node (lf 3440927) (lf 1044925280483049480) (lf 3440927) (lf 3440927))) (node (node (lf 59926403915789) (lf 6715371534432717832222) (lf 1062958370958999622) (lf 59926403915789)) (node (lf 120960038027460) (lf 7896071250339426730030) (lf 120960038027460) (lf 120960038027460)) (node (lf 9298240007368016167084) (lf 16845832200) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3424597) (lf 82468740972556) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597587) (lf 10940039198) (lf 15570108430) (lf 1597587)) (node (lf 105015777091751) (lf 131951999451166) (lf 105015777091751) (lf 105015777091751)) (node (lf 1007709) (lf 9371810780636921724982) (lf 1007709) (lf 1007709)) (node (lf 69826975031351) (lf 16845684774) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 98966046916740) (lf 12215148598) (lf 8560172038198548529174) (lf 98966046916740)) (node (lf 1564735) (lf 9371864816135868874792) (lf 1564735) (lf 1564735)) (node (lf 1876163) (lf 9150593972437638709312) (lf 1876163) (lf 1876163)) (node (lf 2089087) (lf 16846340214) (lf 2089087) (lf 2089087))) (node (node (lf 125906229502117) (lf 15033983072) (lf 127554489745446) (lf 125906229502117)) (node (lf 44535120453701) (lf 8265060173910305767468) (lf 44535120453701) (lf 44535120453701)) (node (lf 108807751488355205353373736) (lf 123159664394326) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3457325) (lf 118759604551688) (lf 3457325) (lf 3457325))) (node (node (lf 11745452199) (lf 774706002963824670) (lf 15972810832) (lf 11745452199)) (node (lf 5839167571) (lf 9371864819434403758126) (lf 5839167571) (lf 5839167571)) (node (lf 140203773485231) (lf 135250333057032) (lf 140203773485231) (lf 140203773485231)) (node (lf 3440993) (lf 1044926379994693644) (lf 3440993) (lf 3440993)))) (node (node (node (lf 107763146588293) (lf 1144001175226966046) (lf 7969732111551181389844) (lf 107763146588293)) (node (lf 136902151184567) (lf 9298239963929923944478) (lf 136902151184567) (lf 136902151184567)) (node (lf 2056403) (lf 131953610063926) (lf 2056403) (lf 2056403)) (node (lf 140204310192311) (lf 1071964473856475204) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 963870386419851398) (lf 105564055699520) (lf 129752439291926) (lf 963870386419851398)) (node (lf 12819226783) (lf 8855446054063609479208) (lf 12819226783) (lf 12819226783)) (node (lf 7852630117) (lf 138551887888456) (lf 7852630117) (lf 7852630117)) (node (lf 3318163) (lf 107756703039496) (lf 3318163) (lf 3318163))) (node (node (lf 6715398561535624495238) (lf 123158389325908) (lf 129754720993360) (lf 6715398561535624495238)) (node (lf 57730333810761) (lf 1144008871808499756) (lf 57730333810761) (lf 57730333810761)) (node (lf 9150666052578913616040) (lf 1135024762163740756) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3522875) (lf 13288128520) (lf 3522875) (lf 3522875))) (node (node (lf 1974465) (lf 9371729702649489375262) (lf 1974465) (lf 1974465)) (node (lf 65426915254343) (lf 9298167915131978907694) (lf 65426915254343) (lf 65426915254343)) (node (lf 1657386792527921232) (lf 138004682096652) (lf 1657386792527921232) (lf 1657386792527921232)) (node (lf 3162479) (lf 1071984262045827084) (lf 3162479) (lf 3162479)))) (node (node (node (lf 4899020807) (lf 819749694678155308) (lf 1098979474081218580) (lf 4899020807)) (node (lf 11585104751533025017898) (lf 7084360464600666636328) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 15101305037) (lf 7896107289032050409536) (lf 15101305037) (lf 15101305037)) (node (lf 136905775554793) (lf 138004279394384) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 156136825651212) (lf 963880277192015907) (lf 7305793448880598712356) (lf 156136825651212)) (node (lf 680003) (lf 98967589650476) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 13690896460) (lf 1892455) (lf 1892455)) (node (lf 3244301) (lf 1062930883167813640) (lf 3244301) (lf 3244301))) (node (node (lf 15637749925) (lf 1117010363385823299) (lf 16510287990) (lf 15637749925)) (node (lf 15772262603) (lf 98967723868206) (lf 15772262603) (lf 15772262603)) (node (lf 68726792429645) (lf 9150666047623862812768) (lf 68726792429645) (lf 68726792429645)) (node (lf 3211591) (lf 1108016358136594440) (lf 3211591) (lf 3211591))) (node (node (lf 11363716799950764670996) (lf 8264961087021922041886) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 9076770979996205891734) (lf 7896107282434980642868) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 68727597867093) (lf 972862741596012564) (lf 68727597867093) (lf 68727597867093)) (node (lf 3539321) (lf 10066509838) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1106053) (lf 774708756708950046) (lf 972886377069330446) (lf 1106053)) (node (lf 9002857884217955877012) (lf 9371846796239801221150) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103972048137830297584173128) (lf 8855401024664405458996) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 1135041812513980596) (lf 1071946881670430756) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12013723795) (lf 918841538447507508) (lf 828752501456273430) (lf 12013723795)) (node (lf 8389140541) (lf 7896107275837910876200) (lf 8389140541) (lf 8389140541)) (node (lf 1585320401457315920) (lf 963875879145603136) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 2056427) (lf 1130537662727225452) (lf 2056427) (lf 2056427))) (node (node (lf 1351717) (lf 1135019269370642508) (lf 12349390886) (lf 1351717)) (node (lf 12027736550504451858498) (lf 9371810775139363586092) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15503777959) (lf 9298167931624653324364) (lf 15503777959) (lf 15503777959)) (node (lf 3195173) (lf 101166210138120) (lf 3195173) (lf 3195173))) (node (node (lf 11068532865973856059404) (lf 92369580261406) (lf 118760544075846) (lf 11068532865973856059404)) (node (lf 129757137707204) (lf 9298023799943902789678) (lf 129757137707204) (lf 129757137707204)) (node (lf 9298240007367613317292) (lf 138001997414408) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3424599) (lf 101166075904012) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1409359877) (lf 86867056287774) (lf 6051207677487115059220) (lf 1409359877)) (node (lf 135802102669463) (lf 963857187447930910) (lf 135802102669463) (lf 135802102669463)) (node (lf 680011) (lf 9298059833138968330294) (lf 680011) (lf 680011)) (node (lf 136905775538391) (lf 127555698122856) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 5838725143) (lf 963870386754863158) (lf 8560181045397803286550) (lf 5838725143)) (node (lf 8523358271) (lf 131952670539816) (lf 8523358271) (lf 8523358271)) (node (lf 1892547) (lf 9372026958916594040896) (lf 1892547) (lf 1892547)) (node (lf 115457101795695841518534718) (lf 91262015340552) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8412526037914533249156) (lf 16644333688) (lf 134151559610406) (lf 8412526037914533249156)) (node (lf 48933703852103) (lf 11543412780) (lf 48933703852103) (lf 48933703852103)) (node (lf 136904835915945) (lf 139652339056726) (lf 136904835915945) (lf 136904835915945)) (node (lf 3277107) (lf 1507336) (lf 3277107) (lf 3277107))) (node (node (lf 1071961176664260774) (lf 9297933719155262193694) (lf 134154915053656) (lf 1071961176664260774)) (node (lf 1089988771729391762) (lf 131953073193006) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1080995317913796782) (lf 16844439564) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3539297) (lf 127555697704972) (lf 3539297) (lf 3539297)))) (node (node (node (lf 2617319431) (lf 900812295390167080) (lf 90169885884436) (lf 2617319431)) (node (lf 864792845495992488) (lf 9372080983420424912926) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 9224371956932425629850) (lf 1008906378532257846) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9372063017957968232630) (lf 13154345028) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 5972877321) (lf 963875879145463872) (lf 7969741127546529169444) (lf 5972877321)) (node (lf 1581121) (lf 9298275998224501112872) (lf 1581121) (lf 1581121)) (node (lf 7852564517) (lf 1080973869248577608) (lf 7852564517) (lf 7852564517)) (node (lf 3482023) (lf 127550328258568) (lf 3482023) (lf 3482023))) (node (node (lf 8486322024707295297670) (lf 136350381572180) (lf 1044953873154637912) (lf 8486322024707295297670)) (node (lf 99135754527527676485877828) (lf 9371909854331165917228) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906726091) (lf 1135030259721961556) (lf 15906726091) (lf 15906726091)) (node (lf 3440961) (lf 130849266335752) (lf 3440961) (lf 3440961))) (node (node (lf 92487031301390908245950482) (lf 7527082316872943042590) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 103366625961301253300994070) (lf 9372062977818008420398) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16175177961) (lf 85222083428366) (lf 16175177961) (lf 16175177961)) (node (lf 3457393) (lf 15972810764) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1006739467) (lf 918841537910636588) (lf 8560172037099036901396) (lf 1006739467)) (node (lf 1548443) (lf 8264952085320225423400) (lf 1548443) (lf 1548443)) (node (lf 6510338135) (lf 9371846814931498893376) (lf 6510338135) (lf 6510338135)) (node (lf 136905775456441) (lf 1269840) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1288081174635470870) (lf 1080973874818842696) (lf 8781541981979301953572) (lf 1288081174635470870)) (node (lf 1728707) (lf 100067101294636) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 136353133035596) (lf 7047274535) (lf 7047274535)) (node (lf 3244303) (lf 747680004065902600) (lf 3244303) (lf 3244303))) (node (node (lf 1400875) (lf 1144031964036055126) (lf 108864805060676) (lf 1400875)) (node (lf 42336231399437) (lf 7379517380278345973806) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127639757) (lf 9372081028500401651824) (lf 139104127639757) (lf 139104127639757)) (node (lf 3457353) (lf 91262015356940) (lf 3457353) (lf 3457353))) (node (node (lf 99517816152213) (lf 7527136360068471586846) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348821) (lf 918833285667848244) (lf 53332287348821) (lf 53332287348821)) (node (lf 112434676557187077582389332) (lf 16845537300) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3391869) (lf 972867685371379726) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1597573) (lf 810737553727979550) (lf 13288128526) (lf 1597573)) (node (lf 65424633159703) (lf 8265060166213724373022) (lf 65424633159703) (lf 65424633159703)) (node (lf 136904298930377) (lf 9150593965840568942644) (lf 136904298930377) (lf 136904298930377)) (node (lf 66528440377399) (lf 1130511269750145062) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 172037) (lf 963869287243235380) (lf 7969741119849947774998) (lf 172037)) (node (lf 499757) (lf 9371846801737359360040) (lf 499757) (lf 499757)) (node (lf 123709958095064) (lf 1135012667535818816) (lf 123709958095064) (lf 123709958095064)) (node (lf 14020088513050138345532) (lf 1130537662861443182) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 88253503491431971867082756) (lf 688195) (lf 1044926379995037734) (lf 88253503491431971867082756)) (node (lf 118210990497927) (lf 7896107278036934131756) (lf 118210990497927) (lf 118210990497927)) (node (lf 66528037642313) (lf 9298276018015710412876) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326245) (lf 1044926379994693640) (lf 3326245) (lf 3326245))) (node (node (lf 12684992677) (lf 8855193846986918133790) (lf 1044953867785797712) (lf 12684992677)) (node (lf 62128917192777) (lf 9298059828740921819182) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826438324271) (lf 138003205521416) (lf 69826438324271) (lf 69826438324271)) (node (lf 3359067) (lf 1044925280483049484) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2483134469) (lf 1080953531370700830) (lf 7305586274501646270484) (lf 2483134469)) (node (lf 9076653869361651925158) (lf 1134993975838146590) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810635) (lf 7896125297933001785398) (lf 1810635) (lf 1810635)) (node (lf 140204444672183) (lf 1507483) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 118208171532435) (lf 1144014371850010678) (lf 1062931982679932950) (lf 118208171532435)) (node (lf 4228243487) (lf 963862685006069800) (lf 4228243487) (lf 4228243487)) (node (lf 1925283) (lf 7896125307828606435400) (lf 1925283) (lf 1925283)) (node (lf 1148555359906676926) (lf 118753161478152) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 88858040197222780681601030) (lf 16912449603) (lf 1044942878038360132) (lf 88858040197222780681601030)) (node (lf 48933166964745) (lf 136350985551916) (lf 48933166964745) (lf 48933166964745)) (node (lf 136905372803273) (lf 136355548954736) (lf 136905372803273) (lf 136905372803273)) (node (lf 3424565) (lf 1044942872669356040) (lf 3424565) (lf 3424565))) (node (node (lf 1581231) (lf 7379481342685233922078) (lf 134155988795496) (lf 1581231)) (node (lf 64327403610133) (lf 963865983540953134) (lf 64327403610133) (lf 64327403610133)) (node (lf 1974385) (lf 107762541953036) (lf 1974385) (lf 1974385)) (node (lf 3309923) (lf 1044942872669356044) (lf 3309923) (lf 3309923)))) (node (node (node (lf 4764852231) (lf 11274616867) (lf 8781397857995132813332) (lf 4764852231)) (node (lf 516157) (lf 774711500521963560) (lf 516157) (lf 516157)) (node (lf 8389402717) (lf 8855401025763917086774) (lf 8389402717) (lf 8389402717)) (node (lf 2039929) (lf 1130531063107223622) (lf 2039929) (lf 2039929))) (node (node (lf 153937533648904) (lf 918844280247222307) (lf 882806693040783396) (lf 153937533648904)) (node (lf 175926223028284) (lf 7084333445201925619756) (lf 175926223028284) (lf 175926223028284)) (node (lf 15638241477) (lf 8855401035659521736776) (lf 15638241477) (lf 15638241477)) (node (lf 3178761) (lf 738671705165299720) (lf 3178761) (lf 3178761))) (node (node (lf 57727112241161) (lf 138551552344148) (lf 14497022040) (lf 57727112241161)) (node (lf 128107668906181) (lf 9371954890327439704108) (lf 128107668906181) (lf 128107668906181)) (node (lf 9224444023324234301610) (lf 1144046255204073556) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3547567) (lf 1044953867785797640) (lf 3547567) (lf 3547567))) (node (node (lf 16308920467) (lf 8855247890182446678046) (lf 16308920467) (lf 16308920467)) (node (lf 122610110881991) (lf 105565196386356) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577896691) (lf 2056206) (lf 16577896691) (lf 16577896691)) (node (lf 3277173) (lf 81369229328398) (lf 3277173) (lf 3277173)))) (node (node (node (lf 3020005381) (lf 107213927120940) (lf 972858889278717972) (lf 3020005381)) (node (lf 1564827) (lf 7527136365566029725736) (lf 1564827) (lf 1564827)) (node (lf 6376054815) (lf 8265060184905422045248) (lf 6376054815) (lf 6376054815)) (node (lf 136905641107641) (lf 1130533263338471512) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1843359) (lf 1144024269602144328) (lf 118758262374436) (lf 1843359)) (node (lf 97926681115941660810297348) (lf 8855256905078282829868) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986798663) (lf 1008918473160163404) (lf 7986798663) (lf 7986798663)) (node (lf 3375389) (lf 1044917583901540360) (lf 3375389) (lf 3375389))) (node (node (lf 15772000427) (lf 1135039060579942512) (lf 13153992772) (lf 15772000427)) (node (lf 59928551661581) (lf 7896026214343152943150) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823949) (lf 10401988616) (lf 132507057823949) (lf 132507057823949)) (node (lf 3539277) (lf 127550328258572) (lf 3539277) (lf 3539277))) (node (node (lf 103916265447573) (lf 8265006123018195828766) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526963769431) (lf 9298077846437966217268) (lf 66526963769431) (lf 66526963769431)) (node (lf 112434676543674628493180980) (lf 85222218137622) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 3506557) (lf 891803990382395406) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1597575) (lf 900806791725080606) (lf 655374) (lf 1597575)) (node (lf 11437512780695877238806) (lf 9371864810638310735902) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136354476007624) (lf 105565330604086) (lf 136354476007624) (lf 136354476007624)) (node (lf 69826975260759) (lf 1130531060959739942) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 5704687637) (lf 1135006070465912884) (lf 101165136740374) (lf 5704687637)) (node (lf 16980123837) (lf 8265060171711282511912) (lf 16980123837) (lf 16980123837)) (node (lf 106994141370981130044981282) (lf 9150548936441364922432) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1139548161054703804) (lf 16846274670) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 88255274414894044026257412) (lf 14362894422) (lf 8560262118987189125158) (lf 88255274414894044026257412)) (node (lf 1035937878814244998) (lf 9371846803936382615596) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 108807751488355205487820872) (lf 16107044948) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3309863) (lf 11140382728) (lf 3309863) (lf 3309863))) (node (node (lf 1433647) (lf 7084324430306089467934) (lf 1071984262045827152) (lf 1433647)) (node (lf 1513271053890756684) (lf 7896125293534955274286) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 132507192090799) (lf 130852286480392) (lf 132507192090799) (lf 132507192090799)) (node (lf 3539291) (lf 882796790993436684) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4630814725) (lf 1134996726899245086) (lf 8707538824106122330132) (lf 4630814725)) (node (lf 9076653868811560468630) (lf 9371909846634584522782) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827019) (lf 9371864823832450269238) (lf 1827019) (lf 1827019)) (node (lf 140204310421719) (lf 138001863278660) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 819742003734659206) (lf 12885426211) (lf 118757322850326) (lf 819742003734659206)) (node (lf 17114341567) (lf 1134999473396285480) (lf 17114341567) (lf 17114341567)) (node (lf 7315726437) (lf 117661166649416) (lf 7315726437) (lf 7315726437)) (node (lf 3195139) (lf 81365202747400) (lf 3195139) (lf 3195139))) (node (node (lf 127005875314855) (lf 17047249022) (lf 972886383511928902) (lf 127005875314855)) (node (lf 44535120437257) (lf 1008900880974118956) (lf 44535120437257) (lf 44535120437257)) (node (lf 9150666052579048063144) (lf 139654889193596) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3424567) (lf 972886377069330440) (lf 3424567) (lf 3424567))) (node (node (lf 1581229) (lf 7895990176750040891422) (lf 135255768875116) (lf 1581229)) (node (lf 102762974726248130400632852) (lf 8265105211006091182126) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129722695761) (lf 118757658394636) (lf 62129722695761) (lf 62129722695761)) (node (lf 3228009) (lf 1071965570347876364) (lf 3228009) (lf 3228009)))) (node (node (node (lf 11208417415) (lf 963862690173468712) (lf 972878684514615316) (lf 11208417415)) (node (lf 516147) (lf 6715398561528040243240) (lf 516147) (lf 516147)) (node (lf 761941) (lf 9371954895824997842998) (lf 761941) (lf 761941)) (node (lf 66528306077785) (lf 13288824902) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1269899) (lf 13422362691) (lf 1062950678135930916) (lf 1269899)) (node (lf 1581241) (lf 9297942734051098345516) (lf 1581241) (lf 1581241)) (node (lf 15906676901) (lf 9298239987019668127816) (lf 15906676901) (lf 15906676901)) (node (lf 3293449) (lf 891794094777597960) (lf 3293449) (lf 3293449))) (node (node (lf 1333122667058069512) (lf 1008923977362178134) (lf 1071986466035187820) (lf 1333122667058069512)) (node (lf 1044953874296258756) (lf 9372080991117006307372) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 68726792478765) (lf 9150593984532266614870) (lf 68726792478765) (lf 68726792478765)) (node (lf 3260741) (lf 1062977062656868360) (lf 3260741) (lf 3260741))) (node (node (lf 64324987297813) (lf 7379517371482252951582) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116066455) (lf 9371810779537410097204) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007157) (lf 101165472841748) (lf 2007157) (lf 2007157)) (node (lf 3408249) (lf 891795194289242126) (lf 3408249) (lf 3408249)))) (node (node (node (lf 25840603750411) (lf 1116987276527599660) (lf 9932767252) (lf 25840603750411)) (node (lf 2056371) (lf 8265006128515753967656) (lf 2056371) (lf 2056371)) (node (lf 15101321375) (lf 9371864829330008408128) (lf 15101321375) (lf 15101321375)) (node (lf 1121531563521802424) (lf 1130533264412213352) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 303139) (lf 112161125466188) (lf 129753378816036) (lf 303139)) (node (lf 125907840311429) (lf 7527136367765052981292) (lf 125907840311429) (lf 125907840311429)) (node (lf 16577798375) (lf 1144026463994544204) (lf 16577798375) (lf 16577798375)) (node (lf 3490077) (lf 747687700647411720) (lf 3490077) (lf 3490077))) (node (node (lf 8633859947400709554314) (lf 1144052852273938499) (lf 8781713136357328388164) (lf 8633859947400709554314)) (node (lf 100344827939107644646129676) (lf 7379562416274619760686) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104127590573) (lf 137999715434504) (lf 139104127590573) (lf 139104127590573)) (node (lf 3260753) (lf 882786895388639244) (lf 3260753) (lf 3260753))) (node (node (lf 134702591025301) (lf 9371810767442782191646) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287332425) (lf 123157382692916) (lf 53332287332425) (lf 53332287332425)) (node (lf 139104664576181) (lf 1098963531296833558) (lf 139104664576181) (lf 139104664576181)) (node (lf 3408255) (lf 1071947978161569806) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 90119) (lf 1335363) (lf 891820483057057806) (lf 90119)) (node (lf 9002857885867424759972) (lf 8855337962174994251806) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510288969) (lf 963869282075836468) (lf 6510288969) (lf 6510288969)) (node (lf 1135043461982863588) (lf 891802896575283236) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10134659219) (lf 11678277678) (lf 127553281785876) (lf 10134659219)) (node (lf 4362575925) (lf 7527172394363048755240) (lf 4362575925) (lf 4362575925)) (node (lf 12986944728738600517712) (lf 136352327729216) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2072827) (lf 15570526312) (lf 2072827) (lf 2072827))) (node (node (lf 1368227) (lf 1080976073842098252) (lf 1062950678270148646) (lf 1368227)) (node (lf 1026932878448541828) (lf 8855301941074556616748) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911015) (lf 9371909871923351961676) (lf 16040911015) (lf 16040911015)) (node (lf 3490079) (lf 1062939679260966920) (lf 3490079) (lf 3490079))) (node (node (lf 11068316684945203691532) (lf 7084306415907579953182) (lf 1107994367903793222) (lf 11068316684945203691532)) (node (lf 129756131049668) (lf 8265006131814288850990) (lf 129756131049668) (lf 129756131049668)) (node (lf 8855504637150434525356) (lf 107762541953032) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3539285) (lf 972859988789870604) (lf 3539285) (lf 3539285)))) (node (node (node (lf 7158066364012550996100) (lf 10603749406) (lf 15838576654) (lf 7158066364012550996100)) (node (lf 105015777091735) (lf 136350046027806) (lf 105015777091735) (lf 105015777091735)) (node (lf 778323) (lf 109963377180726) (lf 778323) (lf 778323)) (node (lf 65427854778423) (lf 138001864130628) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 12080816260) (lf 12214362166) (lf 8707745990788493377558) (lf 12080816260)) (node (lf 4362592311) (lf 11274977320) (lf 4362592311) (lf 4362592311)) (node (lf 1876131) (lf 9371954901322555981888) (lf 1876131) (lf 1876131)) (node (lf 14093884496544902529086) (lf 939622408) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 125906229436549) (lf 16107044899) (lf 129753513033766) (lf 125906229436549)) (node (lf 48933166964805) (lf 8855355984270085161004) (lf 48933166964805) (lf 48933166964805)) (node (lf 136905372803303) (lf 131955757547606) (lf 136905372803303) (lf 136905372803303)) (node (lf 3506477) (lf 127555697704968) (lf 3506477) (lf 3506477))) (node (node (lf 16040452267) (lf 7895981169550786134046) (lf 127557845188696) (lf 16040452267)) (node (lf 7718232147) (lf 11677630510) (lf 7718232147) (lf 7718232147)) (node (lf 140203773452463) (lf 138005219033096) (lf 140203773452463) (lf 140203773452463)) (node (lf 3473761) (lf 11140382732) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1105927) (lf 1144021518340046878) (lf 8560027921910960783380) (lf 1105927)) (node (lf 136901614297257) (lf 9372026940224896368670) (lf 136901614297257) (lf 136901614297257)) (node (lf 1728667) (lf 136351656640566) (lf 1728667) (lf 1728667)) (node (lf 135805189939383) (lf 1130537660042870852) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 7896026205551422750854) (lf 105558753960000) (lf 130851950936086) (lf 7896026205551422750854)) (node (lf 17114325167) (lf 9371954888128416448552) (lf 17114325167) (lf 17114325167)) (node (lf 7315693637) (lf 139651399532616) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 108856348885000) (lf 3350935) (lf 3350935))) (node (node (lf 8486322024707362447522) (lf 131952334995540) (lf 130854232637520) (lf 8486322024707362447522)) (node (lf 48933703852041) (lf 8265105209906579554348) (lf 48933703852041) (lf 48933703852041)) (node (lf 1925227) (lf 1144031961552699476) (lf 1925227) (lf 1925227)) (node (lf 3350935) (lf 118753162035208) (lf 3350935) (lf 3350935))) (node (node (lf 1080969475363537064) (lf 6715425577628246376478) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 48934106488855) (lf 9371954891426951331886) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507192107241) (lf 138005084798988) (lf 132507192107241) (lf 132507192107241)) (node (lf 3285391) (lf 15570108428) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2751537157) (lf 864785690750451747) (lf 12349243412) (lf 2751537157)) (node (lf 1564861) (lf 7379508369780556333096) (lf 1564861) (lf 1564861)) (node (lf 16980386013) (lf 8265042170506912530496) (lf 16980386013) (lf 16980386013)) (node (lf 136905775554777) (lf 138004682096720) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1279072875734794252) (lf 963880282359513160) (lf 7969876235535350530084) (lf 1279072875734794252)) (node (lf 1614019) (lf 8264952087519248678956) (lf 1614019) (lf 1614019)) (node (lf 7449944167) (lf 117661435084876) (lf 7449944167) (lf 7449944167)) (node (lf 3293453) (lf 1071938082556772360) (lf 3293453) (lf 3293453))) (node (node (lf 128105521160357) (lf 1117010368419266646) (lf 891820483728162884) (lf 128105521160357)) (node (lf 13758980235) (lf 7896017207143898185774) (lf 13758980235) (lf 13758980235)) (node (lf 68726792233005) (lf 9298240000213807661152) (lf 68726792233005) (lf 68726792233005)) (node (lf 3227975) (lf 15972810760) (lf 3227975) (lf 3227975))) (node (node (lf 101716973740197) (lf 9150404802561591132190) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061472918) (lf 8855337974269622157364) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727597867061) (lf 1044920335634071572) (lf 68727597867061) (lf 68727597867061)) (node (lf 3187075) (lf 747687700647411726) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138821) (lf 774706001822973982) (lf 1044943972181000206) (lf 1138821)) (node (lf 9002857885867424645268) (lf 112160789856286) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709622509769) (lf 9298122882434240004148) (lf 123709622509769) (lf 123709622509769)) (node (lf 2023543) (lf 11007123492) (lf 2023543) (lf 2023543))) (node (node (lf 7748434236364146507923) (lf 12080021539) (lf 7969732112650693017622) (lf 7748434236364146507923)) (node (lf 4094074925) (lf 8855337967672552390696) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401323098192) (lf 1008911876090396736) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 2072701) (lf 15838961772) (lf 2072701) (lf 2072701))) (node (node (lf 29140078370853) (lf 1144026466477916236) (lf 891803991053746214) (lf 29140078370853)) (node (lf 12027736542807803314182) (lf 7527172396562072010796) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9076870068535266164902) (lf 9371954907919625748556) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227941) (lf 891803990382395400) (lf 3227941) (lf 3227941))) (node (node (lf 11068532865973856010252) (lf 756691604454309918) (lf 8781695123058330501190) (lf 11068532865973856010252)) (node (lf 53331750395977) (lf 9371810776238875213870) (lf 53331750395977) (lf 53331750395977)) (node (lf 1957999) (lf 10402529288) (lf 1957999) (lf 1957999)) (node (lf 3490135) (lf 882795691481792524) (lf 3490135) (lf 3490135)))) (node (node (node (lf 2483101701) (lf 107212987596830) (lf 6124994653782087483412) (lf 2483101701)) (node (lf 135801968418967) (lf 1008893184392724510) (lf 135801968418967) (lf 135801968418967)) (node (lf 12765696389844770111562) (lf 9371846809433940754486) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 136905775538359) (lf 138004548485228) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 5838921751) (lf 1116992774085738550) (lf 108861718052886) (lf 5838921751)) (node (lf 4228309039) (lf 136350717116456) (lf 4228309039) (lf 4228309039)) (node (lf 1892515) (lf 9372081002112122585152) (lf 1892515) (lf 1892515)) (node (lf 1148555360443678942) (lf 12348129288) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 8412526040113556504708) (lf 16643981379) (lf 135251071254566) (lf 8412526040113556504708)) (node (lf 57729796874311) (lf 117659287601196) (lf 57729796874311) (lf 57729796874311)) (node (lf 136905372803301) (lf 131956428636256) (lf 136905372803301) (lf 136905372803301)) (node (lf 3309875) (lf 891820483057057800) (lf 3309875) (lf 3309875))) (node (node (lf 12953444525) (lf 9371720695450234617886) (lf 135254426697816) (lf 12953444525)) (node (lf 51133264076869) (lf 136351119769646) (lf 51133264076869) (lf 51133264076869)) (node (lf 1144046262788374702) (lf 85222083428364) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3162467) (lf 129754720993292) (lf 3162467) (lf 3162467)))) (node (node (node (lf 4764803079) (lf 900827139132686376) (lf 7969741118750436147220) (lf 4764803079)) (node (lf 1116998273120780468) (lf 7084324435803647606824) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1810525) (lf 1080963973643927606) (lf 1810525) (lf 1810525)) (node (lf 9150697582724241866934) (lf 16845930564) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5972860937) (lf 1135012670153392192) (lf 8707610890496253411364) (lf 5972860937)) (node (lf 175926223028284) (lf 9372062974519473537064) (lf 175926223028284) (lf 175926223028284)) (node (lf 6778560549) (lf 1117002666804412488) (lf 6778560549) (lf 6778560549)) (node (lf 3514795) (lf 130849265795080) (lf 3514795) (lf 3514795))) (node (node (lf 1384489) (lf 136347495596099) (lf 1062968271664152664) (lf 1384489)) (node (lf 119310502125765) (lf 8855446056262632734764) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906726059) (lf 1144037459110920276) (lf 15906726059) (lf 15906726059)) (node (lf 3473729) (lf 134148203872264) (lf 3473729) (lf 3473729))) (node (node (lf 12282405043) (lf 98966650126366) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151126) (lf 7084369478396991160372) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507124990184) (lf 90170355646478) (lf 132507124990184) (lf 132507124990184)) (node (lf 3482023) (lf 675621309442588686) (lf 3482023) (lf 3482023)))) (node (node (node (lf 111062084173963) (lf 11544059948) (lf 8707745989688981749780) (lf 111062084173963)) (node (lf 2056381) (lf 7084369471799921393704) (lf 2056381) (lf 2056381)) (node (lf 8523620447) (lf 112163071557696) (lf 8523620447) (lf 8523620447)) (node (lf 136905775325369) (lf 2056272) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1288081174635470862) (lf 1117002666804314179) (lf 108862657576996) (lf 1288081174635470862)) (node (lf 1613893) (lf 819749695819005996) (lf 1613893) (lf 1613893)) (node (lf 7986864231) (lf 138552156323916) (lf 7986864231) (lf 7986864231)) (node (lf 3375385) (lf 101165136265224) (lf 3375385) (lf 3375385))) (node (node (lf 3154485291) (lf 1144031961552699459) (lf 972885277557784644) (lf 3154485291)) (node (lf 59928820162629) (lf 7527091332868290822190) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127639725) (lf 9372081032898448162936) (lf 139104127639725) (lf 139104127639725)) (node (lf 3391821) (lf 108856348885004) (lf 3391821) (lf 3391821))) (node (node (lf 134702322573477) (lf 105563719991326) (lf 134702322573477) (lf 134702322573477)) (node (lf 66526426882133) (lf 7896125296833490157620) (lf 66526426882133) (lf 66526426882133)) (node (lf 112434676557187077582389300) (lf 738675561106538518) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 3416479) (lf 1044925280483049486) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1138823) (lf 810734798842003486) (lf 118753162035214) (lf 1138823)) (node (lf 11437260579116744491030) (lf 8855355976573503766558) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 123159866687688) (lf 9298167918430513791028) (lf 123159866687688) (lf 123159866687688)) (node (lf 69827109511255) (lf 1130512369261789222) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 434197) (lf 963869282075697204) (lf 8707610882799672016918) (lf 434197)) (node (lf 8389107757) (lf 112161460944936) (lf 8389107757) (lf 8389107757)) (node (lf 843877) (lf 1144019866924777536) (lf 843877) (lf 843877)) (node (lf 114852565098911132447113276) (lf 1108016360619688046) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88255274414894044227608610) (lf 1597524) (lf 1062940778772955174) (lf 88255274414894044227608610)) (node (lf 127007083520135) (lf 8265042159511796252716) (lf 127007083520135) (lf 127007083520135)) (node (lf 66528037642281) (lf 9372081008709192351820) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162407) (lf 1062940778772611080) (lf 3162407) (lf 3162407))) (node (node (lf 15906218149) (lf 9297915704756752678942) (lf 1108004263508508752) (lf 15906218149)) (node (lf 12396716473473078755400) (lf 9371846805035894243374) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 69826438291503) (lf 127553751547912) (lf 69826438291503) (lf 69826438291503)) (node (lf 3391835) (lf 1062939679260966924) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630618117) (lf 1080971123556745246) (lf 675621313334919188) (lf 4630618117)) (node (lf 9076653869361651925142) (lf 1144001175227105310) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056413) (lf 8265060179407863906358) (lf 2056413) (lf 2056413)) (node (lf 136905775440087) (lf 2056376) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 100615985488007) (lf 900825489529700416) (lf 1107967979624726550) (lf 100615985488007)) (node (lf 8523341871) (lf 1008898681950863400) (lf 8523341871) (lf 8523341871)) (node (lf 1990819) (lf 8855355999663247949896) (lf 1990819) (lf 1990819)) (node (lf 9408965512754617893054) (lf 127550328242184) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88859811084653856798556166) (lf 16913031292) (lf 1062957276547874884) (lf 88859811084653856798556166)) (node (lf 57729259986953) (lf 138550008840236) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803241) (lf 138554572243056) (lf 136905372803241) (lf 136905372803241)) (node (lf 3473717) (lf 1062957271447273480) (lf 3473717) (lf 3473717))) (node (node (lf 16174817455) (lf 7527055295275178770462) (lf 135255500439656) (lf 16174817455)) (node (lf 64327135043605) (lf 1008901980485746734) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946281) (lf 138001863180300) (lf 62129856946281) (lf 62129856946281)) (node (lf 3342691) (lf 13153894412) (lf 3342691) (lf 3342691)))) (node (node (node (lf 2617434119) (lf 11275624488) (lf 882806691967041556) (lf 2617434119)) (node (lf 499763) (lf 8264916056523206393896) (lf 499763) (lf 499763)) (node (lf 794717) (lf 9150548930943806783542) (lf 794717) (lf 794717)) (node (lf 66528440393833) (lf 1130533262130511942) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 153937533632520) (lf 918844280247222339) (lf 891813892295540772) (lf 153937533632520)) (node (lf 21475369022) (lf 95669054717996) (lf 21475369022) (lf 21475369022)) (node (lf 15638241445) (lf 9150548940839411433544) (lf 15638241445) (lf 15638241445)) (node (lf 3211529) (lf 747678904554258440) (lf 3211529) (lf 3211529))) (node (node (lf 57727112224777) (lf 139648916504660) (lf 1062977067757174888) (lf 57727112224777)) (node (lf 1044953874296258756) (lf 9150666019036560490540) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1941613) (lf 1135043453861691476) (lf 1941613) (lf 1941613)) (node (lf 3178821) (lf 1062968266563715080) (lf 3178821) (lf 3178821))) (node (node (lf 8929043885775664726162) (lf 9297969747952281223198) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804250415303) (lf 864790090139303988) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443662515) (lf 698140415546802196) (lf 16443662515) (lf 16443662515)) (node (lf 3309941) (lf 972858889278226446) (lf 3309941) (lf 3309941)))) (node (node (node (lf 5167489029) (lf 963864889196724268) (lf 1044916484390387732) (lf 5167489029)) (node (lf 2056383) (lf 105564391079976) (lf 2056383) (lf 2056383)) (node (lf 8523603999) (lf 8855355995265201438784) (lf 8523603999) (lf 8523603999)) (node (lf 136904835801273) (lf 1071975468972752984) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1843393) (lf 13690830883) (lf 8707908128071660404772) (lf 1843393)) (node (lf 97926681115943859833552900) (lf 9297978762848117375020) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986798631) (lf 1080976068271833164) (lf 7986798631) (lf 7986798631)) (node (lf 3391773) (lf 1062931982679457800) (lf 3391773) (lf 3391773))) (node (node (lf 11745452171) (lf 1135043456478969976) (lf 8560262135479863541828) (lf 11745452171)) (node (lf 100344827939109294114947140) (lf 8264961095818015064110) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104396091597) (lf 85222083428360) (lf 139104396091597) (lf 139104396091597)) (node (lf 3178833) (lf 114700) (lf 3178833) (lf 3178833))) (node (node (lf 134702859493557) (lf 8855301933377975222302) (lf 134702859493557) (lf 134702859493557)) (node (lf 6510288983) (lf 9371864822732938641460) (lf 6510288983) (lf 6510288983)) (node (lf 112434676557187076642734132) (lf 972862741730230294) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (node (lf 3539325) (lf 91264834125838) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1204363) (lf 900827138461597726) (lf 1044953867785797646) (lf 1204363)) (node (lf 11437512784544503480342) (lf 10603888670) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 778333) (lf 864791189650931766) (lf 778333) (lf 778333)) (node (lf 69826975260727) (lf 1130533259983028262) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 98966046916740) (lf 1144013272338382900) (lf 972878684648833046) (lf 98966046916740)) (node (lf 12685058221) (lf 8855355982071061905448) (lf 12685058221) (lf 12685058221)) (node (lf 1892581) (lf 9298122889031309770816) (lf 1892581) (lf 1892581)) (node (lf 1139548161054572732) (lf 16375832692) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 99517413531813) (lf 15033172003) (lf 118758396592166) (lf 99517413531813)) (node (lf 8486466154191170060422) (lf 112161729380396) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807456308923179341512744) (lf 16643981396) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3326247) (lf 107764488110088) (lf 3326247) (lf 3326247))) (node (node (lf 25841409253391) (lf 7379472335485979164702) (lf 15570108496) (lf 25841409253391)) (node (lf 1513271053890756680) (lf 8265060175009817395246) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 140203907735783) (lf 138004682096648) (lf 140203907735783) (lf 140203907735783)) (node (lf 3318163) (lf 891803990382395404) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074183301) (lf 1134993975838007326) (lf 8781325800401094754324) (lf 11074183301)) (node (lf 106115288719541) (lf 9150593953745941037086) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056415) (lf 12214501430) (lf 2056415) (lf 2056415)) (node (lf 140204310421687) (lf 1130522266879852612) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 963857191810515078) (lf 12886237248) (lf 8707908120375079010326) (lf 963857191810515078)) (node (lf 12819292335) (lf 8265105207707556298792) (lf 12819292335) (lf 12819292335)) (node (lf 7852597349) (lf 123158724870216) (lf 7852597349) (lf 7852597349)) (node (lf 3219847) (lf 90162369511432) (lf 3219847) (lf 3219847))) (node (node (lf 100617059360903) (lf 117658683621460) (lf 13289062470) (lf 100617059360903)) (node (lf 57730333745221) (lf 1080958476085788716) (lf 57730333745221) (lf 57730333745221)) (node (lf 8855486620552901755048) (lf 1008923970718318676) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3359035) (lf 1044943972181000200) (lf 3359035) (lf 3359035))) (node (node (lf 1974445) (lf 8264925058224903012382) (lf 135256305746036) (lf 1974445)) (node (lf 102762974708232082422267924) (lf 8855401021365870575662) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1657386792662171752) (lf 138003205521420) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3309929) (lf 127550328799244) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13355901063) (lf 1008913530189774888) (lf 1044936278552674324) (lf 13355901063)) (node (lf 516139) (lf 7084333443002902364200) (lf 516139) (lf 516139)) (node (lf 8389369933) (lf 7527172407557188288576) (lf 8389369933) (lf 8389369933)) (node (lf 1693419988264583256) (lf 13288562758) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 156134677839884) (lf 13423370312) (lf 1071957877390688292) (lf 156134677839884)) (node (lf 565315) (lf 9371729710346070769708) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 9372026963314640552008) (lf 16443547845) (lf 16443547845)) (node (lf 3326217) (lf 81369229328392) (lf 3326217) (lf 3326217))) (node (node (lf 12416524455) (lf 1080981569252753494) (lf 15839199340) (lf 12416524455)) (node (lf 127557845983430) (lf 7084360467899201519662) (lf 127557845983430) (lf 127557845983430)) (node (lf 68727060930637) (lf 9371954913417183887446) (lf 68727060930637) (lf 68727060930637)) (node (lf 3293509) (lf 1071984262045827080) (lf 3293509) (lf 3293509))) (node (node (lf 11363464594523139899412) (lf 7527091324072197799966) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 9076798002144061571270) (lf 7527172400960118521908) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727597867123) (lf 882790749048438804) (lf 68727597867123) (lf 68727597867123)) (node (lf 3424633) (lf 82468740972558) (lf 3424633) (lf 3424633)))) (node (node (node (lf 9961448981879698046982) (lf 1135001675037114412) (lf 8560262109091584475156) (lf 9961448981879698046982)) (node (lf 1400987) (lf 8855301938875533361192) (lf 1400987) (lf 1400987)) (node (lf 17114587351) (lf 12885590080) (lf 17114587351) (lf 17114587351)) (node (lf 1121531562716496056) (lf 1071984265065775208) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 319523) (lf 112155823800387) (lf 130852890460196) (lf 319523)) (node (lf 1026932878649893058) (lf 105564659515436) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15638257863) (lf 8265105227498765598796) (lf 15638257863) (lf 15638257863)) (node (lf 3522845) (lf 101166075904008) (lf 3522845) (lf 3522845))) (node (node (lf 1417261) (lf 1144052856904466556) (lf 129755526299716) (lf 1417261)) (node (lf 130305886871749) (lf 7527136368864564609070) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307497500845) (lf 91269867290632) (lf 130307497500845) (lf 130307497500845)) (node (lf 3293521) (lf 81369229328396) (lf 3293521) (lf 3293521))) (node (node (lf 103915996881045) (lf 7527172388865490616350) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526963769429) (lf 131953475846196) (lf 66526963769429) (lf 66526963769429)) (node (lf 139104933028069) (lf 1107970730551590934) (lf 139104933028069) (lf 139104933028069)) (node (lf 3441023) (lf 1107976775717404686) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 548875) (lf 136350381572163) (lf 107757508788238) (lf 548875)) (node (lf 9002857885867424759956) (lf 9150485867354883948574) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8120967257) (lf 1008905279020630068) (lf 8120967257) (lf 8120967257)) (node (lf 9298276040563618513076) (lf 972867689868099620) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12013707411) (lf 819754099167117364) (lf 129752305074196) (lf 12013707411)) (node (lf 4362575917) (lf 109962437656616) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401457348696) (lf 138551351017536) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2089211) (lf 16846225512) (lf 2089211) (lf 2089211))) (node (node (lf 1400995) (lf 1117004870861127756) (lf 1071957877524906022) (lf 1400995)) (node (lf 1630279) (lf 9150449846254446313516) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 8855446073854818779212) (lf 16577781959) (lf 16577781959)) (node (lf 3522847) (lf 1071946878649925640) (lf 3522847) (lf 3522847))) (node (node (lf 11068532865973856059428) (lf 7379454321087469649950) (lf 13288210502) (lf 11068532865973856059428)) (node (lf 129757137707210) (lf 8855301942174068244526) (lf 129757137707210) (lf 129757137707210)) (node (lf 9298240007368015970476) (lf 138001863180296) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3359063) (lf 1044917583901540364) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1089541) (lf 13087522846) (lf 1108016358136594446) (lf 1089541)) (node (lf 101717107859607) (lf 138549069316126) (lf 101717107859607) (lf 101717107859607)) (node (lf 778315) (lf 7896107283534492270646) (lf 778315) (lf 778315)) (node (lf 113038991888536552793096246) (lf 138001998348358) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1237015) (lf 13087719478) (lf 891795194960723990) (lf 1237015)) (node (lf 4362592303) (lf 117659019165736) (lf 4362592303) (lf 4362592303)) (node (lf 1925351) (lf 9150666030031676768320) (lf 1925351) (lf 1925351)) (node (lf 14093884496544902398014) (lf 81365202731016) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8412526040113757855906) (lf 16107462768) (lf 9076870032243798425638) (lf 8412526040113757855906)) (node (lf 57729259987013) (lf 9150503889449974857772) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789404873) (lf 136353804124246) (lf 132506789404873) (lf 132506789404873)) (node (lf 3359023) (lf 129754720993288) (lf 3359023) (lf 3359023))) (node (node (lf 12819226791) (lf 8264916051025648255006) (lf 129756868477016) (lf 12819226791)) (node (lf 16309215443) (lf 117659421818926) (lf 16309215443) (lf 16309215443)) (node (lf 1144046262788374758) (lf 1269768) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3490145) (lf 107764488110092) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1006706695) (lf 878296496611885096) (lf 8707601874500905631764) (lf 1006706695)) (node (lf 136902151184565) (lf 9298275992726942973982) (lf 136902151184565) (lf 136902151184565)) (node (lf 2056395) (lf 138550679928886) (lf 2056395) (lf 2056395)) (node (lf 9372063017957968363734) (lf 1130538759554515012) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1543675913) (lf 107215269298240) (lf 828753601907441700) (lf 1543675913)) (node (lf 17114325151) (lf 9150666016837537234984) (lf 17114325151) (lf 17114325151)) (node (lf 7315693605) (lf 963880277192114248) (lf 7315693605) (lf 7315693605)) (node (lf 3416479) (lf 5368823816) (lf 3416479) (lf 3416479))) (node (node (lf 8486285992611741450374) (lf 131948912214083) (lf 134152767570000) (lf 8486285992611741450374)) (node (lf 57729796874249) (lf 9150548925446248644652) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449976939) (lf 1080987063388209236) (lf 7449976939) (lf 7449976939)) (node (lf 3375425) (lf 127550328799240) (lf 3375425) (lf 3375425))) (node (node (lf 1466419) (lf 7084360459103108497438) (lf 1466419) (lf 1466419)) (node (lf 65426915254295) (lf 9372026949020989390894) (lf 65426915254295) (lf 65426915254295)) (node (lf 16175194349) (lf 1269772) (lf 16175194349) (lf 16175194349)) (node (lf 3309935) (lf 1071986461069115404) (lf 3309935) (lf 3309935)))) (node (node (node (lf 4899282953) (lf 878307491996762156) (lf 7305793440084505690132) (lf 4899282953)) (node (lf 1548467) (lf 7527082322370501181480) (lf 1548467) (lf 1548467)) (node (lf 16980353229) (lf 8855337980866691924032) (lf 16980353229) (lf 16980353229)) (node (lf 136905775554745) (lf 138005084799056) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1302559) (lf 963880277192015939) (lf 8560172045895129923620) (lf 1302559)) (node (lf 1630403) (lf 9297969755648862617644) (lf 1630403) (lf 1630403)) (node (lf 7986815079) (lf 123158993305676) (lf 7986815079) (lf 7986815079)) (node (lf 3326221) (lf 1107966880112607240) (lf 3326221) (lf 3326221))) (node (node (lf 15637881001) (lf 1135024764781297750) (lf 7969885260326791331908) (lf 15637881001)) (node (lf 1679437) (lf 8264952088618760306734) (lf 1679437) (lf 1679437)) (node (lf 110016824868412175078228012) (lf 9372063005305799114848) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3293511) (lf 81365202747404) (lf 3293511) (lf 3293511))) (node (node (lf 101716973740181) (lf 9371765731446508404766) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798001593970114710) (lf 9371846808334429126708) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528305913909) (lf 1071941933398343700) (lf 66528305913909) (lf 66528305913909)) (node (lf 3219847) (lf 101166075904014) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204357) (lf 878296495940796446) (lf 1071965570347876366) (lf 1204357)) (node (lf 1499191) (lf 918821191039942686) (lf 1499191) (lf 1499191)) (node (lf 136904298930391) (lf 9371909858729212428340) (lf 136904298930391) (lf 136904298930391)) (node (lf 69827109511283) (lf 16845668388) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1220629) (lf 12080930868) (lf 8707601875600417259542) (lf 1220629)) (node (lf 499765) (lf 9150485872852442087464) (lf 499765) (lf 499765)) (node (lf 15101321433) (lf 1080969471202066496) (lf 15101321433) (lf 15101321433)) (node (lf 14020088513050675347516) (lf 16846258284) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 24741763391493) (lf 1144026468625399884) (lf 8781541983078813581350) (lf 24741763391493)) (node (lf 98531217821732469624815622) (lf 109962706092076) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 9298239989218691383372) (lf 1908841) (lf 1908841)) (node (lf 3260709) (lf 91264834125832) (lf 3260709) (lf 3260709))) (node (node (lf 11611234469) (lf 7895963155152276619294) (lf 127556637229126) (lf 11611234469)) (node (lf 62127843418185) (lf 109962840309806) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826572574823) (lf 16844980232) (lf 69826572574823) (lf 69826572574823)) (node (lf 3539287) (lf 891802890870751244) (lf 3539287) (lf 3539287)))) (node (node (node (lf 4630585349) (lf 963859941058854942) (lf 828744804740546580) (lf 4630585349)) (node (lf 135801968320663) (lf 1080950779504394270) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827037) (lf 112162400469046) (lf 1827037) (lf 1827037)) (node (lf 140204444672231) (lf 130854233006190) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 47832447049751) (lf 1135007172595253302) (lf 972859988790345750) (lf 47832447049751)) (node (lf 4228309023) (lf 138549740404776) (lf 4228309023) (lf 4228309023)) (node (lf 1990891) (lf 112163608428616) (lf 1990891) (lf 1990891)) (node (lf 1148555360443678910) (lf 108856348868616) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1368103) (lf 16644595832) (lf 107764488208452) (lf 1368103)) (node (lf 44535120453641) (lf 123156845821996) (lf 44535120453641) (lf 44535120453641)) (node (lf 136904835899593) (lf 138553498501216) (lf 136904835899593) (lf 136904835899593)) (node (lf 3375413) (lf 107757508788232) (lf 3375413) (lf 3375413))) (node (node (lf 1433773) (lf 6715398556030482104350) (lf 9076870068527682142312) (lf 1433773)) (node (lf 64327403610181) (lf 138550143057966) (lf 64327403610181) (lf 64327403610181)) (node (lf 1144046262788341934) (lf 90170355646476) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3195235) (lf 1507340) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1543626759) (lf 918826688060915747) (lf 8560036929110215540756) (lf 1543626759)) (node (lf 1116998273120780456) (lf 7379472340983537303592) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 6510321749) (lf 1116992771199762486) (lf 6510321749) (lf 6510321749)) (node (lf 9372063017957162926262) (lf 138001997496390) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1261056275651919880) (lf 1135012667535679552) (lf 8781397866791225835556) (lf 1261056275651919880)) (node (lf 175926223028284) (lf 6641611587432091074604) (lf 175926223028284) (lf 175926223028284)) (node (lf 15906709733) (lf 1135017065582329928) (lf 15906709733) (lf 15906709733)) (node (lf 3547567) (lf 114696) (lf 3547567) (lf 3547567))) (node (node (lf 22542605918217) (lf 138549404860500) (lf 1071975470918910040) (lf 22542605918217)) (node (lf 128106595147973) (lf 9150593961442522431532) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943819) (lf 1117024657037197396) (lf 16040943819) (lf 16040943819)) (node (lf 3506497) (lf 135247849717768) (lf 3506497) (lf 3506497))) (node (node (lf 16308936883) (lf 810734799982854174) (lf 16308936883) (lf 16308936883)) (node (lf 103367511432038939215052822) (lf 7527091336166825705524) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1990771) (lf 127553751547918) (lf 1990771) (lf 1990771)) (node (lf 3178869) (lf 738671705165299726) (lf 3178869) (lf 3178869)))) (node (node (node (lf 3020005387) (lf 94568939421740) (lf 891794095449096212) (lf 3020005387)) (node (lf 1564851) (lf 7379517376979811090472) (lf 1564851) (lf 1564851)) (node (lf 6510338079) (lf 918839882737614912) (lf 6510338079) (lf 6510338079)) (node (lf 136905641238745) (lf 1044953871208480856) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 999903581552459926) (lf 1135017065582231619) (lf 11006509092) (lf 999903581552459926)) (node (lf 46734412161093) (lf 7896026213243641315372) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927751) (lf 139651667968076) (lf 7449927751) (lf 7449927751)) (node (lf 3408153) (lf 82468740972552) (lf 3408153) (lf 3408153))) (node (node (lf 11745468587) (lf 1117015865977405536) (lf 1044942872669454404) (lf 11745468587)) (node (lf 44535388872717) (lf 100067235512366) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307900154029) (lf 10401972232) (lf 130307900154029) (lf 130307900154029)) (node (lf 3457357) (lf 5368823820) (lf 3457357) (lf 3457357))) (node (node (lf 134702322573461) (lf 864777995511398430) (lf 134702322573461) (lf 134702322573461)) (node (lf 5973401685) (lf 8265060178308352278580) (lf 5973401685) (lf 5973401685)) (node (lf 112434676557187077582258228) (lf 101165472858134) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (node (lf 3441021) (lf 1071946878649925646) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1204359) (lf 819744752982736926) (lf 127550328799246) (lf 1204359)) (node (lf 11437512784544503578662) (lf 9150503881753393463326) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136354476007638) (lf 9371954894725486215220) (lf 136354476007638) (lf 136354476007638)) (node (lf 69827109511223) (lf 972868789379727398) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 696341) (lf 1116991674574110772) (lf 8781397859094644441110) (lf 696341)) (node (lf 1024061) (lf 918826688598081576) (lf 1024061) (lf 1024061)) (node (lf 942181) (lf 8265105220901695832128) (lf 942181) (lf 942181)) (node (lf 139104664527037) (lf 1130538762373087342) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 88255274378863047984037892) (lf 14362632278) (lf 1071947978161913894) (lf 88255274378863047984037892)) (node (lf 1035945575462789314) (lf 8855337969871575646252) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 62129453998121) (lf 14362001492) (lf 62129453998121) (lf 62129453998121)) (node (lf 3211559) (lf 1071947978161569800) (lf 3211559) (lf 3211559))) (node (node (lf 15906349229) (lf 6420241643651337650206) (lf 14496235600) (lf 15906349229)) (node (lf 1513262256791060552) (lf 112161863598126) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 13503521126143666995246) (lf 138004279394312) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3440987) (lf 1071946878649925644) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2483200005) (lf 1116982328389730334) (lf 7969669061156398088212) (lf 2483200005)) (node (lf 9076626847213796245654) (lf 8265105202209998159902) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810587) (lf 8855355989767643299894) (lf 1810587) (lf 1810587)) (node (lf 136905775440055) (lf 1130512371275055172) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 118208171532423) (lf 918839882200645667) (lf 10066984982) (lf 118208171532423)) (node (lf 8523341855) (lf 1080956277062533160) (lf 8523341855) (lf 8523341855)) (node (lf 8929278100447367282850) (lf 9298077857433082495048) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162371) (lf 130849265778696) (lf 3162371) (lf 3162371))) (node (node (lf 88859811120682653817520134) (lf 17046986878) (lf 13154844740) (lf 88859811120682653817520134)) (node (lf 48933703852101) (lf 139649520484396) (lf 48933703852101) (lf 48933703852101)) (node (lf 136904835670185) (lf 139654083887216) (lf 136904835670185) (lf 136904835670185)) (node (lf 3506485) (lf 13153894408) (lf 3506485) (lf 3506485))) (node (node (lf 1974447) (lf 95668115193886) (lf 130857722298476) (lf 1974447)) (node (lf 102762974726248130400632900) (lf 1135002771931168814) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856946257) (lf 10402529292) (lf 62129856946257) (lf 62129856946257)) (node (lf 3178857) (lf 108857020432396) (lf 3178857) (lf 3178857)))) (node (node (node (lf 4764917767) (lf 92369916166184) (lf 891813891221798932) (lf 4764917767)) (node (lf 499755) (lf 8855211866882985787432) (lf 499755) (lf 499755)) (node (lf 6241820749) (lf 9371909859828724056118) (lf 6241820749) (lf 6241820749)) (node (lf 66528440393817) (lf 1130534361642156102) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1302683) (lf 918844288233209928) (lf 972878685588357156) (lf 1302683)) (node (lf 21475369020) (lf 8264925065921484406828) (lf 21475369020) (lf 21475369020)) (node (lf 16443613413) (lf 9298122893429356281928) (lf 16443613413) (lf 16443613413)) (node (lf 3227913) (lf 101165002031112) (lf 3227913) (lf 3227913))) (node (node (lf 1333122667058085924) (lf 139646433132611) (lf 1071984267011932264) (lf 1333122667058085924)) (node (lf 118760746303684) (lf 9298239971626505338924) (lf 118760746303684) (lf 118760746303684)) (node (lf 68727060930667) (lf 1144050653250650196) (lf 68727060930667) (lf 68727060930667)) (node (lf 3195205) (lf 1071975465952673800) (lf 3195205) (lf 3195205))) (node (node (lf 1482805) (lf 9371756724247253647390) (lf 1482805) (lf 1482805)) (node (lf 119311441649815) (lf 8265006135112823734324) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577880243) (lf 738675560972320788) (lf 16577880243) (lf 16577880243)) (node (lf 3252619) (lf 1044916484389896206) (lf 3252619) (lf 3252619)))) (node (node (node (lf 5167751181) (lf 1008900880973791267) (lf 1062930883168305172) (lf 5167751181)) (node (lf 1466539) (lf 864783493069537320) (lf 1466539) (lf 1466539)) (node (lf 15101321431) (lf 9150503900445091135552) (lf 15101321431) (lf 15101321431)) (node (lf 1121531563521933528) (lf 14496522328) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 15033958558) (lf 13690830915) (lf 8781695104366632828964) (lf 15033958558)) (node (lf 125907840344261) (lf 9371765739143089799212) (lf 125907840344261) (lf 125907840344261)) (node (lf 6912794663) (lf 1117004865827668044) (lf 6912794663) (lf 6912794663)) (node (lf 3440925) (lf 1071939182068416520) (lf 3440925) (lf 3440925))) (node (node (lf 15772016811) (lf 1144050655733727352) (lf 118760409858116) (lf 15772016811)) (node (lf 100344237589254090412032012) (lf 8855256906177794457646) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104396091565) (lf 85222217662472) (lf 139104396091565) (lf 139104396091565)) (node (lf 3211601) (lf 675621309442588684) (lf 3211601) (lf 3211601))) (node (node (lf 101716973625493) (lf 9150449838557864919070) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973401673) (lf 12080283700) (lf 5973401673) (lf 5973401673)) (node (lf 139104933028083) (lf 1044920335768289302) (lf 139104933028083) (lf 139104933028083)) (node (lf 3359103) (lf 972868784883023886) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1597579) (lf 918821190502735902) (lf 14496235534) (lf 1597579)) (node (lf 101717107957927) (lf 117658348077086) (lf 101717107957927) (lf 101717107957927)) (node (lf 761939) (lf 8265006136212335362102) (lf 761939) (lf 761939)) (node (lf 65428660084791) (lf 1071947981182058534) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 10000416900) (lf 918834390481076278) (lf 1062950677196406806) (lf 10000416900)) (node (lf 16980091061) (lf 9150503887250951602216) (lf 16980091061) (lf 16980091061)) (node (lf 1925349) (lf 9371909865326282195008) (lf 1925349) (lf 1925349)) (node (lf 1139548160517701820) (lf 16846323828) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 125906229469349) (lf 15033720928) (lf 8707908129171172032550) (lf 125906229469349)) (node (lf 1035945575395639430) (lf 918828887621337132) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108807751456828358694338600) (lf 16912449620) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3457321) (lf 108863999754248) (lf 3457321) (lf 3457321))) (node (node (lf 61026049777679) (lf 7527046288075924013086) (lf 1071986461069115472) (lf 61026049777679)) (node (lf 12396716473473078755400) (lf 9150503890549486485550) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507192058031) (lf 134150821412872) (lf 132507192058031) (lf 132507192058031)) (node (lf 3375457) (lf 91264834125836) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13221666949) (lf 1135014319085289502) (lf 6125057704176870785044) (lf 13221666949)) (node (lf 101717107974313) (lf 9371954882630858309662) (lf 101717107974313) (lf 101717107974313)) (node (lf 1826971) (lf 117659958689846) (lf 1826971) (lf 1826971)) (node (lf 140204310323415) (lf 1130531062973005892) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 963870386419851410) (lf 12885450816) (lf 127553416003606) (lf 963870386419851410)) (node (lf 12819292319) (lf 8855401018067335692328) (lf 12819292319) (lf 12819292319)) (node (lf 7047258181) (lf 131954818023496) (lf 7047258181) (lf 7047258181)) (node (lf 3227907) (lf 91262015356936) (lf 3227907) (lf 3227907))) (node (node (lf 127005875364007) (lf 117653516222531) (lf 118759604551760) (lf 127005875364007)) (node (lf 48933166948361) (lf 1116987273641623596) (lf 48933166948361) (lf 48933166948361)) (node (lf 9150634525732254580904) (lf 1080981565829988436) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3391803) (lf 1062958370958917640) (lf 3391803) (lf 3391803))) (node (node (lf 1581225) (lf 8855220868584682405918) (lf 1581225) (lf 1581225)) (node (lf 102762974726248130400518164) (lf 8855446057362144362542) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1657386792662171728) (lf 138004279394316) (lf 1657386792662171728) (lf 1657386792662171728)) (node (lf 3342697) (lf 655372) (lf 3342697) (lf 3342697)))) (node (node (node (lf 13356032135) (lf 1135014319756378152) (lf 1062950677062189076) (lf 13356032135)) (node (lf 1007679) (lf 95668786282536) (lf 1007679) (lf 1007679)) (node (lf 761933) (lf 109964048269376) (lf 761933) (lf 761933)) (node (lf 1693419988264484952) (lf 16845946950) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 156136825323532) (lf 109962102210632) (lf 1098979475154960420) (lf 156136825323532)) (node (lf 581699) (lf 7084360466799689891884) (lf 581699) (lf 581699)) (node (lf 16443547813) (lf 9298276015816687157320) (lf 16443547813) (lf 16443547813)) (node (lf 3178765) (lf 972858889278226440) (lf 3178765) (lf 3178765))) (node (node (lf 15637749927) (lf 1080981571400237142) (lf 15973417070) (lf 15637749927)) (node (lf 127557845983428) (lf 7379508373079091216430) (lf 127557845983428) (lf 127557845983428)) (node (lf 68727060930605) (lf 9372026971011221946454) (lf 68727060930605) (lf 68727060930605)) (node (lf 3342661) (lf 15570108424) (lf 3342661) (lf 3342661))) (node (node (lf 11363716799950764785700) (lf 100066161770526) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 8191327264458147414166) (lf 109963242962996) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727329415221) (lf 891797948303196180) (lf 68727329415221) (lf 68727329415221)) (node (lf 3449251) (lf 972859988789870606) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1215988393071165446) (lf 1135014320024813612) (lf 118757188632596) (lf 1215988393071165446)) (node (lf 2056363) (lf 9150449844055423057960) (lf 2056363) (lf 2056363)) (node (lf 14967038111) (lf 117660629778496) (lf 14967038111) (lf 14967038111)) (node (lf 1121530463204868280) (lf 1130534363923857512) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 352291) (lf 112163272949836) (lf 891813892429758502) (lf 352291)) (node (lf 918844288368394372) (lf 864785692092792876) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15638257831) (lf 8855401037858544992332) (lf 15638257831) (lf 15638257831)) (node (lf 3359007) (lf 891802890870751240) (lf 3359007) (lf 3359007))) (node (node (lf 24741897609229) (lf 6346436652957855711262) (lf 972886377069412422) (lf 24741897609229)) (node (lf 130306960629957) (lf 105564793733166) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127393965) (lf 137999849668616) (lf 139104127393965) (lf 139104127393965)) (node (lf 3375445) (lf 972858889278226444) (lf 3375445) (lf 3375445))) (node (node (lf 134702859460773) (lf 109961766567966) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510288981) (lf 136351522422836) (lf 6510288981) (lf 6510288981)) (node (lf 139104933028021) (lf 16845553686) (lf 139104933028021) (lf 139104933028021)) (node (lf 3473791) (lf 11140382734) (lf 3473791) (lf 3473791)))))))
set_option maxRecDepth 524288 in
private def p27156 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4da982c29f05014b3607e92f5033e4b32981c4bd0cb64aa2906c105044e483296dc50925b51b6e3de879d0db601a290dc05f24354c068ff92a88f7f1b743df851ca5ff1efc36e435180ba0d4297ec2e700ba0f6c18e524388da490a97dc4c9076a17c2967c4d3259d1cf63fc873d04c54b7627e92dca5f3129c29d52f7853a082a975d2eb25eb13bc18652f3895e16aa978c105241948de0829236a5df1b0c2f852ed8c720f8a181c2e506054bae04086eb0ec94ba624f85aa8fb313ec29d46278ece1f6431352e783f6182295cc22b049d0d4627e82e706a24ae2972c4ab095a009238dc71b0ecd4b7626992dca5c718a425b475d82be1d72970c34f0a791ebe3f387af09351f663ce87d88ebb172c29d4149820a0522361c6c30eb94b7e27e834f09a614fa96ec34f0a714b6e1148148a5b315242d552d78b8a13e42d552cf85ca4b3a96ac6f50e014a260bb82808eaf4a243ab52d3805e0f92967c03f259d4b4607e84f7026d4b3e1a98302a59b1d9c38d8134a5970b7c27983c3061d473e005801b239d1c6e3ce871aa59310ec1c052c78a3e4b1693787b6a58712bc30243e585ba13241d782f287c70f8c21c83e4a447017c91152c18ba6137425b52bf87620bca95ec2e5239d015610980549f2300b40148f90a57713cc1e4830e84731e7436d4237846e09bc11c405581fa015238cc7190dd71f5c37552b987ae0c7295bc00f001602ea95ac00b017901562758055026d0c5e2e986670c9908361738316841308341338208a41b017c90652b387aa0c5a573c28b050a0a1c57340c3886a10bc16086b0817f030c00b80bea56318cc91c52af855211bc92e458b810a02722c3c58b093e161a956c26d04ca1aca955c46307151c8e3e68722a55313a428f412d89c204b2953c4dd0c0d4a9615e8230a28b45048a285b522851efe3a287be8c9f13648fe411781f600cc0c181168c97192c254864ea5470b9423183048e87098c3a98742a54308643fe873b8fbe1cea94fc6490c8e08bc1ef529d84560f7a941c04d25054a6e00c84b6a53313dc186c2df06194a5e16f8059061d4a5638787d38f8a1f4a949c1cd05014a4601f809ea51f041428284b6a51b1c54369528b80d21c2e38592898fce1b52943c7150f6d1df63ce877ca50b49bc3ba528385be0c343b0c0690ec21f943695281876e49fe3f787838fbe1e0a93ec0fb0066130408d527b86a614e293cc4f90a751fae07d920702351b1e3f586c724ef1e842435275854e0b423eec28905a11b2636487dc85e30b74178527385be0c2a938c70924df1f943b0526d886e11241c1526b81f6045a347c6810d1d49a616e84bf06720bc2933c6e30e1949960c88280a4c712fc19e851ea4c3021404f525f89020b1c359525da4a6121a92dc68708fa190c3585259855e02a40755231854e48c292bc2950aca1a4a92ac48924a70b4c928c7a70f521d3a34fc687057611e435885010536119434f85490149493e23c924c8f9311742ae87c8a49b1a1c15d86b2a4970f343c5c78b0e05492624383b301c1491e233869e814b1a1434e869f0ba6135c25b40a18142003c05246bd807e0bfa35dc0090d7a1aea18fc05d063d491634386290d6210e42ec524389121aa4920c7f70f3d1bc63ef86f0863f0b9c1ed8507063d48fe16286b4a47b134c17e523b8982045a91cc2c10d5d48de27f8148a46b041427f815f028d48ce0e68232a4630a2c16946b58d0e1ad2917c2e502060104012522d89b20dfc17e47d589b20dfc18247c38fca1f0a361c6c30fa948ae38987b8860313840208300a4531e743ae47138fce1c2a362c4fd0635069e362871280db036c03641a3834e068c14047918f8a1e4218cc2e706310c6e173831aa4470b9c91445d583da137c2ea860a8dff488c37f414b8d0e052c28285090d6948a6285831aa44f14240a45225810a02ea911c7f90f3d48862578606a43f0b9c18f521da412122290dc2e70a160c7a90cc1050a16052a371c7d70dc51f063eb87c0a42f118c1c1521588ca484e14f92118d0a1a7a907c7e70ead483628581488f0f1fe43c3520b8dea1e82390c7ed0e4148268e687a08f1b1ea43c6478b8d921e2a903c75d0f3a1c42902c4670711480e29b835ea4031ccc3ef86f68d5f1a1c35751ff8eae1f9c3dc51fd8a92160a2a1c7330fbe1fba2a0c541093a150a8fdc4a9095e169a8fcc49d093e169a8fbc2d70fe51f2e28086488d971b2c3e551db8526476a8fac7f70fd147ae14791eaa3e708ec13b81aaa3e3041c0848280a3df1a14150857f0d4147b628a85c0a3a31a048e851eb8d0211842f28690a3d31d2437ac7ed0de9479e8ea82cea3cb1d24398c7ed0e61478e17482eb089547861d183cca3bf04840cc51dd85ce140c02e831aa3b711842af8692a3b307340b7c16f053a0a028ebc46101c147568e687488da31b443c383cc96d70a9c1528b6aa3a7072410c51d188c21a428e7c4dd06051eb638487158fca1c522d7c6cd05a916b62d684a70b5d1d463a382ce8d9f1b3c3a846b98d721eb424d47298f9a1ca2393c7f90e4d1f262df86930f9247363f687eaa3971d1c8e4c7f90dfd471e40087058f521c123fbc7f90fed1bee16986cd8fee1fe43a342d78d9a1bea16ac2d704a60b528e2c45523870a2407051c188de0aa4075448d86c60e02245c48d083a122a8dfc2a505a9) (q (ReplayFast.packedGroup 6 0x4e4a9eec16d03151e6622e879887db0e8c1f683cca7b717fc34e53d9884a0eea9ebc78307754a9609e92a4a75f11c49d753d585561a9a9e9c7f527354f4614885e90d211e363c683cca76f119415084790582484435886b30ada4eda9ddc2a127754f3e28a914aa79b164435453cb839a081a9e4c43b070d4f1e26c8302a78b479c348539588ea4e529e1c2cf2783475434953bf85424ef6232869c8e8b1d141ba45438522150c34853bb88ca4e929dcc50502894ede28080a4a76b1fdc35453b384520f829d8c6fd0f091f8e36787e2a75f185435353ad852e11842aa8692a757047410253a98bb6081a10bc131042d4e9e0478208a74b15dc90853a380ba48928fdc50123f54e868e380eca73f141c106539d812a03822a1c54303c1109e22c85e30d210de62138378a737178c8e843b78f060eda9ccc6230d4d4e5e0568218a72b0ac49c9c6170d4d47e68fc939189f214f29c7c4ff02891e363c688008e8b1d143f9538d89be049a9c5c7ef0d9219829c4c6f50ddd4e1e053860d04694e1626a8126a7072cc403b8ce8a7031464699537f80ba0c62970c4d325c14c163048605039a4c12043c08703a94df623c86b094070ed4501537ba4de4a629bcc4af0c114bce25492f2a6ef00ac19f9342a6c713849b1535d807a4d72100c05b044e0522095c03d09be08040955375869a0c0a9b9c4e100820c129b8c74905a14dbe2748335005a13041e9536d895e127c304536b84724d829b4c02926cf011c0345365810a07dc051536380820c0a9b0c02900d11efe01484e50b720f4e3df806887a30f4c1e8844aa62b13942dc9314a6bf00fc95e535d82ca13549adc1f702551b1602e86c4a6b31334178413589e200a409a529f899a4a7a9abc3630aa54d5627e853ca6a7073411a53518ebe1b74034534f89e2012c09ac19f00d24a3409a528389de4a0a9a6c50b028d4d2e0c78280a6931adc36f8078a62b4c541865347885e0f829a2c4d502514d0e1d882f2a6831384095438b89c204a21c2c38508660e2a980c4bf2602476a871d0e323b54cfe15f8234a67b17dc25b533b81ce03da874c03506de43a299cc4870e5a1e82874c3990eee1dd4907926f21d14cde0e68202a66b14240a35333a50a0c32998c48301ed4cbe267853aa65b0db4934532b8a460e62994d299250a0e5a993c5c924f14c9626884fb0cc614ea991c2c105014c86339824ea3f747ec328530388ca1a62973c6f523894b369428398a3b700d48ed4a0389920bca4edc9db140602a461349db815a02ac4ed408184ca08ea004c00901014b0627d866b0a7d002637580088a471de43ac45218a46125429052bb890203ba036c36500d947ce15e91f2a53f0dbc17850e985e2125418650e3a3fe493a3fcc7f921d20ce4871527ba49e12fc01c87b9241e0bca92bc4e90619493e25f851ca4934a141ce471b8e36131a91dc4cf0a71476e1b79268a1cf19fc2e9867c8ff30cb419190e68fdb47343a9471981021c6409a47e78b72067c5d547e583521f7e28281468faf142c18e47cd89fa0c723e4c45524911f16284929e8f6b1a043e447b389de4b320a5c10502951ec619893028ebb133c3ae47a985ca4b023d3c67325cd1e7616f92ba8f3703ec91d47998d02495a34fc69f249d1a56269927a85eb1a0434a411581f6045208dc0fb0235044e07d8112823303ec08c413985ba0bd207ec0fd027104ce07e8132861f0b7c187413581fa04d2352c6830d491aae34186aa8d4f1a0c35347538d02476a348c6810d211a4e34086928d531a0c35447078ea61c1a37ec7530df91cfe3d4873e8ee31ea43d347458f521dc2373c7450dcd1b763a286dc8d831e7436047678f3a1d9a372c79d0dc91dbe3e6876e8ed71f343b5471f8f9a1c7a399c7df0e651cb63f6872c8e571fb4395476d8fda1db23a0c7f90e811ce63fc87388d7f1f1435f47798fae1de2370c7e70dc11ade3f286b689371ed424d47978f66126a3cac7b1093510b63cd842c8f271e5c21647418f2610b239fc79908591cb63ca842c84c71d04131472b8e7e098a0e5c72d03951afe39581ca80131afc00446b78d6e0022360c6c100114c7e2578582a5eb140c10652d180a64bd2263c05925a104b6081812c822f131c08b529980b24a62956c4792559491e34292468d7b0b9435e522d85ca48b23eac2e50fa948f6172923c811b036404645d98d1217620bdc10702f51ab634386ac8d631a1c35846b38d0e1aca0a3c105028d051608281448257040c09541278206049a094c1030251050e082814285ff0b9417f430585ca0c122a9c68b0aa51a76342869c8d371a1434d46998d0a1a6218ec2e70639075608481d487570bac1d540ef81ae03ba350c6850d41474614b91d085fb0b9417e422f80b608ba97ec50725f9496e160925aa4bf1a1c92f521980be4862180c2e5060147be23391eea63b014c02c8fe4a50f00942558146861713a416f92c70615489e19e9286826f13ac07e9227026d4c6e2da851aa633140c18d53178a9216028ecc2bd23b11c763a2871ca57f087c14052878072498c8ff92bea44f4a1c28f422f820a08bc9135315a58a1472989c6bb0ec54c4608282290a12051296dc10525b54ace28392b28f031fb43c052bf85ba12fc95f530f82ba4832986d1e905994c2e07e819f02690bce16e82f2a61319cc20c530781fa) (ReplayFast.packedGroup 6 0x32497d8d770ba250bc6d147a78f4e32ec0668de49977054c0668dd88f4f39bc0a98e16818b3a341ef84db029a065409381d70402509c021945d008200f400580c525b61e9c65d8df71be237546fa8dfd1bf6196425f9377076217449774cbb8196031c6f147a79b2235d40648d7687bf0804021814d087e11146bc80c50f4e35dc6ca8d9107be4b6c3f28da307c2366c1e382db1b8e36342dc8d2487bf08046bc87a71b2a05340218d91018a35dc21f844500be3624a2183df078a0d7465d4d6f8b8e38423d3c14d008608046bc80c51c121e9c0658e6e818b036421f844501ae016c1178227241a0f7406247a7808608040aa8e071af203346eb8e0701ae50ac71c80cb1bd908061008e011b010806021814d28ba00f46c08ddb019a38a2021c0431c6501267018d8080870534100814d0086002ca2e8049099e19d429d84ff01b6369a024c04903760534021800b28ba035c6bc805f1c2203dc6d384831cfa37347028e0b065e4b443b287791ae60e72024c14d0086002ca2e804906ce1e9c6bc805f1c2235bc73e8dcd1c0a35f4705d0ef02aa39826bec32f25a21d943bc83991ae716e47424d6f9b1a35cc6ca8d9b1b12510c96885b925991e9e024814d089210dc33a854106a60e0a09ece1f029e382a06dce0d029e3882024c14d0086002ca2e858701b635e4267804881b709ac21b82db038a1a7409e93208087053406c826b086e036c6be8043032a48bca13926d04021a742c342018386371a024c5cb0cea4be4a3340439afa053413584370092172c33a85410a760d4c25484a725ca49b40218580809305346bc87e50092051c0a192e51af2089c0a68e9d01ae0b6c07b8dc7038a05f4100825103ae38ac1908359007e369c73e8e091b9a381496880c70ec636b46f28dd70e2649f2100c4131c5501260a68d791afa09ac21b81b3035e06dc02484a7027e160ca22824e809335e40a68201036e06bc0cd87e5020a036406d87a705ca512c012803f1c560c8417c8d6f1cfa38247028dcd00924bac03580c71b5935be6c68d6f1b2a366c2dc93829c57369c73e8e051d0a055419a90ef0b7232fa3d3c1b7035e35f422484370f4e51841c185848f4f06dc0d78d7d04d610dc93685850b0e12bc021c69d0f4e010a6bec14d093a127c26c84cf09b649b46bc8147036e06bca314d799afa35e46ca4e198c8608ea6e7c6c325f537366e781551b99384628281a925b138266fb81551bd9381672881551c09380e708814f1c05380671581551c0535f66be8e19029e38226bec15302aa38026bccd7d02a235e2a34c5cb09fe50f23ecc66b0fb1519e2e584cf0b094d562e584cf26a9519604f820aa8c709ac21b85870b0a135c34e546181b2036c25884b30049517e28085aaa8bb06549f4545b8dc61b5aa2cc7ad24d5515e06c80db020a017c012528ba51649aaa2ac14f00d1514e02d822702851c660cf84f10e31514623a80ec8a47148c178544f8976054c28e544d8a3647fc8ed544782a243ba9a6c461052e1a4a74cd1cb05a1371e0de81b71b8e3a646e84e9d80be4d3274cce6b0b8e09cc21f86b3289a172c22484371b4e3a1474c8047033e38849888ea10f7e383426d9427024e04a474e800b008219540a18383288e090467547bf868e13040aa87bea89b155406b8ad5136e2dfc5d8829300ee0adc1668b970e9215d48e68baf08c21a4aa25c43f088a017c285930f243e0c6c1a692db07c139f670581551cf9512604b8ba4a88f39ac1b78e48a88b19cc34e539588ea4e548e39258a88736241968d8ca883140c96c543f86d61d02a1ec4cf0a7950ee31883dc85eb026417a52d78a924b5a6f9cde1018e37caa1cc6e100f150de3858112a86b390c6f38e2f1406509c7484de79c1638bc9ae8de6a86717dc2ec5221a442160a933d26700f14dbe026936ea8631ac42d3458b807e162aa17c22b017550b6026830e86b70b94173835aa857036404f542989ce196428f52e581b2036c97247eb8fd60bc229cc4d10cde14e29a8d35105e136166c280411af138e611392b684af11bc12b4db785520b426d9cdb706e20db46d94db79b6e0dcc71c542783f2049aa12c07701c5508e22993c2a84311fc31c80b907c1507e168873b0e955076345854f0895506e22a939c816702cc05b8024a8330b941748380a82f15c42b484b6a82b17ec30184b6a82711b49c99241090d5046235846d193d503e254849d0c1150361af835709fa487a9c9c2b12725095e076818d8dfe121a0c4c18d04ae0622a05d16f1e8e0ca48c0540986760ce47af527fa2e63cdc1a3917885eb11642f482f524fe43d2946d28d260d43d61d183ef0775433614393dc9e0b3c1487a8153219910ae257860a86d310ac1b483b8a80f0b14a02c631280711f435854018aea0e02347c5a10d1d4ffe23c868f858a1aca0efc5e5052a157c34787ef0fe21ccc39181dea7fb0b3c9fdc6cd0d4d4fe62329210a7ef14240a253f5853648429f9c43107c14fc628a91b0a7df05b409881a0a7af4f5c3f753ed8b224fae15b84750d514fa626d8128a7bf11842af93df0d254ea604793a8a6f3135c9bc8584a7cf11743495225844e016c91240878bae021a9f2c4db024d4f8e31986b083bf04340c3826103bd4f862c886a4a7bf05b43f487f10e4e1c8c36581a1030e05442de47258e4a0b5c072539388da))) (q (q (ReplayFast.packedGroup 6 0x47243fb9386a7c70b049f154b78406137c10354b5857e08ca903c1cd240d378e23983ef1bc552ce10284db269552c640087051bb552be9d5818aa95b136c8fe54ab85560b4aa54c47f01dd529e3198234a94b0b4c8f49492a94747548e854a188b6025c20183bea7b31bcc37b87f70f064f6435453d3812e4f4aa4fc47f017203baa4ec2ad056a316aa4dc2d7100106169d58184a9330acc15a8a3e83131be43918188a92f12048f15389a7120352a49c45b2925280e2e88a02a92b116c1449493812e0382a3ec10b28f950c63428dcd24be12042809430a7c30ab49f05491812e43d2a47c4ab0962169aa46c0130046027a2d4c5050b51522e14e86030af61a6aa44c4ff0a75521e9808702a90b0a5c8eb5483874e18ac2fc8dce9bc70e8c6f151c7856e11d48e393eaa9030c9c79c544f852e513aa12c29708c25092784cf091e3551fe29d927909f61abaa3ec08f04054f4e14b91d70dfa4f4aa1ac58d286951ee23982b71be202bc8e35479a76243d2a3bc2b5275d07ae0f58280a8eb1fcc16b8df4a8e707343198232a8e34ee49fb86aea8df1ce4376531b858a4c6aa36c6331b9951ae161816ea3c30fbc8f054698c7202e411a5467881210046a4546388ea4962a30c45d06e21a4aa2bd3f72432050c02d83e29e133c240a88f5ea88f073409191d90d12511aa27d1d723a24c560479314a52b4a542f8414b89020b1c0a5544b8aee367a9f0c61727c1511e0e691d9057a1a2c73e5443853a39d4101531b8b4a168c98d54418c66030c34e411f8c02047c104437fa4be16641bf54358c1a1ad2a18d1e3014950be1388198a85715d492351c7a38e03aa9c3c6a7270e03aaa13c373225d509634991f71b21508e21793c8a7f31a2c0b9828082470a74091860104094f9e2af816d030d4f4698691d6a79b118414b80e123ee4742866d0cd27571c8c37c53a980b6051a9cec3ef1a914e6615493839d32376a9bbc2a7055226f2974c49d25d1052e0a5937580b603ba9b7c0ad01a14d6613b82690409373e0e785d89407373c501534b840a081c9a1c03d02514cfe15282d29647157c5915321839e17e4922531b853a05bc8f881cf096d4c562ed820aa6031bc4069524b8c82492a97dc00b243e0d72977c2a725dd4be68f482d4a5df0a945ba47c7839e0a023bec77d0f8d4bae250849d0c994b9673a820aa5c70a048f88173096d4456a239114a5c30a740f2934aa5b7007406047ad8f5a0462969c26103414aee6e6945f24bd4ace24082c70d694a7e2f887d30f294a6e2d284b6a4db07940cc524b8c7a12da921c17326ad48762d19356a40f0afc14050e9858606aa871c0af1d2b11cc0754e918aba4f9a73ec4b70c6e04fc1194e7584ee066231bc62d0c6e12da2cfc1cd267d166e2cd859f096d39be19190e89cc31a0c9214d73865a35ca38cc0510e311086275944e86d310841b44e518516508a721c05325d538e619693009c670ce4871413580a204d26c2c2b5279935f62728d849aef12f46be42f5899635da148c29105e938be147939c9c570a749d54e2982aa4dba710c033253d072e08081ca8d7f040435f4e1f852637f2353c4750d4d37c61588df09b3f0a7c6cf4d91852e36423d9c4df0f65385e01d93589c23057ca344e0d88b24f42705c4fd25c1382619f92d2940700e45014e07807e4dd2702c2e725651d7627f875c8f3b015c3ce438b80820e2a701c29b27f11f5e02f87d6825b01040964e0188a20e442444dfd88be50926fdc455051e101c243920b28351a9e15b86a69bef0a5c23086f5239a03849d491d09beb116404b829701c137c623893989bdf11c4155861527f60b526f6c47905821ac26f3c4630925379623684869b7b11ac22a84868b43168492f4dbb9b7a36ec2254de3a49603aa108c7f70d4a084439e4ddb88e602ac0754dd9890e375e92086a69b9b120416386b09b471e343534d9f8bfe1a6a6cdc28b084d364623080e29b1b15fc9234d898c5e4b8a1bfc2c70902497c358859d25c50df616392ba843b0df41bf844a8437087412d821a9b0b12ec98d4d818b8e51026bec4e70caa147a6bbc1db023135d6208867c9ae7016498a4cbb813632e23d9c161284d0f7e266803b07bd1e9e02c87b28e17006c94d43df85e2481c9354273887e080613986b2827b1c2c3cd40dba4561e6a062d21d0d25012612080be80873a340628da707be036c1398049008616341ef85cb099e053413e945d032a00f413c8127027a08043d3853b048e06ac0e247a78b96133c3d3413d899e065413c85cb027a1e9e253926d0b0904f62678195024e09e42e5853b0bfe49b42c3404987be172c267814d09f61f6429d80490cc6517401e82008087172c21f82730086152427c943080870f7c6d384cf0086053470f813d1cea3a540a7945d032a09e47178de7004e049c721942703ae0cfc74894350ba2195c6e743df899e05342e58da70f4e08bc3ec804307bd1e9e21f84ff0086111406b87a705ce017c90f945707c238e471947a78086036421f844501ae0f743d3805b01791e9e0218da7087e10dc06b83df05b6124c07b43df9bde032c714427980825172100c14d04d609e40248207032a4e12062ce8d0086053406c80d704020f7c08584db28ba065401e94270016009c09381d7018a1e9c6c28d951b2235d46cf84bf067a4d0c32d875b0fa6) (ReplayFast.packedGroup 6 0x29442ae915c94a32a1454d8405153a469c2af81bb14a1569e8d383af22f9568e2988663099e568aad2c0df24161212ad1d5a1155d4b2623192c90925568614d869aab3f02a4157818ca4db0a7413b926cab3b1e848e6959ba9ce4d32accd48525aa03aaacbce2f25aa376a9e0c28b0abe4f04a5f45bf8b7e1b2c3d25595880e122aac9c5750d3154aea9582d0ab230a6ca15552baa561d3aac7c2c50d5d56362948354a6af15ac9ab558b856e4ebaabfc28505a14f5e70685e927ad557615a8dd8a8e70904a39551985125572a0dc2a12a3148760bb921c85eb00dc17a43a9851e506a0e9c1d3075108461588210818b114c0625505851255fa06cc0d92a0956261f4835d2b0d4ed623693b5090d55ce1eb957295072a0c536947b1309561e20283ff1511561679883391ea52d1e20383f5168d560e102935f04055576149955cab03141c3285287820a4a1aabfd30d01c528ee236846f08d628eaabec6f51be955ee26e8304aaf347dc3cc55778552376a3eec2a90fb955d61648280aae7017418e46ff8dfe1222ab8c50b096d444e0aa814f2225010602082feaab7459c798955b1ea555be24e831caadb0a7c3504dd79bae1222ab5c46d1bca0aac9dad3b50f3d55a623693d4aacf09bc1328204aacb11b41559254aac7122cab0d25105a90226044809eaabf0d6417282f7096d557614b8b08a2db0d048b6520781ae481a8b3d16722ea0ca48c4555b864e3cea8b3c3350682459aaacc28b2955555e9b18384aaab0c0417e86bd09ba0822961c4d725861622268c4d109aa0812aa9c4d3060555461ff83f51915350e1ff83f51a854b9604b80d080830104972554f88a2113c47f554d853e50543504dd988da3762a5bc09f296d552e2b8857506095526159818caa8f07341608230aa8b0acc52e46b5a6221ad4127554380961efaaa0c29d040d4b8e14e92e2a84f509c8a1553f8dea387a991d17f23260cd47a246b585821ad26d9cdb31d19440e26c82fca1e309bc132820aa1b30dcc58646ff8dfe03aa0c6c46f031a03aa863c687039a4c8a785d0d9218e05440aa8f0aa18f3bf40a990c6a1b34364881814f1e493c068788f0102a205547884f019e02054c86550f1a1e23d4c0a7911aa5cb0a7401f92e4999b101c1ff8405199954f61529522a5831354960553b88a6114463c5539a3924962a9bd1d505a954d6254849d0c0954ce2039532a78b0a2c9e2553387fe28c2a98cd9b0516479aa97d1cd0f3154b620383ff1921085e1568216aa571dc4245552987ea350620383ff1a81549e203865eaa4b159472852db87ea101c64d4015802a4b6a074c2b301d1548e70f91e9297d50c61639430831301dc2b081891c3d548613286b08e6701dc2b08732aa3f0acc6ed41d581ae075407745bd8b7a1ffa9efc59105264f7aa79c38b27ca0e129d5c43729e6010a8ebd3e72756475a6b3c09b1ace538a10cc40301a21bb437787390dea086412a94929abb02aca5e8dda833b179c6ae40e9a3921ce439e80e9033a08528fad1f50d250a462af82908c0f133c8fe422d89be181a0eac1d50501047e124811e83ab08b40ea551d9ea216ec7b05001a7f2517a7f3c47d0d653b067f3900102aa3b02a8dc1090042006405e823aaa3315ec2fe869aaa2f4e349f28698a863035c34391f12861075604585d703a94b4e09892d3042d4a8626b860a815f02bc950551588c2543aa89c1511e8d2d36561810d169954460e48d5ca9d70a140f054d5813243d2355c6ab0c1a53aaa58c2b729624eba390d1cd1d210766390872b03b2061a591d4d50aba2c8aa6ad4d5169936361508d8caa1f4be4717550d85420a02a85c4db0b0135761478d5d29c54dbe1fc936e84c70254147950903ba108c1315509851e02546b38e2eaa0f0aaca7f54d7856e535aa68c2ab29a10ea61d485d8aa0b1a240e98280aa0712b425985a6aa030a14a5554ffa61a38baa7ec6390cf953ae13081c729d553eea7d8d309abb026c6ae54fb9752164469654f9854a0aac62d54f781560342a7ac7f729ea4faaa77c46729dd53d62c681aaa9e715549fa54f185361a72a77c57929db17f434c533d88ce491c34e856b0af24cf2a4fc4fd096d4f763fb8d849bfb0afca4f4733a7ba4eac6fe42638e66098aa5dd4bb0ded53ae119812f034147ae8f594e4a5430ac431192a11be1488626b9220a9d316dc34954e78aaa0e128f5c6fd0fea47aaa72c4611c5d538e147845b01360382871c2af21c5538616885db2945537e317853ca6831bd4070520180824d026b3c6f70e6607726aed20103c117d621d83828bdf17bc6b386191ab917be30b86231ab5125e2fa84970bdd4a6e2d1929aa9bb002c04f54db853e52cc35054d9a4c252daa33c207007a0812a28c475056e03aa66cc2b728a13326a338cc908063362a6bc2d12396518aa6ac5651a0d05d60ba806ca74f176c9d344af895e129c32652a5816a4a92a69c4d70b05534637d86a88b7b1b2c2de53a1a7d60adc23a93a0a96f080ca5b8128a99f136c2c152898d164a22a66c4cf0a76532e2538582816302d40588024a9931fcc16b94928f8f1a243e354c7853e4f6aa62c4031a7950c623392470ad650c2a61c0a706f953062ee86b8a72f18649cb54bf850e0b4aa5ec70329771bc406854b98bb6023c87a5469857e51a2480c901120600929c3c475056e)) (q (ReplayFast.packedGroup 6 0x37ac0b0812b1c613286ac684b686b714cc1ad4be789be2f9a62cc1f90c15192634486870a1208a432445a98d161a1c0d485a8807b00f49ad4c099d0e195474f4be78d121a143024b15998a164465f47cf8a5212da3e0c321162a0c043e08321162a0c043e78d8b1c6e0cec7274b1586424d8c3f5c447086a0e0a3e7cbe70fd629441908b151c7e0c04371c161088e10d413c8386800f17c43e787d10d721b8c0038078962b0d1c604422d8ca61a243438e3d045a2c54723422d8ca61954712822d1c8930263f5832126c638ea5f3c7eb06424d8c6c347eb8fd60ce41a08d8e8fd729443f58d9694a3040c26a8a508fd70cec73145078d121a1c28387ea97cb00bc9964bd98d161a24173957082c3058471a4b93807a4d925a6c6890d0e19b458a422d8d121a141164b158a0e0f543234a8d8cb6498a116c1f90459238e2e388e28e371a2434386470c920f0410783f18e360fc2528c68b0d120b9ca4f4a4f86e60bc2471c68b0d0a0654a6747eb87aa19423e0ce4d065236a23b4c06b0e31148e1b684c50a460e7a062c3910aba03123adc4bf064e4aa2373c4eb0a3d0006191836d098a0c3400082f081d30aa414281c9059a03a43a346dd9bca494499f46c3812e52eca4946a58b2239822f5c2a908de49522c7c6872635159e14f846527b512663a4874f0dea47343b887c923a1125e04b94852416295a0b7c29d02de4fe42d543af892e12641d7918a89330ccc1a29186892f3d647a8832b1e850bce179918722d60cdc8c543af865e465a179c2f322ee0c8c8cb42f3860e0cac179415f82be19ac334915306423cac199913d25fa125a0afc66b1e5619a43359153092e0ebc335815f227a0d3c97e415f8cd6057c24c910a82bf057c1174499875e19ac24c937b0da5126624c8769253112663739003229212647d74531805a515224cc02926d201ac0a6814f21c20e2c13c817d22ba0dc403c43af8cd619a48a98f2b075e125e06590a0875f19ac89b866922a6198c8b08f2b1c121d7c36e875524de0ebc24b831f06ad125e97e913d092e08bc94c910a892f0134017814d00d10fc627b9296875f19ac1f842f3a2e60c948c34111951a163c1d7853109a6133c29786630cd20444548941b29de2a2452786a51509044633486630cd6134c964866b09aa438433486630cd61354269858f092e0444086858f09a6133c25c866b0cc6194c8b0913722ba0bcc3ac875b0f821f4c2f584990ace0dcc7d744978972194c8a99161226e43846a3803b092e1b0c17946a58ac22c522c7c66b09aa133c26983af0b1e44dc8ae90e10aba157c1ef458f8b1e0ebc33584d5099e134c298913722ba43842ae8e170eaa49bc35285df22151a9697893f7200644f40d492d122bd177e0a78f2a8b1f19a4331866b0a5e134c319858f22a6351c668458f8c1a198c33584b90a5e135426784d3075e29443f58c5f0c7218cc5a6828b05562e4c47188e7059e44dc8b0915d21c21d1c2ef855d0aae1fdc70b86a50eaa163c35c4b938a5e294462f860d14a92d365f38a5517c51fae0eb84b9226e4574870855d0abe00ec3f54b2585164f42561d30d2389295e1f58dbc94ab0aac23893fb2ab10ebe546852f0a5a29441d78c6687e319a452b43af8cd2134c59286630cd61354267852f0a5a14c452883af14aa454c89b828b0412023c1f88ac3267e47a4a424ac3958630a431c8cd295872b0c5a6863307ee30a25a6c3f719b92b0e3068ac2964b19a4269852d0a5e2c945f2866b14ad2c9633486630cd614bc26a852d099e134c2988a51075e29545468ccb0bd24582561c2ab08e24ff2546c6690cd6134c52bd153226e0fc619f8f2a875f367ca0d869b29de1a6423283af194231d45ec8b0518ce29f464782ef021a0fec87243af875e2a345f28b17196a043403b8f8a875f0ebc55b8a57153a2b0c1fd807705de3ec21d7c3f1054a2c941d78cdb169a0fec60443afa1be434c1d78b3d2a4633d2592d13121ae2e4c0868b3d05de2c925c9cc0905de2fc21f8c3f122a52d365a68c1087e30fc462683fb18b10fc631c8b931a1e336c60583f11821336e0868b4d07f62cf25c9c26504ce4bf43eb823094ab14c4296852f0cd619a466d8ac900ce3c8c2008d5094a3134c267852d0a5e19ac331866914a229545c94d0fa1a60c9486a4d0b88de122492086a6972756840dd8d0b19b62c640d98b93070a0a4c3998cb69a1756846878d4b01ea0e1489f8393071e342a6a5d5a101ea10142008d4a9a1f56846a895a101ea35941fd80671e620bbc1c28d0e94ab134c33586630cd22954964d1531a8f44dc1d7916094ab568c52a84d3099e14b4297866b0cd2454c0dd910519964b242028d46a3731bd4a425105967a159467a4dd78872124a58ad5a723712c3679390db029e441252ac4cf0cd645743348b0d0a5e133c2698b1514a92c8e2368dd6962b157c0dd92c916462c541ff8b10964710142008b3a961b2954296852f2b4603d42af855d164606ec2028b0c964706ec59155a3899e19ac8ae4a558cd619a48a94a518a62134c267852d0a5e19ac33495a314a24b2452a54dd802e537252ac6690cd6133c29895a32b52454c8ae855f14aa0ffc8ae855f0376294a52ac1bb14a956a6334866b0a5e14b42988a8d1586454c1fd8ab694a303d4ad48a8d15861014ad48a51234e15940dd8a56ab53) (ReplayFast.packedGroup 6 0x234e17282e706ad2166235891a8fd70fd41ff89408f9f0a5c37a91cd28c236423e1c407125d1f0647c839112511e5e1b7836d28491d668fb934c8eab1bd48e69485076a4742371c5db011e4f3230ec4910c1f1a1c23c91e28b630ba417283828b530b9c17283450666459209cc3b50271160628085c725b112fe1a384bf005e0bc43ab84ec8a3b088c95f451b893a129c2c24507812e29a2276c047068e01a2272c04d09bf00b494544c58982147225dc06b1c85108614a855f08a61a4a1f2c391195d0c1e1c6839319d108b6908846501ed058631a83dc80bf0a5c8f3934c800300043719372807306f41c540018f8205840818e6d0fd60c1c0008a5100720f9474e850b00be2f6425c84df0fca488c90f835f07aa10441f484210b7612ec11681b71a6512ee2dd836d26562f92210ce3f1d0239fc74182dd005e0db4178854709da174491488f50f2d0f960008a511d0e00e41838e6d0f8216ec1f28e1309d6054c02584210f6e1c54983860f041e000452887eb0f8205843438a8515460d7c1f48507045a391c54f862308222a621f2ce6d007216ec18387c117ca483c3dc84211c4500e673680390f8639041b78dc080731fac01c861d1c8100e60008a510fd600e430e8e7a80730c1c017800114a239b41f2835f0fd6058434384bf24d21d5490787150f7200e455187c3097e00e400083070f8212ec70e84eb00961b9c983820f0c2e141c8dd44bb897e00e400087c102062f6426f8e8b1aee46ec5a68e2c807300041838e6d0fd61f040b081530c3a38b470e8039169a017c3f28e8b23763a2427386550b72146a1f2c00114a20c1c3f587c102c22a1430e8e7b02a6488c70e40018fd600041f2861d1ca90f960008e3707ca394c25f8e6d060e0d6416e87eb0f82058434586850d0e0db45f28cb711a62a143aa920f02a61ee47138e15007216c472c8e570a8e1394a608d7c860f00041838a511b150f960008a511cbd0c1e0008d8b0fd60c1c30e8d98860f0c1c1738e6d0f82058434586890206365c6ce8d870a0612dc26f8da107ca35c42dd84bb23b6483c3dc851b09d635fc02f87e487cb195432d8da51b262d346c143079cda1f046cb8d871ae2476c3ac87790b6e1f3a01cc6890d0a137c62c403587ca47fc54640019cda1a2c3438001006a13e42e485a6806b393401a836d06de1fac30e8dc0806b000472687eb10b200d42c08e7b0b52386c26287c125321d8c6df920f149d00d642c87eb060e1f0401a800110b216a43f58581007216ec70e81531b31216642c85b30f823a1c6d592cd0eb521662d98e4d0d72374a2d8c1a90a0a16c2427c4e9097e51323e1c7eb0c391ae60298e6e8003000474d403586b232d2000c7eb1c9a0c1c01a80010f82238c2c08e7b0b720d6465f45818d161a14a8540018fd618743f58e4d006a16cc72687eb060e1f04343858106da33bc65788f506aa0fa4966800087331de41cc40018a8e131427782df00020c34939875500ae11c43e186b90b2e186c1d282b51b45160672687eb060e1f046e0836f06b232ba01ac68b0d12040c26a8035096e216447c403589aa1f0434586890d0a13fc427858111c6387494c8763241e370401a836f195e0bc429484c90c0a3a2a471c36d0b6e33a2427c4d50f821a2c34481030b66213c42cc36f1b91213e6748caf11f2149c25b47cf86e20e6230ec68b0d0a18723adc05324ad187626d8cf4807300e4726460f86e236d201cc7eb05be1f040b0868b0d121a1434381030f9e00e442c84c50c3a1354736836d150a2a84428884f15460bc425b875509c614a427c84fb0a4e2a7c54e85b70aae3a5c30786b88c3b21643e780390fd61f040b086850c3a137c3ad84e911c6399c1da8abb152e157493d48e3a65a47fc669475b9cc63a041b683b5152d187642c84c50f9e00e43f582df0f82058434586890d0a1a1c0818be70eb6398c1b68aa110a2213c55182f1153a155c25b87550b6e138c38a8e7f0d724a3c2808e1b1d061874263475b97ce21643f581610eb60db42dd8a9c8eb713a442c84c50f9e00e43f582df0f82058434586890d0a1a1c08188e31b7216d41b98a4f1cca2a84428884f15461d549078557096e1ee435c85010eb6183c7344be790b21f3c01c87c10b66238c42c87eb060e1f040b08cdd1cc5238e26284e90a3a1ee4907932d149e36e242cce6d0f9e1fac18387c102c21a2c344810311c6336c26f8be70ca6343c6a583b1151221646504d4b8d161a243428e731ce216042928533109a12da687c447087a10d422184e9244e38e46dd4cdb8f9e238c3f583070f8205846a58dc5076a0d5c54448e38f9e1fac3e081611a1e238c6a58dc5076a2a2442c8d6519b639ea6b2c68b0d121a1408184db1b7e12dc29385809a9705841b78d47812e2a5a471c7eb1a1e1f3c0b084e91a8e0dbc7198a970b720ed474988e31d15351e3e78d0f0a1e0c1c3e081611b8a0ed41ac8a889a1f1a2434284df0c0a194c3378e871c72372267ac1950b1133761b683591509334e27485bb249d1f3e3e78e6c949f00d452747cf9bd6334c3e74cdb89aa1f0434586851ae2370401785810b8a4a0c6e14cd386de0db46d88161007a136c6e047cf9bd61fac18387c102c22a1454b87cf26ba0d623e7c7eb02c221443428aa10f822a14183868b0d12040c66985e3153e0d6426a87ce99a7)))) (q (q (q (ReplayFast.packedGroup 6 0xd6c41a846d104212221adc11707021f0c413835b106a163407888c108aa55aa3e1c3810f86209e47c838d11b91f0e41a8381022e16341ad8827056e553c9da435b87d20d6c3e1483f9eee0dbc8184835822e0bac49d48218b1a1e7c3fb86a905562302407c3ff121d16c68fa93ea8703045c4228934822f0ba41728117126a119c1c141178702248c3e081168703238c1c0888307d216c420680f51236245441388c1015621622d8c883291e045c1c085b111ba0e3c47c45b1920a16c447582e51292523404b82ef1bba18722d8c8350046006c206948d129202f44af80970156375430e4381a91e371444141178b62384ca478883022e0e042f5c4651c1209ac908411790e616c470a8e1311060fa4491811710ce17ac407411789161eac36787a1022e20fc37a82e905ca21fc902882090ff0ba41729205117120fe463883f10fe0aa4a5f48d1a2c2456432a916290f321e48d048739c2a384ca47888307d203cc491848b0f421bd46c9887308ce045c4a988d090e7122c3d086f5117221cc70f88ff238921ce43980972389208624587a10dea387c41048b990ce387c45c48218bd620822d8ce1312e612c425185b10b0925ce25884a31b7616121c0c68708f2124425884a30b060ba417291e31d1a0e0443cc87912e621fc2b0890a9c2b12c425581b30b55384e25884ab035e16aa704c4650c1d37162488d928b7f16fc2454dc3856e4ed26e0d40924fd1cce14987329b7f0ffc04b907e9b77119c2c14db985163a424a9c95323892f96142933e890b1154242485985121b0a2f5c455051217aa390c7210e9116a617382e50b52502c193875f866a3cba2d4c2e705ca45940d3918085d7216417382e505d616a43af88dc85d72164175848305ce0b945f284149b6b524c04b93889b630fd4055818c9b5754fc3d04d9381ae364a6cec407125f558424348a7a416524a42ccd9d0596120c07b80d71b2611346ce82891b561bd43a487a1125e101c99f885924b6229a6d5cd9d17ce47126d2c6f52925368e1639404890b12146d0d20b075120fe08b883e9b3b070c4604d99812a03426c9c687292d363e15085770d35362e15093a4908b119c42243bba9c64ec41dd40d58802019c06a42eba80a0b1c1754d8781aa1bc43a582d085d70b9c011801b05d6496c23e863101760f9a6c1d577015652f26bfc60d26a535f622d950e9ae314548ab4d658fc619826a5c129041132de14c8cb69a1f119ca634cf58bfe081e14f820699bb073416094a699b747a40704cd3a2e60dcc7df4cb7839a08f41034caf85164cfa650c249023a082262cd20b091523fe04b88fe97cf025c48a4953822e025c4a94be58a660d6249ac11712692a8e15a93b4951b0aac6ec497d82aa36a23f5c7eb090d25061609472921f025cad248d38552548a441c8d31281211617482e52801112e17482e5022e25f423293bb0896220c42282a92a4650044874a51851e541a527c45f2b2d112e232868505d20bac225495b88ca250e23c8492928316a446e444b81ae112a480c60b0cfd21e648089050aca21e2480c55d0abe21aa463c11711a1222e232885d88ee124a225c47b08951e5e8b3833306920cfc8b44325864a0cc479946ff88de0abc37f475f8a660d523aac4632831045e3cb81170993132417382e905d616a44b2848f09220c8c72d8e5f089516a617382e505e5132617382e505e604e6172848f0922393472491e2822f1e5c08b85a905ce0b9454641178f2e0b9c52781170676294208bca4f10ba045c09c41a78682520209cc7970046006c00982e5003e250c1778901070a15544ad4117829a0b9424587a10dea47343aa8941290a36448e8934d006213242aa838502721d7c0d3811721de5394445811d10d607044634a4f85ca293c8b94a9d868e3cb2527ca4f05ca0b9c8b54a4f8f2e0b941978f3690bb1e5c42e8a4e951b29a4796832b1e5d29a619b83251e71293e7a882e7149e29461918f42949f0b9479b485d8f2e0b9c172885d149e1e842d4848b06760cbc8b545a9867e16a2527c79705ca4734527934d0aaa0e14033885090bb1e5c033885c949f0b943e7894122e51d663ac948491eb55e470f48c788422522395c0ff02021caa3a2c4610e8a4d323cbc8f5118e250c04b87970046004c04f907a918f1e5c4638965891e12447358e6d23c5256ea3a934c92530a64481c1cd047a37da47ac79711ba118448188f511f20b94ace48f591ea24a43d089418dea47346c88373269924a63cb88dd08c2240e24584890f8611a44814907aafa1e8247ac79711e9240e17382eb08d611b448d893b082250ea47ac2e522e5231e46988dc905b023ca42479791ba0a5c23088d30f2e241c463882d125223d4481492988c20a5c4698907118e25944a148c787d21044209895b149e250a416c7cf120e234c49489651286250441680f5118d20b6380957701e620b24b2c8d3120e24a41f4829708c24f4c4b28a4f8746524c04b896f8dee1e0c1dc4929881a25bc9e98942920f234c1f4846112521f3c483492991a60fa42308929120f1e8448a88590822241a494c2e5239a4d342aa838511f11e5e3cb89149207238c47f47978f2e237446983e9052e118417287550f4223d4483841110b2240ca4986fd0fea566a483d3d3125d216642c848691eb234c20988e327a6241a471c4630b61) (ReplayFast.packedGroup 6 0x1ec213dc0130d121a2c01a8e5f00aa39e41368e23251e0cc42878e35087a1a142218ea307ba0f0c32c8cd719aa19dc30085db09ba2f8c6638e4d075a0ec42a181c904fe309c1228a8a84db0cc40008e0f0982054402c826d1d4650a496292ca84db01640008e0f02a20cc427484c10a021c6c32986e7026e1edc107926f061d01566d48e3500aa19b43248e23007600d472f80011c1e130419a871b0a023a6c6b98e6c80ab00ec01a8e5f0002383c7518da9005a013419a80551bfe1d843ce4055806a397c6d483350002383c0168ea3007613a4260850f05be03ec342868700aa388c13692a90ca6302417a820f04f6131c1f88e8f0e2e1c7430a86110e26126c670855b0f350bd601a8e5f066a0004707802d09d2130434382f5071218641a8942d24e249aa1c4c3f10c2a30b21a8c17d0a1e302432983350002383c01684e909820b7c07d86850c32184ca1687630ece1c4c3d787bd0232156c26281d71d1e16cc91042f58d0a1a1c6708617185509ee344868509ae181202ac0011c1e130401a8e5f1c6a1a1c113815d00a909b619a80011c1e013401686da80ab0cd42748a9314de188c30b92c7285900ee000897d1c1d00d613f80351cf200ec02a8e8706a24b3c6ff8deb018e36a202ac0551cda0d1c6d440558002383c260803b006a39e43e58ea31c6a111c21a826d1bfe015413d8deb1c0e13641c386bc80ab1c2438987150f7201546bb8e231d3e041426e8bd884f7000470780370d121a1408c82f503ae3a7c33992a684db00d473c803b0f963a8c71a80011c1e55cc1eb849d2612381c74f8deb1aee48ac17a403b807637247368e4d0002383c3458447086a1a141b7826d07060f7c542817d03821ae42c4403b9c9a36a419d8e6c806b1f2c751843d04ea09ec22183e90712393401a8dff07c20f1c3eb8e230476084c613833f1b5100d61c487cb1d4600d43628e86806b00047078e4d007638d4344868509ce196419e8035244e3a7c6f581fb254209b21c4c70b09fa3a1c3f287cb0e16142c27e87f91d463a1c32c8e2307d210f413a827b088637fc1f0823b078e084c62a80c9071219da385c3e90f963a8c0008e0f087a110c3858e8709821faca1487b70e2a20746ff83e100aa1f5c711481d8f961c2c3f587f99b5200047078ea31d0e1304a1487b90e2600b408c81d7019a162c6f547eb8e163a1c3f2c3491b511c2e345868909a61c2c18d47cb9b524bf46ff8e35169a032c73c4389a6be37aa187c5010d121a1c3e5865107820c3c198815f1d0d09fe00980011c1e1a2c3448da902aa053c7438e23020a13fc70884b709a63934736833b04db393474780011c1e09fc223826d086a37240cc8389030643623e1c09701bd1f0613b826904051bfe2a084fb022214f235cc58709b20e0a283c0950a0d187630e8ab507ea2aca30ec3ff07de2af2175d55105d50f9600792b4860f0c1c1f28cb48c1f0d9c1c683e5197d0bae64683ef192d0b9e0a9813485cb18549ea420188aa043e6f2801fa4a21a9200dd2e70f41004e49a80131246043c422954f05d6006c00f88c1122a0ffc24380238512229a009c8830922123c00991e30d0a24d2009c0230026027c08785b305ce0b9448a80971b96377c6ee8de10d7236b2087c10f0c3a1bfc4418491091e080430746ff8c3a006c08786c7a4be03da30ec023002618744418491091e027c5f38deb1bd2478a30ec61d003603dc491845501ae24d434287c108da1bfc23391e308fe1b1c3f547c188aa25643e083ff238a1bd400f92768f83025c4ac475588f21ab237fc7c109121b1e3d086f5292a2452352c2892955187600d88c08bd70b04359401b8376006a2d4c48124991616203955c88970ae422544c9847a48ca258c46d1b0912ae15a86a4894702a437f444b847a4d4a1adc2b71bb50c9e784814f02aa448a174c2bb0d5d006e00d81c305d20b941c18973070904e61499492803f11b449d401b81ea248c1ad882706b612ac251801b037e070c29e401b8962128c00d81c30b09006e09c835b23320b9c8c182e522e20c9c25180230036004c00f81b3037e4a1c0949115109904e609c835b021e15542e685a9089504e62aa835b0956128c0e1853d02c604e4877444b90d2235c2b088ea86b70b9c172835905ce0b941ad835682730b948d08cd302723efa1adc4b10946070c2c2835b10f212c425185850956568433781bf0a750e067a8814f22310d6e07a892303861f02135c6c70d2504e60c1886a822f0cb454e410f822e043c1ad89230b8e1d52087c381021e04e4230826b121504e622f810f91820d6c491888312ca043c09c426b86b6248c441848f0922045c34291e304d6171c908413986b6248c07981171106163426481390bd6103422582ab0c3a1fec37a882106de23fc8e1461da7d61aa423888308bd723cc46b881d06de0a249f5949b01c5043e3e1811706b6248c251801b00260b942e385c9038206f43f285eb0252187441a810f06e20db47d98f9b02a23e32087c013022e06f425181c10252006c3f285c905ce0b94435810f0ff20d6446b410f86b6045c2d982e705ca043c0c1885102a23e6c4238f9c90a30d6c08b85b305ce0b947d98fb9108f0c8c291461d86b6248c4418e8d0c3920d6428885f0aca211a410c2ab2a091f0e1ad892312ca220a1adc35b0703070c08b435b88aa)) (q (ReplayFast.packedGroup 6 0x21cc42d84932546027c105867106be487c19288d890b721cc00880210212040c33994649083082c3398202905f19b43328208902f0e8c1dd47e592ce0a249cc80f310751b8e2ed87490fca0822323c1090206081437182028a8f21d43a9895c8463151c04e84ad020a006401084b50212191c328824110e6099411880f301791aa6155828908c21aa23e5c2ab0f951b3604b89548c8f151c04e864705121b3407987b1102e4e0c420481785a21d1c3fb8df12732205a403c87d2a4624223e5c2890212040c2308915262a1faa366c547013a191c14488ab12d6535c079882e8d5324549d387ea8c8f041412086cc8a8f0a2407c893b12920aac323880712ea258423887570f961a9402f89150e8e130c3fb86a927aa151c310861b253d1b3642d82368c8f252415586470d9a259a323c949055612d4256864705120414084810308c237bc48a87eb0bb61794047889304160994079951a929325e449ec977051225243a48db7127925268e6939b12a924ee49d896b116646fc3a391c921c624f6079884092770aac35287470fee24ec9d78916927725846f888ac926b11e46f3468f88f21a3a491c6f50751246e1528756922b528c168490f880e504a485c3f90c321972460c0d711812416a4a895491ff3d6485d80c720fd23e615f8105021202e470c48f388ce564a475c2a9054a205a471c7490dea52544a548dd88de101c229848691af113cacf48c78152231a466cdb70e921bd4a4a891091930fe46c148c788061b0a461c3ff0c6d1f8e32e87e305a9230634382c723e122e616888b58fc6197a44cc8370bca204a44bc6a90b6e1222448c88912ea22642f3894e9113222444885e3112d22262f285e91295216e08280190042042405e94b501810c7625984ad0d620c7435647c58c46474a3d8c2a905562102305c2a510fd11ee15e94f4863b0b142d5409d813a028e04a888e813b03d4079809d01462244461828f01e60c7441d87cb290a210437a869f0e924cfc40b431d929e0aa43e2409d8042004404e888f01460a3ca7186f50e920c742f488cd1b6e20ea18ec4a5096a028c3059088814711ec20784130f620fa44448019095a0c74252801106060084051809710b5222644488e5013203d407988b51b06206242dc85b117241bc19d906691730ca4197906890b73b6c76c83231db91ec623d840f0f6203cc41447b1927a22441f48473015603d446180950f6111ee23d80110042027445c885b01ea230c1478465092611dc9cc893c90b7216c1f7828f29261bd43a480f508ca124c4ad847712d6232415b82d090b7119442e809b020a41340819043051e039c00c8021017a40dc05580a91156416c6da8245029e216a45cc0210022027423d80f3051e0254414846510ba041400c8021020620bc05e83ef20b6410c82690371b6a02b40a78817048a202244ec4011b69221e2328de70aea4f22424cda50e0111ee44880f31026222c44984730156256c44e82b701d61c0c3788021003202f4082810307de11ec38e9093211a034c311814f110e0914424447b9126119400c8021092611ec40980bd07de220e055909c90ff0a3ca7f48798d9e55fa439c01100420424081809f040521ae23784751a6110ce2b484330d6610bc21d921104d2154a219c26504e24844219855290d3139c91c48678c7e1f5a3cbd09b20b2031c79043258f2e556c53483251e59217ea5d948490b33a6407548518d021164396484d854e548a423c6f5292921160bb93568a5714ac0b4462f8c5e1694ac7483587ea121a418c0a50d61209e31f863b076120761fa8dbc8d9b4ebc36686a48ff30a2c9e1471ba1ea1c6c6ed47eb8512336c35247e5811e46e23ebc47d0d591f2e15587c5850a1184a7f47bd84be376a3d8c2a90f4f52f40754767853e1a723b0c47908ca1ac405286b28eaf0a24a5243bb88b6026c1dd471d8156378a38dc7830e0509fe19d827e8e2f00b40a7804b28b24c1a385c4fb0bae0ec236dc4790b591b1634e842f086e1ac48f884c68d731f6433592ea872b0cb41ca928524ad1a86017833b00964d42262c4a704820734254849d0989029628092110a92029234fc6331bd919261458db68c6f113c24346278f3a0f2431346138c9a431c323461189ba1a82009c01325c5166e009954c8163004c058458f80264cf22a1c013253514c6009858e86ff004c1bf451f8026511a273c0132495131e0098d88898b004c73e44b78026166a24dc0130c6d02ce00980b2888f004ca0b44438026505221ec013276d0fc6009928e87bf004c34f40a5802602921d8c013096d0096009802482cb059496043ad88fa18c43564389865a49243ad426b88a611b4135435188b24f5a187d335046a050a185c46127890bd622993c484ff38843ab936084f7012c298426daa5e1d22114c4e9098901566958ba70b22349201dcb15171d00d613f803b006a397c6d4832f1cd900ee01d8e871c6a059c543403b806a397c0008e0f0982015473c833104523a8c1e1865900760c2a114c0011c1e25f41148e9b006a397c02a8e791c6a09b43248e23006a397c1148e9b00aa39e419887a71ba509b619884e90002383c26086530a3e1edc93792d11ba508a601a8e5f00aa39e419884e91c6a00047078689087a1a1c221826d1c46141413d87c50452199c3288da91d3e0f040aa942d258a) (ReplayFast.packedGroup 6 0x114c16380d70d0e12b425284b50212004ca87888e820f0a241698823126211bc24c891081f324dc45e82112a06201407c891f08da0a24a6840f98b22247c4428289020e03e2402c09d002103e623682ab01f20b4c3a38749100a208c8e487f70dea115456191c119b2361444080e288f74374794814f220d084649b88bd2a060aac1088591125622140d7886d050e0b3c3a3847b020f041408390e888f71fdc082810710461a9c30b847b11450846a8184ad094a24ac10881b90a764fc442a4211925622f4a81886d020643f40829129050e0aac16987471f961fdc0bf93eb275e084441189171bfa228a44fc077219a387a13fd0251ec23f248be805104fd22667d7914906e24572449c06b0a8d224693f8dc1233a0d047a848898aba017a440c083006200222efd10b0bbe438243ec10502060c9a43dc1050206449487d814f1ec121d688e90f3029e3d62439c105020644a487e814f1ec921be75c81831ec10c9e1938f0921a2054c87c4861853a431a0e5c6850395216e9dc93f70d59212e041804f0d6d0026027806b00111e7604193130f3900f6270803c9077516c03c4229866a08a241bc67b02be19fa060c00f00160302419c2952a6e1a4a00cc019075120c62358aa6905b0a2492e482985121d1c3a491c90dea470406480e09027416c0638f228c1f0ad49ef43078c1e0c1a3e1c45b0f850b9623682e49023035ca3541a78672069a385c1090e15181e2e2860689930ae4264480b848233723adc32d0eb5201e2b79242900700046bd41d9851a07623f2c29723ad1f2e15692d284231a0c1084041a20601023d8c1952aad1c7600092e08e370a549f3451f8482147a371c47d247e211441346cd88fa209c35846c188fa0a6c15d86a08d5307442ec46a190624932323c2bb2809181674e82368b7b0aa4aa245af8d0a54322a3c03324ce49aa057c1c9015d133626686a08767117ca8243258b5e4fb218bc1c929d50c161448ac28463172435941cb85b24eac8f840a3857a08ea04ec5670139027e7fd814f1fdd01be144845f01c100862de93ea80331bd43d0881c80230044010806f0032027c0e580a3081e224425284b50c0a42220e5c80300de006420784a5096a18140108011013e0c94206830303961f9411894e700bd08c615485468397200c0378019081e1d5c9e982a905560a944bb871b0c8622b200cc06f003208c449881cb060a041408481030d52191c18b82650466190c49e431782061aa418b8861116623d449a889e862f0a24152933f0dc62452182c93104621c720e5c93104621c744988019039508c6498806f003202744398265053a027423b8103280a1aa46f3831680331b04118860d00de0ecc04e82410022008404f83050bb607d49e687cb00321b32360c06f0f621c7436047b1846218343d8806f08ee12940088021096a0424081809f0c0a548410547b181e61ec407982890eae23344144231846201bc401880b100d006623b80190042368c05d83b49017027414480110042027c18285db03ea24547508ea3054647c2182c09d0212040c1058265280a0c1404e48079006201c15582a904621c6e38d8dcd1279201e14482d10e921bd46fa8910900701bc360c6c105520aac152883b12f223e445746c18eae253a1d9c289013a090445782a507660b421dad3f309250ece3a486f50d8108c60378231013a09043188667060a22bc152806f08ee00440108de7100e027c192430588c211dc14484a5002200846f38305013e0c9418b82ab0fd624543f283b5076645da3f2c8fb11ea21ba18bc90d11ea2202118c317126201bc38e82890212040c11886430fca230447582d1122a1d242ed86f5105a082a3f2c29d0fca206443d93d310dd1f964b893d3128908c6230893d05561f2c14e81f5046225149e0886e862f0c5c16a87470e921fdc37a89050d4e151c360d495129d151e079871a862f01bc16586430382093a118c45b0512040c48a82d12a0a54c402f87490dea521404783b3064a43cc0c1887a83970a74323406f84621f9418b80f308f2151c347828900de25849cc883680df11843408289095a041407c8019096a042408191eb102620cc4018811054e2454168950500be176c2ee87470e921bd4a42808f00620244105832504ca202c3588181030601bc90f864d0e7a43b498e86c1041e072a419c2892732245a2a3c5471027118414488130fea1a4444c82a9273253fc449481385121b3c37e8db7290a02544094547a5f2521404785470bb654dc8e84547864a151c154883310162066a9b87528a8f118414482d10e9247342a3939910664f04405471d9112028c9e6471b90524f4c41b43258212040c97b43178fca08c423c84ad002200840848103013a4f8c07983250e361ac43068819062e027c105829d11d61184144871d278223344054819846211e49f180f30fca0274475828900220084081809f29c2082238ec83312ba1c744a2471b84ca027423c93e311d60a2400880210212040c04f94e1041519ae04b871a864b08c423c93e301e623ac04e80110042040c42d82650d620c9404f882e864b0064256921f0c1a11e425280110042040c24992a3013e212c104866b06be0c9447288190e3a237a425c019095a487c08281030cce198c1af81c1064a3c2c425485b813a11e425684a50022006401081090206))) (q (q (ReplayFast.packedGroup 6 0xb8c170846f26711a8e2ce83ac893737341ec83db23150f2e16e82e305c2392c99c43b18bb647ba103c241040d0dde098821a86970d2c07a88be86eb0d8c0e5434b86ee0ec4470834b0ca6206c1ba4377869610241bb434b925a0d2c1e5849b10a223f224dc3cb08c62204419874487970d2c1e583b108c6235420088fc87970fa442e83b10d450ede2fb849a86eb2144470434b86960dd41d888e9128e10043b543758f1e11e41ba83cb0762256c24984310e5a22144898401076e217c1d686310b3a0f841ee805d06351cb61d888da86eb0ec407983750d47205447083ef11cd0dd61e5878f12b61a8c436872d06e9205620083f7127d203622f887e8f1f03cc3c786830556203440a882b08ea0b8c170845f0e8221ec37980c900dd206e200840311d920561d8881b08ea205240dc4011035205614484570d060b8c17087410de6524a406c34b0ed61e3c428882b08ea1a0c17182e108be1d043798e1f037a21c23c7c95710a20ec420088f086eb25a41ba883c8f170bfc17e800b2add1dce17e910309ba1a623b5c851128d1d161ba8851127d0d2e1a583670e8a0f2e1f4837790a2244a1bac47307961e2cabb434b87620ddc1ba845f07620b7416f878f01e620f4421881b055621fc40a85671072144c204834b0d490dd61ba83b106ef0e3c079881a86eb0a2422f82dd05c21e3c1bb826505460b1c41e846524220dd416943778f1e117c16e82e10ed6150c42b82a110c61dcc1bb807701e62032431c2890d9e1bf470f933f10c51e3e16e82e10f1d215e21e80f3101a4be470f476b81e620f23a2c74510ae23da1a5c74d0ed60d2a1bac7490aaa0dd242bc3b110ae221c477888592a21004442488788ea0ec44ad88f112ae1004428485790ae256c3b6895090af215c34189570edb1db43ee485788be0a2442b474587621d142ae88f68e8b236c47b82dd05c20e3c3a2488590a225421d8c3b1110303cc412487d8826221a436c8511055217e4a6885185ba0b8c3dec45b012e25bca4a425584aa4e5a3c4d5590edb211c3a44707839a51a21bdc76f06f50ec638383b112b624e41d8870708ca124c23b8475056e1a0c48c80ab10f6116c48943758eda0dd2383c9330e0e1ef4396c9190d020b8c170847301561e244ab84610e5a1d0443d894d0de60abc34f88808f1311cc17182e107de21443c447bd8e0e1ef405589188f7b11d415b89330d02118443d4707876211dc2498463089a10c41e0893310fa1c1c3de8913125a21b404b84030152217a383c68105c60b843a0842d0de61fa438392591102496c442895711fa0a5ca428d9128a20324a309196910b1a0417182e10e821bcc6fa487d88ee24cc34083b105c60b8443e87bd0e8210b4379870724b2220431c83e1014e51446fa8956910337d4454487d8c8e501415188bf0eae244a43dc2e305c210b438380ea8e5b0b8c170847307f21cb43c4c789079521ce2ae87f890db246492d88a490af0b8c17087410e8e36da3dec47512711e4e2ae934c8f1f15743a243b785ba0b8c2f184592502366a1d8c3e905ba0b8c1db87810762116c3c9477f8546376a1d8c7bd081a0edc3c0877f07d211cc1e5878f0e0e55dc05588c5076251444ab47bd881a0edc3c0877f07d21ef422d846112a11ef623983cb0f1e1c1c3de88268eff24fc22d8856876f10341f48789076e10741e5845b127d0ede2068413076e11cc48c43b78f120fa417182e1079624fc4b183b712d2215c3bf87850e821bf4341896d0762525446548698582150a42bc3e905ba0b8c3c9c09707710ede16e82e305c21a042f183b70f250f2e17182df01560f2a1dfc29925250ef61de841f077d1c5e14f85ff2881084e109871690ab101cab14833881e2172103c1cd040d209e17082e30e590d461ff8e0d06a21fcc21287711185208e23286730cda1a74132937c901337d4402c3ff18b1004615d829b08ce00423d4c1cd2a811d863a787710e8e1fdc155846d08a6225c72846e381e6282a350ccbb012e2f820edc1db252a0462008c0110d411b0600886c08d9b0044366465d80221b8a2cdc01110d1163e0088826814b0044052454380221d82262c0110989147e008859a89cf0044aaf40b1802202c2263c0110b1d12de008854286ff00441bf44b38022147a256c01109cd129600884c68937004425b44998022126a059c0110165111e008844688870044221443d802210f21efc0110f510ec600883de839700441d8402580220092084c4c11125041e31892b2813b101c92e40118022070404e8854820b3c5c0aa9120813b004404e85cb10f9027604e887a82073c14081911f029e3d6a081c15502a23c5207cc1c301ed0276008809d10e6172443e409d820a040c04e90d11fe200440db80f8813b00440de886d020a060c75c814f1f49004625984ad094a04140818011036606ec2d58927020e0274439858310f616dc1c090ee820f00440df885481f3067c442409d80220a6c0e54011924e22f404e81090022247c41182a9020d027607c8109013a03da18ed259239646fa04ec4b3095a129404e831d0b5606c429d887d10120aa43ab8856863b027495682d50e961b24232869d0bb611e418e860d12b60fa432e88e2821303e4084849911820a7c44784b588aa543a084c109093303cc48f4109926203e4229810910da08462af88328213) (ReplayFast.packedGroup 6 0x24fe1539524927b157472842df89060b7c07b493b9c5e271a496c20b0aaa39d245dcb0b11ea31ea40dc1c104951f2e04b83048c7f4b9464a45939c3e38bc56f42df8c7e164c16f881b19de1f2c676481b85be164c6d1892c85bf164c31f82de8dbb0ffc36e42df85be206c49d884d166e1f2c59a481b85be114445d82a708a20a2440d893d091211b402f855d037a34da49ec28924a5206e69d846d24a90b7e16f881b12772b5447a8bae90370a24153881b1b462ccc47a8d3885bf368c0de82de9037101ca9542df90aa34cc92f82df1a7118fe31f859312762e5c1538455103524ee228863f0b2623e440d88bb976222a6236801f0911206e216846d101f0c1404b8d208c7f368c2c9892d1b46164c2e0863f10aa2eb231fc855109a2cca2e0cdcd0c7618fc92f82c71b46035c15081bd11521a6c48c855126da206c9fc459587b20df22c9c5c12a76203c3298b7f1176321c6d18c8908da0ad47308b23091220242c985950f421bd48e68e2f23a24d3426185d11109203e2e08c6d2a5a321c47a848b052e2bf43d091cd1d2206f464145c198da2dfc2e0893b1b4611440de8c8915fa31f42368077101d24ee2e08da308a2320c2558c888b832dfc2e08dfd08a224c22e0c2c70b820676219925b0d9a15c449c8c85183631f40ce8bd292730a7c301869a8cbf025c5ea45c1990a320ca9695950e661e943d18afd0d961b2449c85c10b1a4acc306865e927314540dc8a7485bf163416f4937850e49d23e5c4530f9524d65ac855d16b524ce5bf8c890b22320a498cc851912306ca969412925b2154675492ba90618040e5492788fa496c42d43e39d3a4c4411383e29243164455144f58b22370a272c4c109c9084e27a82129197232c850491f880e0ffc67b49198b5a517ca014917880e0ffc55c491586ba0d5c26992789227286cacf8c3a82c310c42178160922345647958153221524068738900921b41cc7a280c7215d242621888e327460f7219ec349067a3cba483c907118523f62ff88fd19e9241614e91de91fb519c930404185fa137402048fb9a4234749c98c3c91f30aac1538bb091ef0a941538b6e91e3524c68d48ef812e33ea476c4670a3d189e279862691d712dc32e48e988fa4f8a473c9ef29c6271a3ebc7d723ba0f72472cc9529c62f6a216c28908590c0618084d31e15021e35886b3010e4002383c2410e0d238e218934691c3073411d456f8afa15bc0e548df9f82407c88e8f5921e646a40a7813491b707b42d741eb800207aa3afd40b034e1d7c8b248d98a5214bc0e5435181320d422ecd41d100d0e9e1d385d891ab32149c98c1a919f101c1ff8d1c8f970a2cab246178c2e1f2a10ac131042923366c78d8b0cce4fca465c0c720c923161ff8d4491830ffc69f48bfaa5253146ad40a3827e028a45ed2f9292922ce22d887e894b506c25248b1894a563a457c407040122b6a0d925f1b9a18a631484b69157026406848a98af615b40e548a589424c7a3e3c2a70f8d228e309827702dd1f263e48b2c913b11bc50f489b8aba157c59048978512227244ac5350cf1223e57794d71349221e15582a518ad22162f887d30f291e762568dcc87570eac181425f84be1e72425c25f1095002612f80088d6f097c35b47af84be1eba3cac25f0f291aee12f86ba910305c4058487b85520a9c4dd4871812a025c602486d855e02a4433c0972b31218e231883d8826250a413c5171ebd149e29381410a1920962098c628f8f0a945b946138f8e184a40ac3a918151f26553810d17f11ed638f81588ec307346fb4745814e18342258b648e7f100c2f1938b27351cb63a991d5297d1bee15085428757003c1d5464385561bec6c2442d854e49521fec5010d0a4b64a2f816f1b3e073425743eb809e01ec018c6f5239a097c14b8461290a038c748808300624d221e5c7612ab10d2e6d58e0085c709949c342e18e021fec35394510c1a029c22542df85161ed216ec2f9281902e605c837c84bf244c41e88bf04be03c4412425f8e8a115423782dd05c20fac39684870d02097c3cf87a1031a472437a80a705be233c0558e2f24b225a444d88b10c86112a170c2dd0e8a11bc431845505c60b844bd8681052e10b439f88270dfa1fcc3d091d10f92255a16fc2cb01ce0d2c07b42dd85ba1d1423780e710c611541a582df07d61cb424383cb1cee096472e87a1069a1bd407b841b0c8e524c4ab43f38542363417e910309ba1a6a1f5c0e7069603dc431874507e60ff216ec745102a1d1422a872d08de097c1f58db10e8a115416f82dd12c6531c6cf83cb1cba39dc1a6922c87d71d1422a865307d61cb41a584171ced218e3a2845505c60b84341846d26720ffc489485f863e0df242bc63327c610e442880c3256216742cc844729da072a428c1d128650b7649f82dd1129210e34294c71b3e0a7c2ff8431085e15c42b486c5094a09bc2ec86ad0b3a111a16ec74529c6026c37b878305b90dee1bd86f88c5718d431581ca907b1d141ff88509073216c78548338a364b62415c3a71b9d06760e4819c903707b40cc44338b3210ca3b5c47f0ed50c5e8f28316807300e4785481587fe0fd449f43fd87fe101c4a643f387fe0fd44ab8647127d0fae1f5896307fa24fa1f5c3f307d6253216ec2dd05c6113c1dc478f8b3a219a3b5c0b301dd1d161a589208e5b)) (q (ReplayFast.packedGroup 6 0x1e8437a91cd1c5e52143488bdb011e176c12087a884d703c4329845112d220741fa87a10dea47347178e1f037a2c24a8c886515a6125c13586912aba15642b1861b0c42221207cc48301f114d633e8235046614d429293a886d71144011858501e2504496d84870f3e1e843fb86f50f0218544bc8c9f192a0e8c04b94930f860ee412c836b267125e6078896928ee4ebc1299493170125a60788c7e8c2b008c2c280f11909161651d845112d2101c24387a10dea387c2c2861503862e344b289fa8c2b070c64f458592d225e4a588615038616124bcc1bd03862c024b4c96912f220743cf91c906b6070c4fb49798386326a4bbc0f1193d25a64b48a4892eb03c4580497388d634aa4b4cbcb1ac225961598db092c70aac1528c3a92bf0e4c245419daa76567c60c4023804625946fe895f12c606744b4940718760a943ab8cfa92d3257c0ce846d003e230c671482985121154414495f92be067463649679c5e2f42121cc7b15f631bc236824292c7008c0ce895f12ca37f44b48963185e0a943ab819d19c5258e16194a9014e31dc57d840705261b0c63745958b2a27aa4a7c8dd241210824a6c139141d22a671789ca900b04340c346dd87b60f5c33b46cd8ac225c20cec19d12ca008c0db8dfd01e20e4462186cd054a548c0d78b3086f31584654419d833a25946d1837912ca37f44b486dd10aa54f462246dd90aa2cca1bcc96501e21b741bc896319091b764b28da303390de64b280f112d22bf212fc46d1911015e02b825e833b259401182c31bfa52a4053896706f206bc4028391033a1b744b98d53129a0a1c36146dd88a2548c5798b3d05121b72402c02312ca0de40d78dfd100a1144454437992ce259407886cd004625944b381af01e211444a78cab161625242b0834b00ee0de437c494f804625940d7845108da12243d086f51c3e03c457e480592e654f44a7880518a125ce57b891b168525c6143952304ba1dba4b7c2ab297d25b615e929292d706c44ca4969835e008a4b3c1b7004525964af933092c7387c37a87a12b2925867178e1f1331257e0d9802292bb04c48924959855a4fba4a8c79f0f42472437a925912a1235e2b28d6a8edf387c03b94ae899b38bc5704243918607be90581388047008c0f78243099a03c40f78a0c899b039c677925b0999090e0f78b9703de090c2278ce2848707bc011824301e22832121c2b50ede25640f7802319d216449da91c707d2029c0548243185d1dbe4ac81ef172e115415a8ce919d60e862c883a08a4f38bc5b044cd941a338c61783ff11ad07be26681ef12b2149c1c888f51a6905861888160899b25642938391099a008a31cc40707fe2cfa1bcc76f06f118162368a28848706fc31c82430c0a4bb24acc1c30045255e69a87991661149e2938022928b23344a249558a0a4ea24a9c55d0ac226aa4a8ce1f15a1253e70f8af6929b0ffc6a949459c3e26b2466c45108da12243d086f50c1212ac1a589968c13387c4d444a3978e270c56e846f069507be0f780230946070c1c88d371a3611b41ff86370f421bd470f84cd83762cc2251c1ef0046070c22884a308da12243d086f50376182426644a383762ec42518d368c131e8437a84510956387c598452785b64522266ce1f15a9128e3998b3683df1334011925b08a207bc1c881c3128907be266802324b6191c22881ef07fe101ca9984a3189d07be011847d05761ac48cb83d9038611f415d86b10c761b0421b924d0a02191c14d868512324b6424f85512b42182414081ef03d21e5a266c0f100450c5618a852687c7053c26641fd87c6515a0f5c1fd03d50efe15c83be8453055411447c585621f12428c62d10a1131615e84c490b30aa442c47c5815a1f12427c32d109d18d615382a516d9165650b88af14350e3615382a913690c1e15382ab0552270a16fc2a7055226fa0cec2a51885008e466819d05be0e3431a8b8f060e008c661893f0b29008e0ce82df071a18d45c78451060e32e41ff802313fe11bc24387ab0d9e24dc2cac1bd161d008e16f838d0c6a0c1c65c83ff08a206742ca8cc500463792478c43311e120a6957882905a925165118c431a3623e61ff959e8c6b18d499848f1853e0da422184310d3615c4223858f1b9d18d631a88cd833a2e5c153882d8eae338a3e7c455105918d631a82df033a233447888f90f9d23c647880b911ed23c622895232a0a0dc402f81bd16691f3e144875705a2347c3e78748919b0e445d58d3505121f3c15393708c6b233416f819d1b4623e42088451072223c42998635014221fc6df8bf691e32eac14492750e921bd447848cd833a23342288945119e043a4a2c8f912631d5c69048cd85be067446688cf0b2923361c88bab109a17045984585936227dc2c289fa833b0b7c4a5819d18da321c47a89448e8319dc31c824a833b4cc40ce8c6c8743101c9da4369853e110c34e419d85be06744a6838d08a211fc6448b7f18be1a0c23682b5126210442998c7d07fe025c31a8bd301420ea414786f30dee1e0c1b487410742508460d81c90d86416c39e80a7119a05b457e46358bfe520c6cf86770c6a111a498cdfd12611b361c88c82833b4cc46d182c7033a25322cacda324b60b1c21986cd0ae224e41268dcd0b2a454a4a6c2df1297320c1c88c6c9293387c585494787fe31f24a2c1bd15f9) (ReplayFast.packedGroup 6 0x15a4a598499112907aea3788aa824717a4a6a40f9853a035c15f8241039a4f2ca33820527f2048c0f584990b3d03162358834810f021c06280f900460d2c144842d28da114440e87a10f561bd43678e1f292a4cfc576445185122cb470f86f50e924cfc61f442d9052287c40e87a10dea387ca4a89a286970314043802301f209644148a1f06962cb470f86f50f42349c5d384070b42122a1a5c84d16590966ab0881c82770a8409d408781f2008c062834b0c7e021a12ac2a504aa4cfa043c1bd08a212140438259058e51b4456856d0f8e21fc5b240878542066c21680d7058e1204a36925f1b9a15b4043850110e24b6483286670d3510b63cc8451113a10b2242c1bd0f32121209dc1cd27f204ea12cc1af04b1121642a8d2686970314011863f06950e46153957e869706f40d78d29174e3494153893c84b320a44dd4015802a0df20afd45f0b56141426440c582be008c0628c7f04b2114423583f51b56121a12cc45108d60fd424387a10f021bd43cf825915fd031607880f9090a057c011834b018a11441fa846b090e1e8437a848303861d143048391232e105ca638d9f085e15542df858d24991d1624183f508a211ac24380ab12ca12bc85d84170e2e06cc4a844af853202fc1f281cd047a06fca6c40c58386161c22883f508d6121c3d086f503660314304895307224682062c4511b62094c4b283f508d6121c3d086f5095e031470f8ada8697057c0e1802306951afe19093668b2744146a844af88a211ac1fa84870f4247344ab448582be1144011848501e231fc23583f5090e1e8437a8592890b120c07b815f0046070c1a5845107ea11ac24387a10dea387c4b08e2f12ca06cc567434b913a2cb41a58d24842b0ab410a415f8e8a12140dd80f908a2008c99882c7037a12bc2b686bf08d60fd424387a1239a06bc0dc814b0f4a1ea46e6815f12211f060c787c08f530b1c06b871d1b9a1b160af83268adb0a7434385ff1b3e506c2b686c48f4b2a043c98a7c895f03e499880230372093c16380d7053a373492f84af25d614040e586130ba6063c9ac46bf99321afc64e448b89161e661c88d248f1b230c68b474581f21a1c2418485039a1d140d9881101ed1d160dd848501f2008c3a2845107ea11ac24387a10f021bd43cf81cd053a03e416081bd0f1a1c5c3cc80d709024fe409d8259191e324453b839106d504ee0e682c1047e04ea3ccc45107ea11ac24387a10f021bd43cf825913de25945c0478d837a11441fa846b090e1e848e681cd053a0b043c680d727f24aea3cad1cd0dea513a3c6c4510f1a1e4c5c3896513e90486343829d240e05c409080b106f91e365c5896513f11d160e6829d058206f464c83910d7e327438b92db1936122c99880d709024fe43a2836b14f204ee71584430c8204ec9194745858208fc1b58a788d7f0e444048c8a890b06bc011848512d2121407886bf17a509661d194930f86025c12c46bf88a211ac1fa86159b42121a242c4510c2a06ec23583f5090e1e8c37887a10dea24ec4b28485012a2d7230ac1bb18fd0dae3d186c90f4a1b2c28a91ed286a549a08ec1cd047e047410194b91c5503e61b580f900461afa2d7c1cd057e035c2d78171053a4fe430a46bf9a5618fe228846b07ea24ba1b5c0f90e8a0daa2c2c6bf0f290dae31f80f900460dac2c2874f0ee211b446187490dea387c59c4585855652fc8df8aee86d7161407c8023055611441b586a50e921d3c37a87711bca548c8e28b47011e081a1b5c6a50e9247341b5463f81f2008c228863f037a1e3416a459f9102167a3c6c46d08a21d3c3b88de51c0223022c2c0f9004616143a2c4510c7f0fd4087458597f211b41558451050a49741ff83f51a2d081e2ff820684b30ee412c943e89570dc475944a38c461e32242c3f529ed03e607c8023090612ac2519411193e32ac07b881d07ea0e441a587a10f46121458591cd0de22f6c3c98cad0b0a308c056863e8b0b1a1414e80d7057e073490393f902e2161430ac2410bfe048ca33849901624d4a2c2c023193e0fd42418417232d128e01180f10366114451d858507ea121c3d086f50c2a0e440dd84a312ca251230aca4512ca2f1a2c2ca3b1abe0d2c0dd8b4a895703e401185850c2a114423683f5090e1e8437a8e1f095606bc57e44ab88a2320c1c884ab16fd1856236845119320e44255834b170606bc580458581e216140d9845108da0fd424387a104d618541c881bb1199185637a81bb0c111616078846d08a218542c283ff11820e4425581b31765185607881b308da114430a83911c0212ac3cf87a11376472437a8d0b28a238bc3a2461588a228e45de88c108da121caa4955d0f42029c30686f5089620522c2c4510b0a28e41c884ab036626ea2c2c4512b3e314c1c884ab06962dcc0d68aee8ab337c44d7947713c90dae59687991a5103e60db80f884d70adc6d840f986d6008c07c826b01e2156464f881d0f421bd42c2455981f203c42288559103a0fd43cf87a10fee1bd46f88e1f037a2ba456985932aba090414f81cd0c1a23f42cf455981f203c4a0881bd0ab2230c645426b804603e41358977103a1e8437a80f10b0b06f44a4426b80460dac07c826b0ac620743cf87f71be203c460d4563804625a407c45598f421bd470f897484d71144078826b193e32b440e82971176))))) (q (q (q (ReplayFast.packedGroup 6 0x90c00391bf18f1001e05680c50f561b3c3d091cd0dea1e7c39c87270ca604840eb801b010e32bc45b84971b2252149a691d1011e024c261825518ea0b942af8557035e06e45be8a73000e0dda12ad25f0b420dfc0de858d16fa047c57d895914e5090e043810f01f213d4103c455018a1eac36782d5183106761fa819d036a081c8e08caf13b903e602c8121021e006c04380230576091c07881bb017e070c0df81b328e203e40da90a081f3161c6818c33153233fc5cd889b12b90166043802301f2339413580ad08aa03143d586cf0f461b2437887a1239a1e7c3c3873907ea11ac06880d30056090c48582550c3231e445b83cf2a4e086c9a685dd0bc20162121c24318ed09ae043810f08aa03e40118ce508d630646ce8c3881f303c422a8023010e043c07c80c50f461b2437887a1239a1bd43cf87870e720fd423581b504d6567c40f8a19142e0a5ca428691269a186404985dd0bc2086c1e7952701a6016627b8059066a054c03483d30daa155c3d7426b88aa27744b281b316d903e66198d01080e567c07c4121821e021c011812101e20dac1fa846b003209aa1b5cc3308aa2fb43058c7084d72f3c5e88243854a1f3a0edc4cb03b506d605680ab13b906760ce89ea827710cc1b4849d0369043e00d80870046043c121826b0a4e20743d586cf05aa1e8437a84cd02762bec09c8c6e827713342c28c7528da31dc24080d7058204ec539894b06d51616219925f1b9a16742adc63d095a111c49c4527899a31c445e8cf0899b1a1c14f92070b5208f46e685510c8212b4221893909b64d62135c01b048651b404380230906247c20b80a120fe096604a809717d5090e0878483024203dc00d8717010e008c241823d123e105c8a941b58b3a166a090c087004611540908243018a1e7c3d091c90dea38bc0da424398e220a4508412188aa021c0118ce5018a1e8437a88a912ca06cc293410f88aa008c043801b021e339406287ab0d9e090c12c826b0b2a1e848e681212ac20b9663a842115f509ae12184550046021c00d810f19ca11aca36826b1a26367463c426b84b2006c12184550046021c0878ce5018a1eac36787a108d604841358d9d28da2c9c49b81b7173d09ae0438c6c82430734090829d0f29096622a8023010e043c67280c50f421bd471787ab0d9e0b545e84243821e4cc2103ca192aee31e20dacbd12aee22a20d6c6332566250428281cd01ae0b04343816e821f03c422a8023010e339408781cd047a0a6406287a1010e37dc50c896503662e82087c4550046021c67280c50f42473437a88a912ca149c0da810f1c5e2fcc21081ad0999043e22a8e2f17e103e60788a108037021c00d80231a0a03e412c8c7a81f3008c043801b1a0a03e41fa845501e2244a003c61f0c4a001a07cc01b010e008c07c810f14360a6c3428d0508aa20743d086f50f0238bc5fa823d039a481c67d88ef027243d459485db031e0812087cd0508aa20746d887a104a61bd4a498cfa81f3008c043801b1a0a345422980c50f421bd48e691d1290a38bc2ed808f196e2fd200dc01b010e008c672801f010e30ba00fc3f508da0ac431180f9083e376200dc4f505ca0fd400f810f010e006c15f8207053e073412085af0486115447e8d7f1519081e0438455018a1e843d586f50d9e259ca808be88037156c103808f08aa09ac062801b13d5156e22a826b13d629444e542e5803e021c22a80c50f3e1e843fb86f50ab60b94636455b98ee525467b44f5810e008c672401f81e2007c043855b09e915b696a81388ab7156c22a826b018a1e7c3fb84b1036626d22adca1508aa09aa27ac087004611545088cff19e206cc1ff84f51735043e22a8023010e007c2ad856d018a1e7c3fb8df10f561b3c3d083f50b0a16540878c19079630da2cac2d518f1043e8e686f501ae043c25884210796259c5be8afb039a476414e80010f29043e0878c748b0b03c42ad456d99fe340c07883cb18e1156e22a801f010e156c13580c5142a28643cf87a10fee1bd48e68df1096222a43a989dd136a267c0d9829d0c1216522adc46d010e008c2ad8d028ac702fc85044a388da1bcc37a86fd0fee1e843fa93eb29d2122207ccdf1015a128a00fc4550046021c07c801f07ea03143d086f5238a0804477401f9a0a11b4678801f1185156e4838cf081f3115407c41818ada1bca07cc63f0b7e158c04380c50f421bd407c85d3289603c412140f98b7e03143d091cd0dea1e7c3fb87ab0c7e0fd42b180870cce075c07888b718f631e46f88297290a36449a691d11832024426185db01f22bec0c0855b0bae1a0c15a955d0e86186c31085848ccf16fc06287a10dea158c04385d28c7f021c2b185bf018a1e7c3fb80f118f631dca3b85d7836e2df22e9c0f112cd16fe2b18087004603c463845638ac6021c2df84550c7e03143cf87a123921bd471785d32896175c4a6899e8c7f1154062879f0f4247243fb86f51c5e174c2eb89eb1436286414c86091be22772304c2410ec1175e062879f23920d6c4b28c7b036a2e8a2e9c8a906b62fd22dfc4550ac6021c0e18c7b04d616522cfc8f919e115b63c391e089174ac44a089551015121604a94ba802b497c2cc85a11b9a0b1c06b86870ba6175c6c78281002a05ea228c0ad01562762216c0ad0c4647821a5c29f0bfe367c12081cd0ae2) (q (ReplayFast.packedGroup 6 0xab4652946d13e50ab600b82a103c651b44749441145a284c4e889bd146e176c22b82a729aa21e43c241e39a1a305c0f18bc484c702e464082a91a6223a469195770e02472437a87470512524cabf8c0681730ab405c8ca519462f5c63989f304c637f464b426388be0fe40eed4c3010d02e613182ad05c234345f78a1305aa1d2c37880b903ba33f2170c2e116ce117ca8742e183c62fea156cc81055a339a158c80d16cd0ab65fd82a91019098e6848c131782078e153880c82030a9c3ab40c3855637bc3ab8d3c802f005c061810101cb0a7ca1540c3965e005c0e1801701860404421834b01ca31cc6798963050e5292072c2630186078c15880e52a463232072c0770526078c1588101298e113404b80e50de61e1c156829300ee005c08094c7089a025c07286f70de2367c2b885690bfe0b84a41862b088e149433c867704921044a918c6501aa29ea170d523192d0ab6238842c83c7005c0808d9f0aaa0d2c60f889f03c5098e00b80c30202531c2268843069634346a680770526025c07286f32392098c0788ca529f2548a131c8430696316c51f886b24b108661fc939c8187005c0e182191901005606180148433098c155821884c7040407b8017055a0054a7c8262802b0a7c92f813b0b3a0052156c101002e030c6868e1f0dea1d2449b81b71789098ea918d0c84330864a5f423182da081e149876e83b3503c1329423070a0f7c3584101802e070c08041c98526231a080cb2f17f607640808017036e307c0e48017170a05b41568263021a070453d41d9820207620f5c7c5015a0fbc0f541e3836e2dd20ecc0dd1881040600b81c3002e06dc640823101ee040410381d916ce24dc3a486f50272301a0ecc01710ae078cabf893703b1078e14480170e921cc43c0821908ce15d434c80950bb6078c1c2810d1bfa0bb455a861d077908661bb87488203086407b820704a20402118cae515ae09ac59d4101857e005c0808ac5178a2d4c60b810d054e0254a918d0d29e615d4a1183852082162c0774101857e3734240885f04620402135c2a71165040692d84170b66400c1ae8cc9229644fc1c4913a81a302540688101010d08661558219182621fc22d8d4884330a2407b82ab05a21d1c3fb93af1bfa348a103c1c1002f005c69641e1847a0734268853b291213ec2644187a81a01741ab4017802e03c427a4101840e1bb200bcb2f09ea06cc08089bd030e005ca6384670e66284a00bc187002e040451f89bd293213d451e81bf0e66284c23385911322078413589e283c3073411e94db0bb628b42018097083d040627a81b303c2005c1708219298e119c263810128c61c041bbc6f506ed131e5e287331a19086617082191882518c3828801272a4fb45e0441f8272116c9ec4101820230d2170c4f503c2086417086f5027234621bbc1391c3e33ca10cc0171a61078627a81b3030f005c27a8d3105360ddc233869d037e4e345fd85ad030e2aa408690fc830f16445d4401783c2061c00b8b03134e0aec59d8097083e2bc415780a9098e2d1423e94050d622d3c3068218898f02a4157847307de1e9a20fc9a70e2e08f492d8b4f082e2d1425783f91105005e51084f5002e11f400884c6802f005c20f856d1a31005e0c3829f039a13d411e925b037e12bc0d9954708964cd400b800b296d061e5978bfb099a119c14680f729e206fc2ed81871322025408681e30e6e0b5c09c8a2c830f119ca7885db27ea15540df86c1012a0a346918aa9021a078c397873523921c8c6ed825d030d13d60f08c80899b078464084c783660dde1bb8ce681bb0a9414380dc88470a7ca1841e185aa1d2437a94951a3107761fc94c31b31037604a957f039203743a441d985562f120bfc17f0ad615e4475858f030717ec415417f88ce55b490e88ed0c06169432e40dd8e621bd407080dd03ba0784211818302fe076225ec4731a4512161fe869888530b14a778429098e099c24284b7095b21140e544858bee4912214c4a70b4a22c220fcd2321c631021fec56b0af212b21f6c57911d90f4e1f786c2879f1d1c2149538877701dc41040a5814a1ac209dc78f11e1030e219813b018619042ad426b84d64f821d2c28905561a0c35287490e5611d4144845f05561a94a8288590fd61d1c03a8083239200240764377965e1ccc5d4410195e21ccc5ba40ff81fe040439e436b8b2216c2172c29f0a8509ae3ff87290ffa1cec30b42558bd20eea0c2c077030a387a129c2c724be373406b948b0a6217041fe424388be1faa10dd16f23260cfc7a340db89821b9c01980da833b43bc7a58155233504861af84fd06ad043e318875481f3507c1bb40159b9a00543264087890a38ba00dc0f900b20484003801b010e13d4235810f015a0674a638dcd089a1834062879f0f561e1c36791e1237e31ba0cec10f09ea0164003868d0242075c043819c840f107c368419d815a0fd4235881d0f3e1e8c3d587390f0e1bc436486cf237e31dc30c890b07da4dbc1e79527079a086c0698093009a054c25e8335074a01a42f987d30db1043e27a8059021e021c10340f9a66201660788455021e021c011805901f20fd4062959f0f42283c37a81bb0272267a07cc59f1421016622a8c331862277406280971b621e841299340800f13d422a80f900b2043c04380c50f3e1eac8e486cf033a) (ReplayFast.packedGroup 6 0x1bd46438df518f901b60838253037a006c0788c83190e31f44048df507261bf462f87f5275a01b2083c0f1020e54b40788c7d15fa0a4ca6186c2842b207463f4181914e230a083d46d020d052e0c09492820f03c4083814b1b46321c63f8453018a1e848e68c830ea62bf20a5c14b003603c42418da306fe14b42b983df06fa07041c280a705ee4d8c17584151e02085453b4217815a18641e64215852e1b0a0afc15f0aa20efa0bccd331a364f4c69a40b9858e035c92f8dcd28be14040b98612802b001c0bc801b08ce531c00a846d08aa03c4a9684870f3e1e843fb86f5190a02e463e88d528ee06f409c8dfd165906b615a8b3107422cca0bcc007002a11b40788c87120e31f20b0cb33121e2baa05cc2b5190a0e84641401581e23222003c00716c6001c0b08bf6800f001c00a8179017236f45d340b981721e820bcc3f507fe2eca00ac0071bfa005405cc6f52892471204ec3ff174900563a491bf16dd001e003801b002a0a7ca1880b8802b005405c82c70d0e194c06b925f1b9a140404e829d114603e66e6925f0a020b1c31d856f123206e424f817306fa24141ed83d9122a0c0c1c2409d802a1154153842d2a6202ca00ac01505121154153809d054e11ac3ab8d16802b02e40bc860d1bfa194c00a80f9188e4f4c61e40f985120a9c1be81c10eae029c07c8aa482f3373405cc2a7115e24c2003c3770036001c0bc8253054e0b2c20f81b9035a094c1638dfd049e02e20d6c57f06fa02141c240b98afe47bc06b80b882f3001c08381611a39041e083829f0bfe1a6c92f94311065041e4218014800f001c0bc829d07320b1c34380d7020e497c6e68501035a228c6e6860d053a0b2c6fe81b9049e0a9c91883050e8e1d2404b87391bee313c55c81c7042d06b61538305012e3552083c42d020e0a9c91883050e9e025c3b8881d1a2d06861fd895e820f114c153810724620c143fc874f012e15543b8806d197210144af4107820e16340d682a7060a0bd4918808f012e176c3a38c4d19421c9c39c8ab702620684130837d014e08520bcc39902f10d961ff83f511824f0459c417988aa0a9c21680b302c30a9c3e540b39a364f04595406d820e10441be838505f202cc1b2806d02f20e1c0b085aa885b0a9c215c7571a3d0f7e92f859d0b323734163848328da0dfc6d19321029614b42b981c110be0e1427384e11a8610547808aae873306f400382a709060e641ef441f883e54a43e7441f88d6349a1efc2a70eae34721ccd46d06fe368c0a584a1093a127c29685731b9a070442f84e7070a10541c583af064e1d5c544437786ee0e641ef43bd812e346a1ccc46d07320a9c46787ce8733343c00d437786ee0f7a0b8c17100d90dde1bb8399037a11b41448643120e346a1ccc1bd08da0a243218d3486ef0a241cc8377077a2cdc3218b3086ef0f7c49b87470fee12c41bb8d348733006c1cc83bd166a241c595439987320f7e153880e873324dc3a787710b660ddc1cc8d38877b11b459b4377927e0dda1cccd0f1a7611b44618d1e86ef0a9c49b87470e9e0bd472887f70ee2130c229846d2ad2379424488c30ba210142f883990fa10cf61309508857f0aa445941df802e0afc0dd81b3037e070c0ef833d182a30445728b6714d6183c60b433d857e0cf40df81b30376005c5978d2f17520ef455441df97f60afc07882bf037606fc19e83df067a0afc0df81b30376005c5e18ad714c226f40ef8376883b4b6424e91fc87bf005c6978aa9165e0ef608680950fc90dde0868bc10c8e2eec00b8bc308c2565c12d9508867b0afc0e18d2c8663054c7f242bf857e3202076c2a924621d1c3a491c901da0fac07542e185521cb215fcbfb002e54546974243850a090a040c26701010ac60a7904e855b436c793815522a90a16142833d04350a1619b8343068a3cca139c16704a1098e7a3932306623ce2121d5851e89086697d957a83c7067c25d41d5a1c245640aa8f2a8287135c21585888187453c83080cd1e5102e6a2187c111b502160429290802f005c6c68017035e07540788143002e075405c80c30b5e078c129826304e6527410c8131298e10bc6cf85ff0b5e075c150819504160ab413782848287078c00b80b903aa030c2d794dd0286023c12982631b3e17fc0eb8273048604c4156c1950ca605f4346912b1f4a4344265803302361c3c3e985ed0ba21b148964285a6ea050a129d44b04a5090e53d8a9b04862b1210cc28514f5030e00b81bd03c60754061824f0432098c15682b1221611fc90c93f70286016c1f3800b1e56022446542198172005c12981d4818702e400b948b03aa035c15081cd057e4fe43ce82e11bfa105c10c80c322a6025c0fd907e818732346a680c31a910b860ea801701720a84342920703221a6a158c64b0bde105c10c9150855b09cc131813114f622f455a42858eae2ad2139cb85176a4bbc3ab4263983e4bbc3ab8c4a83c706e400b41d5802e06ec07b40a5886e10fc05282728173005c0dd8017035e32045fd8017037a0b8405c92ef002e4cec15881d503c60ab4142826283ab0a8434282c709023734252817303a9086610c88be85c302e412680a1012a419205cc017037a02e2158c80d142502e664080b90556098c15582ad17f60a1615582850c86107443f42ad85622e72131cd07101a304205cc0b904c6))) (q (q (ReplayFast.packedGroup 6 0xfa42ed80f1070a0bb40f6c4552a3207b43d08487084a11b412f87bd1a4107b637a91cd2926474464982011ab1068637a8aa52a32524a094c0a7004618040788d0f090607b40d080c102523c2c30e8211954a07bea8c86c283db0a0c0ff8f0b154a0ffc36141a1804618040eb801f0586035c0d0867d0c560f6c94481ed1e160d741d78a868343008c2ed80f11a1e10444888aa52a32025ca4993cd0dea2b2454887a1034106960d580b50292002ca6e817fa68a08220bcc4d12695058627c860723f247ec2d3867b06a612320afd2611a9503e61ff8aa4816b14a48fc84ff0355008e0eb801f036e008a029d0af079245fa011c01b00460f040eb801f0586035c029925f1b9a0df40d285a50c260a640d892b90906105ca949152816341948b08a03226d014e0eb801f03620d9c01181d7003e0b0c073819b00a603bc217843b070e0e0c13c83c10906105ca948dbd2176407c7e08f5921e61e84027802900d603ec37a807d0dd21b8435d807901060a4c22a80e080a7008c1e080e703ae007c0cd8483082e54a480f8053016a05d47e08f59016201ac023807d0dd61d9407c411d85f20e1207cd19705ba150418c91a50eb6462a029c02303ae007c0d783c12a52014c6de402381e2008a029c7a10dea1e7c3fb88fb06d6113c09c81608047075c00f81b701f2014c011811c8243133c2c1402383ae007c1618023295237f40ba876b035e057c0d8824f02424bc48a98ccd122e0c4417c8911265e0e12090c24f024233348a9415f83ae007c01181af09060f5c0d8841b02430be41c294cd06b1014e07c81d7003e014c22a81af1a5231fc69282111659014e1be8dcd063e497c2d182c30336008c1ec858f06ce12e40ba876b004e0bec02983571999014e6e6837d07b2039c24d901f1f8245dc029806b00fa1ba490782f305e103e600d80f90846047663f8d2b115e349a07cc29f03ae007c161802302fe119c909869d0ad6110c0ba876b01f20fa466682f9024103e66fe80f908da047415587ce823b11546429413183503e66448c4912363482062c4a1093a1942052c4150cd220bc1c58359070a487c00593e8803f05e405c81ad01f2001c05c81790386006c00f8d0f04ae03143d086f5239a06ec0af8497145e10844d1401f835a070c14c80a5003e073411e811d08a603146fb87a0823b029400d83f508aa03141bb811d0f3e1e843fb86f50f0251dc51a813929220ec44d6411d94822484524401f823a28d400f89e0823b0fd42358a5707461e7c3fb87870ab2292410b89e6814b0a640528453018a1e8448183c10906105c1fa80bf092e278405690ba814b0f04241841700360fd414c81ef047a029412b8a43148e28cc06287a10f020aec08e81e1279e265215dc257018a1e8437a815f946604e44d540a585761a1c14c8467014a4fd40af83fd05d107be1e08483082e02fc1fa90bb038f02b44ef41ad88aa25920bcc0f9038603e40dd8007017203e40bc8a1f003606b4596829903de350412388c108aa34a4149816d05661a043a987e90fe21fcc39e872305ae071c38d947d01c107be692845508de121c3d091cd084234a20d6cd0f0906350420b839282f303e40f781c3017205e40d683050376114c159846f07fe0dfc68d8d2101d60a5c06484a301c10dfe38288010e021bd41ff836b06974fb468d430588a611bc24387a112520c120d6c1bb035a0d2c1ff8d1e835b06b469a837f1a7506b60118d0f08de1154243879f0f421fdc37a845506d64fb40d681391a350dae6908139166d0d2e0118d0f119d05e60dd8178860b567c62188a1006105e6011864708fa00442378455060a05e431c84870f4255f4595417988aa11bc46784870f4247342108178860b115423788cf1a3e121c3d586fd02722cd217ac305145107be07c80b9000e0dac0e186470046343c1a5845503de288c49084b10ff6473421081bb05e907be01181ef07fe28d20f7ca351bea025c48386f70dfa10943c187f5077207bc9a6434b88aa0d2c1ff8a3286d703e405c800703860daa1c9c2db22a50dde523840706950dae1b58a27144a4f4c50e436b94460dac1bb437f88aa24821bbc02308ce1b04a998455124206ec4d6436b8046119c3608a230c0a54cc22a82931242121c4538a348697290c4908a4a860b16445114303848253f217ac3ff13450ae6a4186310d460eb42cc892b039614b433b4261926e268212bc453089e28ca129c3ff124100862c88020831b157c14a836a80631154159846f031a095c243804f00f61e848e6875300610856a1c876283df0bb4a7340b996c6001c05c80f90386016468789b7013a2ebc229846f090e07bc3d082990c1107be0dd845308de567c2438ad116ee1fb43d04107a8960d2a05cc0f90386001c07c8bad136e041c0dd846f080e02e415c81cd047a1154243879f0f424e1c37a8add02722ee205cc46f080e1154acf8487017207bc5b8410780b226dc2038483042a094c0dd88dd0f42101c229959f0532240c0834253880e01644db8483175e085614c84671b1a1b0492384af082e42ec05580a916e60ff4225410796f22b444a78b7681f3001c9984015917a26e2003c0f1002a001c5bf40b995ba2b644878ad0802b03c400a800717a501b61d5821c802b0054003801b020e0a740de806d01f202e2036c0f1020e094c03682150f42) (ReplayFast.packedGroup 6 0x1bd43a487a1090e31245f2809b01e2044204dc01104bd00c6018801f88da007a004d1c90d060adc66c945101fe0022018c28f08aa00441d480950dea02c43d08487006237f451440318022029200fc4550c29006ea228236803347346dc4007803e0064003803100b2006c5bf40318136006e00c80f100360064018800680b306b4a80403188da368446182b508aa21fc63e401f81e2006200dc01901e200640038031035a0e4200cc01100b2006405c89c308da0ea437a87a1118626e200cc059003e00644e683511439006604e846d00b2007c00d8455026627544e783ff118624844e99591037a0062099c2b508da0ea443f86f30dea1fdc3d084b1118628bc4f795911465027602c80111451016602c80b908aa0a3c04a809d0161026e0088bb080b3016400f809b038604ca0eec011180504ce414846f18fa04cc461409b88aa026c5fb825317f9026e22a828f0752025405886f307fe1fdc1a54059803e00446908c0307fe026a018c011191100663d586cf04c227b2008c0230022006445e8bf6802300445e9801988aa543c00c803100b200446d18c7e82c325ac0a44059896a058402c41ad92461d220b0c031080e11540ee41498552058202cc011190900c69988011836600c402c80070172006c00f801108fa2fe40d689cc80b300c40a4864700b200641d480110dea11a43d0878c829300c402c8019002211a423e8dfb1a4d00c600f8149000e02e422a80310c8e082c5fc81c312ca20744e987a1239a1084100420b93aa2594606403198022ffc0e18bfd080e27344468030840306ec4cc41498292191c10083a90dfa1fd400c81c31a4a1d4c32381bb1659052610083a90dfa1fd48f5801f0291080600c82010c8e34a2100c0f1144e11bc6fd8d3883ff40647ee83c920110616a91810d04ba0612099c7a10dea04cc5e941f9812a197a0fac3a304a907660ec88f283e3217c6e640c5805a03120f7c28f1acd078614c81e0830b0a4c0c241ed88b652420f4c3e90509048e22c8122827f0aa409f41db88de12f200fc1d7003d069621789088073053401c41a1806e076a04dc28f013505fe17a89b68137113c04d80b188de02c4243417999220bbc63441778aca0de20bac317267d058615389c082bf157c68a414997fe383468e413f856e0acc5c64133a9c631f2094d0b5232a0f148c241258a3648ea090c2e30c11047e49a8b28823b13f429f411188de1812077c13f11c103061b188d88047008c24180c101ed0316025814f0f5a04ca060c1d70366007a05bc49d093e0fb2058d3410f41029623689728047006c0eb801f036e008a03ec32f2311008e01181d7003e0b0c2418d0f00fa51b46d1932124be37342d185a5096e217c3008111035e0df40609261023e08bc05284e7075e19fc0928327150d01f60eb801f0362075c00f848301ae008c03e80f1039a090495284c50e0e12cc687921f016e031407781d7003e035c011807d096607343838241098a4a9490f8d0f01e202dc0cd83210162177c0d482008163008c24181d7003e035c03e84b3039a1c1c12084c5254a487c68780f1016e031429783210ca60e2c9a1940d014a19bc0589162818b38d40948911018a068c20a81ff106d03be20a853d0c0220da062c38b06b102de2418831154a187431b9519114d02d6337820880fb008c0628249048e343c07381d7003e066c07781490cea049405a80b72356407c8798fc11eb2132c019806b008e01f4374811d0e2621d408c411d83364bc40d483af231612ec8d440b789060bac6a183f5118a0f2c46040b5849204940d782c3295202dc08e80b504ee09a40bb820b007e04841c2414981de075c00f84830046031412382491a1e052409281610c3a057a0b0c32725e204a20afc4551062121c3d586cf05aa29d2092c1af07160494a2e83848293008c12381d7003e06bc1248d0f058652a408e86dd014e04940949589042104a60cd8327035204a475c8f9902aa3f12094c1491ebe3b3c7a18f5102523d920a4c149231e408c8d8919d065e12ea0a4c1551fe243bc87690fd02530cb425d4125835e0b0c06b81e503e20e2c09292890b060e12077c1d7003e008c0628247035e092468782c301ae176c30085f90ce607d40fc81e90ce24a24a6981cb284603bc053814906420d749878503062204a446f4149806a068c1938aa52b0e07ba094c48305d6350c1fa8887061503160eb801f0362031208ec2c302ea1daa07cc8cb1e5503160eb801f035e008c68781d7003e0b0c07c80c501de52a4217811d02c2069413b826902f104760eb801f0586008c07c80c501de11a421780f11a1e115433f867907d2121c3d081a10a1217d40a4838b29ba0822062c0c5023a0304930817e823b343c16180b702ea1dac09480b5816a05240d58607023a47e2094c27704d2519a062c67f0cf20f6406280c102bd03e60eb801f004603c468784550586120c094866f22a603e4a5482eb1a860fd4443836481f304a40f68023025219bc8a981d7003e008c68780f90586035c2ef81ff071617541c2928929a507b602d92368253008c2fc81d7003e0b0c2418129295207b41f4861d0cfa1944284891083db075c00f82c3025203bc21780230bb603c468781ed05da17d20d0c91103410806801913d1f5e12ec8af41298046343c094805b0292129ca69822f0cfa)) (q (ReplayFast.packedGroup 6 0x57e87791132a263c3a08dc01100fa0d0c1958f3c80fb0d1c1a2807c81af0a2c18840a58f6a1d32008c26326460d241999180800f00440ef829d037a06bc12b80d71cd6001c08d81cd058221849fc819128be029208dcf511f7e00a480d806b02fa0d9c03c86e50e2239ac0ef81d7037206bc9dc9149023643bc1c0811281af035c7678f751ba206bc0de92e90022077c0dc81bb02fa07c40af8ff10236400a0afd013065e057c01481d702de50dc9b0416f829e05547ff90232772122c993411b83be06ec38e82c701ed035e0de81af25e64ba400881df053a06e40dd800706ce07c408d8f4304ba016412982d50e9a1c7c06b83f10b563c6c27c8827063d035e0b9854903323d8408585bb02b5001e0d781bd25d200440ef829d002e06ec003931701ae0b1c95d93f924da226417a411b808e077c0eb81b9037605f41b3816f065e01fc02c8253063e1ddc3ba82d500ca1c4c937874d0eb60c3438f8157092a046a0b7c1bb002207c407b8e5b00221a1c0ef81bd035e373416385810a0205bc936913c83e307c407b4257802206ec36340118376004407b407f865e0bea008c1bb00b2039c0d781bd002e16b41b590291eca011c7e5802900d6095c12f801100fe11843f586e901221aea003c059048e001c14582cd0e92473412e8db905e90f3e1f48413081e00ec02a80670156521c6ed43cd917a338c6dc8d1e8797320c1e4c2df05120b343a486f5292a346a1e2c05f29be1d521dfd2e907734c9c02f939086170b7c18543b18a3a4ee21d6c1511e0d0eae127886104a10ea62dc835085d30f0c02a41a784ca50ba08bc2e90ebe069c08b43a1942e31dc3b68cf6873f29cc45e8a96860b0c14547439d94ee29fc9e98c8680330a2400c899527322b0200cc28900322604080898c803336dc9cc874900322afa1cdd13522860dbc7d64399836a02a45084397840621041274395855226021c9c2a916490e0e5c082b313dd0d6e3c987e90fee27b45bf93ed1911008664f802113e10c46390864886172b245639531156d05e66538179071e45ba182ca89130e2a442de953085d31d7c174833b06463cf2174cf33065e45a2171ce0525ea1d5216dd1b7236216ec8d142d9841a4e7c2818754855b025c4644299884e178c3f7878303d909a62328766848f005c12f4243849219f210dc0f30421078655c8401151d0486598812103c2159c5a48289043603cc4d5421b83c2159c238864315b60aaca3d8af5039a090415e93870ea1078600b82988243078410d89a105160aac1698241039a1d1c090874884370a2c4478a550c462baa0f0c0f3017106261f7818883b72c6c1ad8b12837f11d415b948701d503a60548be5079e03a20c5c5151aca0b520c4c0991b0501ce0d98072828b0a4c392818a80e706fc16c82db03760c44039821b0386077c00b80f104860c2c0a2810b071606241238385295a533c359854b085e0e0a0a2c2430622005c182855f04d2076c1568b0d09fe051424581e083b7005c18283930c0e133c7f386af28fe076c31982e910da0b8a1c9c1d504d101ce03981c30486157c00b830480e701cc0e1824280e706ec00b80f106220c1418582930ea650943ac87e900e602440044391893a532a1c4ceed213a0334817415f808e0134809411f823e0e242b0815e8713235c688420792a6267c2af8a1882d705ac103437f811e03e2076c47501d90df62e3838486970cec1a5437989de013418640ef857a1914077437788e602ac4334007800e4dda1b5c00729f5077e00381de802f001c00b4365800e0e521a8c00707110d2e0038522863f001c9944317800e21da188c00715ad0c2e00389bc860b001c5e142fb800e0e5a17ac00719cd0bce003839e85e3001c1ce42eb800e102a174c00716e90b8e0038bb485af001c5a242c3800e27ca15dc007180d0a660038b50850b001c4d34279800e2c0a13bc007169d09a60038a6084c3001c1cd425f800e34ba12ec0071a59095e003891c84ab001c68c4253800e2aa2123c0071739090e0038bbe847b001c5d4422f800e358a10dc0071789085e0038b528423001c65e420ba6e60d62100c3ef1b6907a6839903501963b720eec46509250606344868b039503fe144939880bf03cc0c0869f0a5e03fc4318533082603d44a1844d00be07744d789c1137e26d44d882a510e507765d78b7f05522eac4398b9680bf218c29b852f0a661a7c29480ff028a0604209894301ea017c0ee81e9035b06b42168c86835b080464181ad1a350806159844d0aba1fe463e82970566025ca4986f30dea47243a48ddb246231fc60d8631075a0694098931720a107a6159882d18d907764f688f70eae28720d6c28b24ea47a46fa405f830203d4299853714ea2abc02f8aaa8303104c4ad405f8a5e03fc34f88630a6e017c31a8757152d017e29780ff0d3e14dc2ae87930fea1b3c9188a5b054a017a07fc0ff022104ce8fb949482230b149be40ff8c524ffa05cc007165d02c60b38540814b508c358409d8aea508a04dc24303d2026c10d833b22e9026e1a3916c80b3001c64040318c5a1aa2011d1050abe157458f401f8abe157457d40119a62001e011801f08da004400381af00620a4c0c08bf680630044571401f83ba004600381b3002201644a3801e8023007c22a83ff2a1e004464a401f803e00c400884550752) (ReplayFast.packedGroup 6 0x4e3c16480bf09260184a1180250322065c06c40458b5a194c026938f246a4ea4107804525da012c808900f20163f6c1e38054809716b402590270c4e3f82025c4ef00aa012c0ff404d809a00b409e90ee809b3fd47fe8ff309e60134025d33305f500b6016814f04f6012c36a86d314ea1c4c38a926b02261254265828f012a05d498340898b5a2a1c29e803b09fe027a034c3b907890196809832f203500ce1908367070a3844019832f0652401a019cfe91fe640241f190048057382c9aa8384800b0d9c0be802b21de3b1c7b79017005a0554260854724d60014388823900d20c841118335081e094c9bf939f1d3a0752015c46306ce05f40158e9d058e00cc0328ecb1d9a16e465f841306b90196032808902de4082044c04d011205547f785b906c902262728ff080cb40347f48f6d02aa0452019c033068e0cbc806403384ae3b12015c02b1d9e0d1c811402b84be0d9c0be8ff100563afc7fc81151ed500ae12f865302fa00ac0be802d04f61b54389879b01f900ae75e8ea501b63b2a009c367037a06e40dd817d00ca084c190801300563b1c75f8ebd1d4a00cc052825f1d9602243cd40a59d8e0d9c179831f1d8900ae00981bb037206f40328213064205f401590ef1f223fd40a7827b0daa1c4c089879b03ae025480b827301424162015c013000e06ec0dc81bd00ca084c185832106ce05f401582f3264e029409e814f1fe63fec0b7c30d06f104f67f2831f1fd100ae12f80fd00563dac7b4827b005a04f2015c1151fca012c9b0802b0dad045601484c10f36151c388800526d503f67fc8f731fda09ec01486d50e26044c04a81d701423f5a009c007037606bc0dc81bd01e60194109830b06420d9c0be82c1002603f408a816f06ba103419382ac82df14ec99384e3033205cc016816f06623e749a78fba82e743ac19990c882df00b40a78f9d00d60bd208ac04721de3e4408a853b264e05bc0a7910d1f3e445c035821525a105be03486d50e2649ac08984cb03ae09cca07914681fb004c0dd81af037206f4003806504260b0417980fc822b057c13140fd88c60454190836702fa03f40be8fa3064e0cc207ec33300f33f0c87b814f0661004e0dd81b9014a001c0dd81b9037a0194109830b0642004c0af8f0f1d620bcc9938f3903c63d2a009c1bb035e06e40de800700ca084c160817306160c841b3817d062205bc6cb8eb51e263654785806b00660144128824f00f2083c00986df1eba1c5427880fc862306ec0d781b9037a001c032821306160c841b382f3264e0c4418f8f410667067c5d288bd16fd0c467868f1725a20c3694282fa861715f418642f3837a06e41794173837606e40de806504260c841b390ef1e0605cc179c4fd1c1614ec2be838485830c84231836702fa143c00180371e1635e40af8251049e075c1888efb100605cc3f38f0725d2004e0e685ad25e6140c1608012806f0d9c01b90ef1df63aa40b9806b0e323c1c08ad2e925e636042818375070d00de26088931d6202249358115006e075c0508ea681131c34015c77905f5000e190836702fa011c18580030982137a001c32106ce05f487784bf06623e347c482f705f213ac00181991f1d000e0be8367066236bc23182f3000600ac38c8f791f2e022436d92f30a0617640e542f389da4d3c36b8f970ef2360417985bb1f290cc6023806b005220ec9b0430b8a1e057c0aa815306163e22188c1511d5601ac019926724f90c2e035802905eb01e4370877705f5097e12f8ecb1ff2053c7f6425f84be3afc0a88ebc84bf055419840fd833e03f2111cec7202e0d2480a42138a8207c619380a483ab3fd480b8fdd203213041094109861629f2052ca7500ff22f45524065800e118c07981bd037206bc0dd82c700fe019423c833280cb118c1638e9d00ca0c44876918f230e46440f885b91555019623182c71d3a0d9c0be854100ca07541298109150e0d1c8c740658a823a741b3817d00ca094c084807d150d01962a08e9d025e0bd403280a500fa055401d918c83e33d0c0aa918e80ff06bc0de800708c60b1c07981b90376097c1d481d5044611e42a08e9d025e0d9c03f86b51d820e04032815503e10e068778155228101fe1c0801100fd088e0dd81af037206f400380f304be0ea40ea85411d3a0d9c111438180fe0dae08d832d1ea50bd62d6819d002200ea111c5ad075e0bd41b5803b070206648d141d58a823a74231848f083200d40ea82512622093c10f945304460a741f38441088a49941c343a988c60d9c1908311058e0bd41b58381033243bc0aa919c8703408c0aa8ff086d713bc27491b085eb3d447af8ecf07523d9212fce9d04be0c4417a43338bd6216a188d4890eba0c3617b92aa85eb0d7420682ac858f35bc28285ab0a9e0e1a156caad14ea262c55282ad154d098e7c88fbd202e01a4035883a84bf1504543825f065e0cd48ce425f954a225c53a42579d8e0cb476541099e7a3abc76281091dfd094e8779181201204247db41f18a820cbc0cc8cc1197e13bc2798d71262246ba052cf3d1e8216e49c0807f9982317c65f82d50a2a0292032ce9d0a82019477f8ebd1e060cb41a885151981019674e854106ce05f47f890ed065e01fc0cc89ff197e2e3c3bb851100ca01ec37080791f250666023933300fd05ce77d831f1dfd05be789831f1e79)))) (q (q (q (ReplayFast.packedGroup 6 0x10aa016c02d05520a94183869f135d00b616a8749239a36e43ab8bb680030e340008aa11a8e2c92000c289071a042c166874d0e3e00b40008157009604c401e869f0eae283c1928cfa80970e343ab8b98807b1d5c61840018002143c0a9803d0b7616d48a491191cd60ec416d403d8002010c8d085b9224a45741d891b6805b54740ad40198026001c0798193037606541168003037206bc6438a75005a103c209803d00ce012c4f58b7d003231ba025c55d071e3d2201ecc6116f627a404b82b300d900b60dd81af037206f400380f30006064c0ca822d0026321c9b98c6d0aba00b404d835f18bd00b626a8069009a24cc8cf8fc706de45ea00cc2b306ee31c2009c00701e6064c0dd8195045a000c0dc81af002600640168a73190e157401dd1a71ec203343ac402d85aa1d2401681490eae2aea016d1cd1b720e7a00cc013005a145400181bb035e001c0798193032a08b401d8019000e06ec0ca818f000606e423c8493086e0eac44c8c6c805b001c079819303760654116818f000606e40d793730059004e00380f3032606ec0ca822d031e000c0de81b9035e123c9b980130a1e135429d932709f61ab401e802d990a0e840168898807b006401dc2d5006f1d248e683cc8033321c39f835b18dd004e0dc81af000e000c009820b1d3a06ec0de80f303260654116840d00324dcc0c7891104a2093c01b8515074236cc38e82a3005a321c6488c9b06ee27da016c2d50e8e1d243fb91cd005900de0fb8036805b0e846d98db907562f2452393ed1ad900661ce8019073d004e003800326e603cc0c981bb032a08b40de81b9035e1504009839d11220c12009c4190a8222440098911124e00b2009c25103ee093c0098515006f001474282250e39004e1d08c6919be035c5034005a17e3d7c06390848007004c002800708c6000c0ca8387089211040dc83852402508c0c9818f000205c407981bd035e06ec249804b006e019401e871d03ca0eac12785ad044a1474046922f00c20d3401d82db197d01960ca838706c61124900818f00ca16b4163945f10c2244405f80f9155a04ac46840659b1a0d9c03281091222400c74e8f2b2292457c012913c80cb4514032915b0b76455a032d14500ca16e48aa4079817e276c1c4406d98c611cc055959880cb16dc8a2404b88c6124c20687b0806f104c9b14013800e118c001819528460e140de81b9002615041a984928057426c79080cb227d004e9b18413092500160018195070a0c849b14003800e118c1b380f3037a06e40d781bb02fa004c6c680050056000c190803700961a1c23c869f1286216c20782e3022e2aac7858d790cda1d549be92e925e601b40d3404b955616b4025807900ca0d441a38f411e0e3a740a8810480f305fc4998925175634d469b8261051201ec23084750fd61dd442c80931095012e2d6815f033a3a740bf8011027e0f3a01bc0370096145c0338f5e80cb43dc7ae814f065e041474e918c8097022453a40378642118c23c869f1286216c1f4840f05c6045c176832700632a945538a7507461ef2001c02b000a001c00980f3037a06e40d781bb00062a1c65f802d08f21a7c42d8326805b27fc62f8b8f064a3312001c65308c60d9c0be883d082616b41ae8e9d005a3c0401b80550096000c0184055879224ca01bc15f0b5a0d9c0be8037009605fc499813f05aa0bec3a3877b23921e446ed875705d5012e7ae8079224100de00185b900630eb478b402d8b5a118c1b3817d155601940168003006d00b67ae83311f8500ae0028007002636340de81b9035e06ec0be802b064200b2015c04d06ce03cc37f802b00961d54018805514ea2aac044c98b14be2abc558885301d9019652f8591156101563aa805502fe04fc03240458a7a50f40224065879e0eba02ac05521de3c1c19790ea80ab01547a08f4b06563d5c33a8f2880ab053c887832f222d00c60188a86809b0efc2d640318eaa00ec018404b89fe384429e804589a60e12018c0310066053c8879117008a449a019c04d1e8100c6783805521d500b60098007035e06f402f85ad100e23640dd81b908c6104c1858031009602840028367005a00cc3318493087611dc90b8e0b20ae01947728edf05d23b9a032d059004a4182025c29d039e17e4102402d837606e40de800708c6004c209830b035e017c2d6880711b200c4294800506ce05f40198663092610ec23b92171c1617e41bf93a900963d0c876802d21fd012e2d6804b00aa00b488088710786442202ad0ef063e0094867404b8b5a01340258f19063e3d3a026cf17063e3d2a025c05507863c8a019c1bb037206f400384630026104c18581af00be16b440388d9006214a40c080f30065011627981988067118c249867b087e508c38584990322065caba40318ce21f6424984391b9e00c4125402589de0662002c0070026118c0de81b9035e00140128e0b0056485c209843b092500960dd81af037206f40038013000a118c0be8025070a485c2be843b00d200cc334849280670e1496b8045082638440198ec71d8a3b347618323007500ce1b38032808b0e1496b836706ae3844022803380660132022cec71d9a3b0c76483370075009676781af037a06e40038013037603cc00284d300d216b4403817108c60d9c0be80650112104c29482f911b2173c022862d0c56) (ReplayFast.packedGroup 6 0x41c00b81c1036e15c42b4849908ca003400d8e9d0aea104c88193e50066070c08b86a1019e0a4c1448af88037020400d400d812a041c2bb801703824f9401984650ae215a424c820f00d2194c2498439014221442238525001a002c18a81412a96143404d937f009d003604a85710ad2126400b8465092610e442884470a4a19dc34b8069036e19f408380a1087e15dc0e093e5006603b410786850ca6007404e821f001a147204ec50d06320c84027c04f013a41f477080cb207102762838f01019a0324779404f809e141c78080cd01923ba40a88eea809f02740278fd501963aea027c04f017a3b4c76a8151098204da05ec0cb23523c047bf813520990276768902d1eee40f41738fcc801b005c04a8465092610e442884470a4a06dc2b88569093219f408380a10aea00cc0e180ed0aee16cc138817b04760034285954b06ba045c35080f9013a3f34819903506a240e200ec225044202f4140801d02f5022e74e82370466017404580bc81db03cc00b409580d206dc00b807b260648442e68671012901a60348016812b19bc331826704ca14d200ac095002902764ed824501fa0414055870118c6211c66340698b8e027498185c901da00cc43e835f00d2086204ec465260617f42e480ed092600cc2b3865325ea027417e81c10142004435080f081db03b42e2866f2605033e20983e92776159c2d980f301f2117c07086f30dee47243788105206640e48158e29019d041607e89db10ae02ac0ed88d318c503f64c389c913d206144ce40ed81da171c98140ed8382194c2b38033082617f42fb80ed0cca19cc07e84650b8e484470193bb01e6104c97a8117024e0994133867308260fa417692bd239e0f9418780319e1600c207ec4650b8e484413282670bb64eec07e812d05fa0e1c2a783f104663c2c0b48a6f1512544453240fd8b8e4bd41be86a101420704078ce03277616cc09380f301e203e407e8f7d06da3dea07ec37306e241a207ccc5d19622f744fe8189196503c68389081208e41dc8368e29109e3a9a076c5fd076d036e4ff8cc301ae32fa06cd3632b05035e1708b0e81ab2064000899c800f0aac003401988c2063400c408d97fa02346b485e91a9d0296064885880fb0a2c14a82788023004408d807d06d63cea04fc7c90156071a049c399036a30ca046c5e50bce3542044c2770abe08ba03dc465002d01be1d381d3017901b629983550cfa439cac040698a66140c1ae406589e24c2a030c09517f9015e17e91030c2100f66148c671236332a01bd0d72116032c77e4021a27642640658f1e802b025c15d4007850e09b416840038006000405c400380062064123400381e20162000c1bb000600f400a8001190e001c0108df50dfa1fd414b93d31d2231da010c015037631f2003c015037631f400a81bb0002321c14b803d0006001c0798df50dfa1fd401081bb035e06e40de800701e6000c01e80150002321c14b8df50dfa1fd401b80570de61fdc9f68c7f1912103c34f8943021e249c53a8c6d25d206b202bce9116f900de6fa86fd0fea1bcc8e4829700420ddca8f90e3027e1a7c5b440219d2227aa000c0150006001c07981b9035e06ec0008567277e07e42ed8033009600dca7186f30042472452e89852a3e29e201bc5670066012c01b8a62809731bc1c189ef17aa293c645403388ee00ca01bc0210ace538c5e94033881e0772010c6f70de21e0c06a81ed004207742078824804311dc63f40018542001c2328015007a000400180f3037a06e40d781bb00422df45c48b8114ba1454116869d0aaa176c20186610fb61f8437a87810d961f0ca50836f0b85008653a82a108ca1a742ed8037004227dc63b8c9119360acc22f866a804329d4150822d0aaa010c2bd819108ca1a74342851500420c840259489264e14ec99284a9281e13f43aa893308f6093c0fd9305044a018475b8ecd1e0e00cc77b8ee51ec63d0403a806b01f6015a030c061029e425c063905280c34244063904880971454150822d0aaa010c025848f00c210f41d5883880c316b449993f0809711944ad849306ba1b6c4998e9d224243dc0a78f5c8043150420c83f312b6026c6358021296227a201bc2a108ca1a7423b8493081a15041f9803718ee31bc62e8515012e019c0258f2503f63b8201bc541006e31a428b8178806f150428a803718bd012e050825120b900de033838f1e8d005601e80010006001c07981b9035e06ec144803700c2005402587572732283c0308289059a1d2c36493990eae117c43f89cf0ace28c428a83f90cc2176c134404b80c203fc3ab898c802b0054030875715490056150804b002a0192030c2a30df60c1a00ac015054e1d5c030406590f61d5c515404b85420a241548db70eae1d2437a804b00de023c032887117660c946a2895b0df610f4137839680cb0a84030c47708ca1a7424985db07d2103c0c58d1c80970aa44164037807a0004001800701e606bc01b846105aa1d2437a91cd290a1e4c047838d0096096201bc003035e001c079803d02920a2401b82cc809b0a9c1ca403d837a00f2025c29d278a1fe42ed892c800306f4000803d800e03cc0d781bb079500b6a4a8d50803316449f691c727420fac3fd4013a2aa45041b88faa8003064c0c781950006001c07981b9035e06ec11680130032000401682a71112)) (q (ReplayFast.packedGroup 6 0x320a004c2bd0366021c0d881b70336000402c800900de321c53e89f5057a03546558475056e0294653829f0d0a073470f86f323921fdc07586a72b164fac053860d19321634021406f8002066c0db808703660af402c800900de01cc06a88d3148901ce4698a4280df00040cd81b7010e06cc15e805900f20022021c0ef00de09f422480430aaa154c06d400996ae2c144d480d50552117c1448b59076636dc23a80750e8e21643f58083001101660d9800100b2321c57e829f0d0a06cc0d88a750ac2010c0b5896c80b3016436680870336000403983a5134101ce00082bd01aa2cda02cc0010d9a2cd200cc2a90ff1000e123800304ba070c02c800104aa000c12e81c3036e08f4153807d2949000e12a8001000601cc00c80b881134af410440198abe0a1415983170b660ddc9e9801905ae022400d821681730a5c12a845929921a4a039c00304aa000403980b90586035c14240b98002050415480b882830954000829700e609e4a648752827b025c0a2413b8fee1c9c355873c826f171c32741358236032464841338bc6321a098c32105e104b61908520807b0cfc01e412b8a2e00f2093c3410079046e204803c822f0cec01e4115867200f2031c0630079044e1a2803c821f0fdc01e4109866a00f2083c32f00790416196803c82030c2401e40fd869200f207cc347007903de1a1803c81e3146401e40ed8a2600f2074c32f0331039e1468804804b0cbc012406580360b62017c02f06950146028806481bf01ec1b440db80f6147a00bc269002d03561728016814b159c00b405f80160b7202ec47508c202943f5401b81b6103c23e849301b6043c207847d0c6210c423188e307ba017498c80db0c62103c02f86771aea368c34f80d50c8e006c95b824b2af6480a06ec3370079036e06a81de81731cb405c40d78abe0a2c22c81330d2503566d180d50c8e03da06ac47d0c621a7c2078da301aa069424940d58c62191c2079407057250141378265019e092412181630405033e00081c48193100401e40bd8712204c06480cb1dad02b648681e901920334777409b81360d7c01e409f807a150404d409d871e00f204acc8f1a7e354c6f78d4e81270dc4a13408b88be0dec06f408781e6000c0db825c80f30aaca91406780ce00f2008c35d002200f2036c5d1034101a61cd8fa706da3ea202bc359022e00f2025c2ef007b012c01e8c5e809703d4108403d80ae00f4045821100960b9465c82a30ead012e0258069055201b45af88b3172101b6108808b007a01a44ad83e917be0aa404580e90eae360c0498c2480d3086c02589b3140209ac4e44057812e32e201ec03d043616cc02b82a719861cb4000807880af012c5c7403d807a022c02582110d3e2dac144805704221d5c663939901e6280202bc479081e007404a403d809601b401e8b950202334201ec0691982084404e895b0832496c1448c25059a1d2437a803d086604ec0438e1f00ae50ac2ba81d8807b0b2c01e406999820274034953119710276153804b04220aa407989b2812b18c43eb83e0810f08449dd80f3133a0a244638b108097022c16282110d1e021c15480e700960a1c0be87572732024c61280dd01b60b945ef4093a4b6331a045c06d1989021e03680870dc60842043c04b042211e434782c50436281406a8a0908ca0b9435889c90c1a1b344fe84291982256c1f487e301ba176c2428c2480f301e458b404b80da012c1628211010e1bec5874087810e000458c408784221a3c0438001162d021e10d800100f3035c4ce406f834647ca036ccb905561d5a034c757199d016e03491b300b646f2034c0690caa196c8d64069a36a195c8d2405b8cb246aa02bcbdd29c632c2027c0ad07a5012e0008b1a806f51e4a49401d8862375a00dc47707690036346800d048e4eec2b380f3006602fc00d80f50382092c00e812d009e00dc346800d048e00cc9dd8567013e0e2200ec01b0d1a0034123856701ea0704125895b006603cc05f93bb00da02841c4807901364e1404f803680371a3400682470ace119400d94450536206a00dc68d001a091c209803301e602fc9dd856708ca012c908942b0d3a015c33781c3036e07049f2804f003a3c2c90c811701f21a844ed801a809f1a341238567014100763468247038203cc05f8507003a024c817404b8d1a0034123841307d200cc07980bf2776159c034828305364ab4050804f0b9a15d48818697036e070433c93f727ca3c2c00e80930095013e34682470cde172c981401d8a0e006c00e8983015a263a00ec0ab015229c200dc83f2069003604a85710ad2126400b846501da003400d85250cde19d4223869d03a20994119823500b601ba00dc095002e15d4006841322060fa4083857703824f9401981c301da11942b885690932155442b81b70036029c0278117010e5114141804b0116027409f801d00ce034c0df86ef0dea239204ec98513e227bc033820081170c1c166801d0e96019c980404b80960c1c166808b0e923694507404b8d86012a045d39919e20afc5f640879d3a022c78582a3003a2624539828927322a6200ec01d12fe261444f8980803b141c22f801c809f005c083801b006603b40068413012a15dc0e080a7036e0fa42ba81c310ae03e4350845f01fa04fc00ec7a7010e11d42398c0e8037041c05080950aee) (ReplayFast.packedGroup 6 0x161c01b80ab078201ec05c83e500920bfc0434025804a008401880b700f200dc03d8059000200ac052858703ae02ac23983c11d1a011477a8df9019a427c81d8249048207dc0fd81f303ce033c84790c10346066c2659095018a053c18e8a82808b0124052858722b900961e080b700f601e401b80ab014a00c40108025009200042c3914d0057008401880b700f2029401b83c10002016c08f9577024247243a3896e804b00042c38f85215e42e41b8811f19d216dc8e34021800601e405b80a5006e02ac03d8001008a104c032808300be004429b809f00220d9c05280ab078204dc01082410d72014c01290ac80430d9c0158021004b3f8c77c80252189017e001800100b201ec05b8037015601e40188045014a020c1a782f700ca104c1e0805f013e0f0490d80a5072204dc2c1921f0a9a537405e82490482033ca2e81ab0546376c8e48747064e0b54541408388260e1490b809b114a0302032c0b70006000403d8037015601e402284130782061c03c8003078201ec1f29261016e01240008059006e02ac0188045082601941c581b1027e16b46ed80c3239224cc3a387dc80cb01e400183c100f60f9493080b7009202fc0008059006e02ac0228413266e0a0c8a983ef273231f2022c367014a0f040329363008a0f940249261011101961c29217072222941b1820d0106072a022c10f07824d8c0229553001600fc3e68065016a42a47788fdf020203a205ac6750169019685786750f2d011685b90bf01f23be2018c0b700f20f0402c800301ae118c43180651286043c0d893ff022218bc1718045035219b402b82ed26c600c206bc3c100f6000c05b869f017e00dc055800100f202942c380d700b6430a05ccef5216602e407c81070f1648f485540b9a14a42cc08b8ef480cb019402c80cf0492000c2318863013e0e141c3936306c602e4163852b0b5502e623c87550d661994ab3406580b2033c124800308f20294000858708c6218c4a18065083a1d54359866904de099406c805680f3000402c80b7006e01e405c8297273201640fc80ab08e6000cacc9485056e0abc37b80db0f06048c64a869f183901e607380d7006e01640fc807907d20adc6ae40af80b231f203cc0b701ae01640fc80a101ce00dc03d80af00f2091482d83ef18f901e601b80e7056e035c055847300b203ac1f7807917a903ae0fc87a680f3000c23280012a2e035c02c8a7715fe043403c40af81560f0405f903707de2f540578c1c81cf035c1e080b7000600dc055807b00b2039c34f80bf014207e4817882312b5039e06b80591911036e02c800100062b7c5ed82930d3e2f345ea884924b1035e07f80368173321c5739398806f02dc01b80a5009e000402c951900f6287497c9492809f016401ec07b13d900de05b83c100f601640018a1d014200f41f780b9009e27d401b89fb0d3e02fc2289037104640ba01bc05900f6271c50e81eb13b211c4000899b052600f401b85550006116c1f788e7102e1bcc37c85db0e464ef413280d7130a039c086833c81af1a0c03d80590002266c0d8824513620ad40b685910275013e03d80b7143a00040018289292a013c37a87491afa26644e2896f0d3e275a05cc45b07de01ec00080b9292a1bf43fa80db10fe07d406b825b135604340f740db97fa27543a9899881af116c1f7807b10fe07d40b040b980f6016400089f51336271c1488c86806f116c0018465260648442ed8283006d02de05b807b144902de07f80a380b2321204fc00308c6508c24940958002028a049c5651499021e8a18f27022e44d203dc0f3000501b622f8b071712324403b806c805f3ae47df8fc9005e3ed2036c16d027901a607888b5297d01761cd809300d1016e02c8001190e007c582855f02ee33a201ec09714390056050825922060bf424e805d007a01840e1923d0b9a137417f800b09c200540e081b70a0e1f7c03383010206057c125825106e2041402d840f0f163aba01ec09d1ea200f40638109216e465cab9918680bb440c91e82590086019c28381c100c202748ce405b80b6046c064804301ee3d340568f2121de08ac1138f4f02be01b2021c0431eb5016e7a284ab1ea900f6066803d01fa044c834923d20e9010691e804100b645cc0898f3680b7037401e8f508083465c8bb81171eb1001e03d800301e603d4248925b000e090411f80870136027c27e80950b6614fc2679223008202dc7ac919722ee00bc8d34041808221d40648135143a355c02e8d548083046c43a40078006496c24880f508c601ec2178431247a0bf427080410d7a555426e8011048208fc0038327241a4eca003c0b7000e016c11588fe816f046c0f040a3aa462d02003ca9f15962b3452c800714fd0176144805c810f10bc2188086812b10bc218816509aa04741ee4087a53a0f72041c4cf00ad01f60958f5e80f307e4050904a80a704a402983c70786429a03acc6f14e631e414b802c803b007423b821d220501cea988ce280df150407880671e49016607a800280873d1c1b88eb4805b03240338db4801300240d981b7000233a40168b5700b22c12016c009036e33a40d9808700860a1c02c8a431b6e1d2437a802c80b3021c15e80d505aa22f43a391c90fee354c15e80d5014a02dc0e68a2f012a514435393eb014e18342c680a3030612b2021c1b70366))) (q (q (ReplayFast.packedGroup 6 0x103c206807b00b200040098017005e033c022824f00920a240e682bd004200b4001840d01e2019c00283e900f6000450e8b3d1b6e0aa43a6874b0e3e1bc40ac8031025e029c11d860d00d100d64fa8b05191e0724610402f836201ec0038059000a0f2a010c02d1a9d005e0028003081a103c0038017077a008200bc003081e10340028007002600bc01581b100f6016401a801726be017201ac03522c254d49af853900bd00d61e48133191d00be03d805900021504022805f00924d8c01f93c700ce01bc77e886f16a9004e00380050006103c206807b00b202840308013029a06c4010824d04e6057492d85ad004a00bc02a9078805f03e476a8ebb0fce3b92012d04f1fae3e043b490828043416476b8117020e03e482a905725ba4172009c0590a82094482e905901f23b5a003c003081e103400381c100b2094401240078006103c00380e5002600bc001840d07d201ec0108289005a28746db874b0de200c40548c3c8043000c2068059004100be0e0807b00b20004015802f149a261453b8a6d190e0a54463402f80f607040db80158512013400a402580ba3cac8a4810701f244f496f9158802706dc0e08003081e10341f4807b00b2496c0098a7505120c1c00ac037059d004e02c8067002603c400a8021990e0a5c01680ae802b01ec14483071b0e0b4c45c808f0e9a1d2c306871f0de21b240ad815901a61984085812f014e176c87888e0802701ec02c8001004a321c5838c91052a00b2003c003000200bc003858708ca146c206840f024a016401a80150026015c1ea83d700420944126937902ba02049de402180ae0f5c00b80df03f6152c1e88da71be603e40294007805e00540098003081e10341f48059000207040db85cb049e094400381cd00ae371c1ea83d71d3a020411d827507a2152c010869d0f66015c74e81f0806f1d2437a804e804307340e081b70b96015c74e823b05460004961858909b643c4047802122e63d44093919c80430c9c01082891b0e03e408b9178805f0054009802f0006103c01b816700ae0f5c1ea815d00b200e490a824c807311940409210806f0164001921504a100be01c801500260014001840f081a0164000803d049e496c01b8c87005e23d457f402f809600bc8be837122e500de03d8037036e0c1c3ab8289059a1d248e6809508ba1fe4017946106e645ca01ec039002a36cc001849100260014206807b000207040d88167006a015c1e88361007a0b7c3ab859312e22cf201ec05900022c14647805b009601dc04b808a8073000c0028ce9081e004c02c81c1081a09440db807b000200e4287921500ea0e3458e8289059a0e7c3a680670e3e21bc0ad4039800600146748059038201ec207840d073e0e8403380f11ebd00560028003081a016491e936305fe0bf4005849d002a33a40e081b7028e0c9c1cf40158006103417e9103002600549b186bd03ae127425c82ff004e002c91e8005007200f48778f5100ce018c06381190e121c4c3dc80650452010c7de406580863e0c1eb8fb6808703ec03880910d6d00f6001840d007a03e4082831b1d5e0dc479f403d800610340218107018e00f41eb918e807b3e1c1b890bc8073000c206907b007203e47c08371210100e675383711dc50056001840d000a103c02c82510382005420682fd09ba1af420784910ee602348444013800a000c207840d00d648f4aaa86bd05fe0bf4881800b093a137401c801300ca3c843cb81090079019607c8ead06e23c9a01ccce9038206dc0a3803900562a5c53380990bce418a02fc06500be045c08a8f2480d7000c206805c80cb44bc79081272281017e78e80f9226500f61eb9138800b000c20680590b6600f4067800500be0d9c001840f00b216cc01e80cf000a059c032869525ba138c8018f2b229203a489e40658b6600f4001840d00b2033c002816700b9017e0b3923d00bb3cac89b811722910016001840f00b216cc01e80cf029a00ac20680ed20463f147af919d22b201ac08b810702ba45e48c7912307ae1c6400291b125d2381a029c05707ae014c063906b022e41d2029d0b1022e428a01ec003081e00f2027d495154900f62d98003081a06c42a0804f00fe01ec02c803d1309013e001840d00ce01f201bc001051201ec01b8049005a117c6a983bb1679012655b876d132500de1b38001006e00aa022cb0514fa323c149802c807b000402c802b007a2bf453a8c7d191206c409c847516fe4f74379403da4b62bf463e81c9183500de2d98037247a0494058805c806f0274076919c80570164642807b004b28943b68d1c8043070402c8a74801b00940278021036e01640008003001a2bf40158c7d015611cc149814b02721834379937d23921dfa015c0ab027e32542b68e94801b008402c802b01460034643804f056e01641bb8c7c805752c402740218042013c0108037000200ac03d8a271032268201bc07b1445008607f80208063019c069402180560164643829700420a6463e402b80b200840128031005652c46444031805602ac2398025004201ec02c800300620a7c00b80d510d2176c1518ddb0e021c0c3c086c903da242c60e403187f2194c1e0803110d237b4141860d01a2052c5ea4031849a158a015c059007a0096144939900f622f450e4021805602dc00180250826000403c80a50042) (ReplayFast.packedGroup 5 0x321a007c009000a000c003888b036e01ec02c8001001e005c00981490eae0252009c009000215940094017800e06dc00280031116000402c807b0012003c1c68019002e1d5c67b40198eae33e200bc07b000e06dc1c68072801f321c0078565002e31da007caff27a62c1a005c0050082001c00485550b9a001404d82ff00164c640084009800a000c23b8493000a000c003888b036e07042d98001086a10dc00485c70b96026c008801d26e61f5474e800f004e00fc00d801f00420334012801902aa054c81f40198046006435f4025804a0ac482240218002000c00380051116172c04d84d90b1215140e081b700223a742e385b300423d1c7898f5d09e2067c098877d0b2d008600381c1036e00142e580111d3a026c9b983270006001c00285cb013613642e3888b038216cc02c8001004600ac09687bb0ef200a401080a7026202b2014c90102861d02011c4031576294c47a8a968043001c0e081b7000a004474e83130b6601ec015812d06061edc05d87151dd6014477b401f800e07040db800500223a7412f8ecf019a3f4c0128fd11ece3f64aa18fce8037001c0e081b7000a004474e91a9003640547b88ec9203a3fdcaa18fea80373c0400d80470d7e1b4c38a80511f42446c88887bf2195006e75987691e2100260028009234d006697f812c8013001400381b703820164000800900360324201801900da31da00dcc6f15fe08c45c040198a66026c00893731d3a040c53a4009800e06dc03d801900360c1c0028289089a070416687490dea007c0fe802100123d2406e80f71e6a48f47ad40218a66026c9b98103009d007e8a18f27019a032c089905f213e14cc042809a8033001400381b7038201647b0915d019a032c12881fd210e430c0fb8018802f4f4c6374013917a2caa004c7490dea03340704007800e001400184771bce005c226846500f6016400085870012321c0098f61234e032c066915d2186421c5c992250033021487d91251ec2053c13f91a080270a241038db70e921bd4a4a80e3168201dc67c40098002161c03d80590026006401d8009040d006603d8001143a008c00c4017800a217400140138b0e007c01d400780b2320c000828900f6001c00d80030066004c50e8a450f12290a009cdb705521d2437a94951aa211840594009812e0e4a003c00717fa01ec02c80091a9e329c15f8a408013001c03080a100b200140048f7f1dbe3f54839905b0052011c128824d04e605740a6820f20fa413427684eb251900262018d1a800f001c02c80cf001222f468d400980f601640008ca7191e00d49e98008800f01ec02c81b10795001600380050006)) (q (ReplayFast.packedGroup 1 0x345c45e8001001a016463f4001800611dc0028de7001600240028003000e222c0db81c100f60164000800f0a66026c008838b1d3a0c9c54a80150126) (ReplayFast.packedGroup 0 0x1001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27156 : (runProg 6 (evenMask 217) (s27156,get4 s27156 0) p27156).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3907 := (m.poolC true [14] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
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
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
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
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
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
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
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
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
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
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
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
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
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
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h28 h39 h64 h72 h76 h80 h88 h103 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s27156 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3885,(R (R Z7122 u28 28) u71 71),(R u1 Z3 1)⟩,⟨Z1353,(R Z5270 u106 106),Z1353,Z1353⟩,⟨(R u12 Z2257 12),(R (R Z5630 u39 39) u103 103),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z2987,Z6350,Z2987,Z2987⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4366,Z7278,(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1499 93),Z5371,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2424 109),(R (R Z5727 u39 39) u103 103),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6664,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4602,(R Z7581 u28 28),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1761,Z5458,Z1761,Z1761⟩,⟨(R u113 Z2612 113),Z5804,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3462,(R Z6799 u68 68),Z3462,Z3462⟩⟩,⟨⟨Z1105,Z5194,(R Z7770 u104 104),Z1105⟩,⟨(R Z1971 u104 104),(R Z5535 u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2781,(R (R Z5986 u28 28) u68 68),Z2781,Z2781⟩,⟨Z3708,(R Z6911 u70 70),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4220,(R Z7159 u71 71),(R u65 Z31 65)⟩,⟨Z1389,(R (R Z5287 u39 39) u103 103),Z1389,Z1389⟩,⟨(R u45 Z2299 45),Z5659,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3016,(R (R Z6446 u64 64) u128 128),Z3016,Z3016⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R (R Z4481 u39 39) u103 103),(R (R (R Z7352 u28 28) u64 64) u128 128),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1535 93),Z5388,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2508 113),Z5743,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3209,(R (R Z6710 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨Z926,(R (R Z4631 u39 39) u103 103),Z7619,Z926⟩,⟨Z1818,Z5475,Z1818,Z1818⟩,⟨Z2653,(R (R (R Z5822 u39 39) u103 103) u106 106),Z2653,Z2653⟩,⟨Z3528,(R (R (R Z6831 u28 28) u68 68) u104 104),Z3528,Z3528⟩⟩,⟨⟨(R Z1170 u24 24),(R (R Z5214 u39 39) u103 103),(R (R (R Z7811 u64 64) u104 104) u128 128),(R Z1170 u24 24)⟩,⟨Z2083,Z5557,Z2083,Z2083⟩,⟨Z2822,(R Z6020 u68 68),Z2822,Z2822⟩,⟨Z3759,(R Z6964 u70 70),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4250,(R Z7204 u28 28),(R u65 Z71 65)⟩,⟨Z1443,Z5307,Z1443,Z1443⟩,⟨(R u109 Z2322 109),(R (R Z5682 u39 39) u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3043,Z6552,Z3043,Z3043⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4524 u39 39) u103 103),Z7389,(R Z562 u76 76)⟩,⟨(R u93 Z1592 93),Z5406,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2526 49),(R (R Z5765 u39 39) u103 103),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3325,(R (R (R Z6737 u28 28) u68 68) u71 71),Z3325,Z3325⟩⟩,⟨⟨Z982,(R Z4652 u106 106),(R (R Z7706 u28 28) u104 104),Z982⟩,⟨Z1834,(R Z5492 u106 106),Z1834,Z1834⟩,⟨Z2679,(R Z5840 u106 106),Z2679,Z2679⟩,⟨Z3593,(R Z6852 u68 68),Z3593,Z3593⟩⟩,⟨⟨(R u88 (R u72 Z1246 72) 88),Z5233,(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨Z2189,Z5578,Z2189,Z2189⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z6084 u70 70),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,⟨Z3813,(R (R (R Z7021 u64 64) u70 70) u128 128),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z4322,(R Z7244 u28 28),(R (R Z139 u68 68) u71 71)⟩,⟨(R u29 Z1477 29),Z5335,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z5710 u106 106),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z6606 u104 104),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R Z4563 u106 106),(R (R (R Z7521 u28 28) u64 64) u128 128),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5434,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2558 113),Z5788,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3373,(R Z6758 u68 68),Z3373,Z3373⟩⟩,⟨⟨(R u88 Z1026 88),Z4682,(R (R (R Z7731 u28 28) u64 64) u128 128),(R u88 Z1026 88)⟩,⟨Z1871,Z5512,Z1871,Z1871⟩,⟨Z2750,Z5861,Z2750,Z2750⟩,⟨Z3642,(R (R (R Z6877 u64 64) u68 68) u128 128),Z3642,Z3642⟩⟩,⟨⟨(R Z1330 u28 28),(R Z5251 u106 106),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2238,(R Z5610 u106 106),Z2238,Z2238⟩,⟨Z2957,(R Z6202 u104 104),Z2957,Z2957⟩,⟨Z3862,(R Z7064 u71 71),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4190,(R (R Z7137 u71 71) u104 104),(R u1 Z18 1)⟩,⟨Z1357,Z5275,Z1357,Z1357⟩,⟨(R u12 Z2262 12),(R Z5634 u106 106),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R Z2996 u106 106),Z6378,(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R u65 Z441 65),Z4430,(R (R Z7291 u64 64) u128 128),(R u65 Z441 65)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5375 u106 106),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5731 u39 39) u103 103),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6676,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4614,(R Z7586 u28 28),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1773,Z5462,Z1773,Z1773⟩,⟨(R u113 Z2616 113),Z5808,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3488,(R (R (R Z6805 u64 64) u68 68) u128 128),Z3488,Z3488⟩⟩,⟨⟨(R Z1118 u24 24),Z5199,Z7776,(R Z1118 u24 24)⟩,⟨(R Z1975 u70 70),Z5539,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2785,(R Z5994 u68 68),Z2785,Z2785⟩,⟨Z3718,(R Z6946 u70 70),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4226 u106 106),(R (R (R Z7169 u64 64) u71 71) u128 128),(R u1 Z36 1)⟩,⟨Z1395,(R (R Z5291 u39 39) u103 103),Z1395,Z1395⟩,⟨(R u45 Z2304 45),Z5668,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3026,(R Z6506 u28 28),Z3026,Z3026⟩⟩,⟨⟨(R u12 Z518 12),(R Z4487 u106 106),Z7363,(R u12 Z518 12)⟩,⟨(R u29 Z1556 29),(R (R Z5392 u39 39) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2512 113),Z5748,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3235 u64 64),(R (R Z6717 u68 68) u70 70),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z932,(R (R Z4636 u39 39) u103 103),(R (R Z7629 u64 64) u128 128),Z932⟩,⟨Z1822,Z5480,Z1822,Z1822⟩,⟨Z2662,(R (R Z5826 u39 39) u103 103),Z2662,Z2662⟩,⟨Z3540,(R (R Z6835 u28 28) u68 68),Z3540,Z3540⟩⟩,⟨⟨(R u88 Z1181 88),Z5218,(R (R Z7829 u64 64) u128 128),(R u88 Z1181 88)⟩,⟨(R u109 Z2128 109),(R (R Z5561 u39 39) u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2835,(R (R (R Z6028 u64 64) u68 68) u128 128),Z2835,Z2835⟩,⟨Z3763,(R (R (R Z6984 u28 28) u70 70) u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4262,Z7211,(R u1 Z90 1)⟩,⟨Z1454,Z5311,Z1454,Z1454⟩,⟨(R u109 Z2326 109),(R (R Z5686 u39 39) u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3047,(R (R Z6566 u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨(R u12 Z569 12),Z4530,Z7492,(R u12 Z569 12)⟩,⟨Z1604,Z5413,Z1604,Z1604⟩,⟨(R u49 Z2530 49),(R Z5769 u106 106),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3333,(R (R Z6741 u68 68) u71 71),Z3333,Z3333⟩⟩,⟨⟨Z986,(R Z4660 u106 106),(R (R (R (R Z7711 u28 28) u64 64) u104 104) u128 128),Z986⟩,⟨Z1838,Z5497,Z1838,Z1838⟩,⟨(R u113 Z2708 113),(R Z5844 u106 106),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3615,(R (R Z6858 u68 68) u104 104),Z3615,Z3615⟩⟩,⟨⟨(R u29 Z1255 29),Z5237,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2209,Z5584,Z2209,Z2209⟩,⟨(R u88 Z2873 88),(R (R (R Z6100 u64 64) u70 70) u128 128),(R u88 Z2873 88),(R u88 Z2873 88)⟩,⟨Z3827,(R (R (R Z7030 u64 64) u70 70) u128 128),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4332,(R Z7249 u104 104),(R Z164 u8 8)⟩,⟨(R u93 Z1486 93),(R Z5345 u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2382,Z5714,Z2382,Z2382⟩,⟨Z3086,(R Z6624 u104 104),Z3086,Z3086⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4575,Z7533,(R (R Z745 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5443,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2578 49),(R (R Z5792 u39 39) u103 103),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3384,(R Z6765 u68 68),Z3384,Z3384⟩⟩,⟨⟨(R Z1039 u68 68),Z4687,Z7735,(R Z1039 u68 68)⟩,⟨Z1925,Z5521,Z1925,Z1925⟩,⟨Z2762,Z5869,Z2762,Z2762⟩,⟨Z3651,(R (R Z6887 u70 70) u71 71),Z3651,Z3651⟩⟩,⟨⟨Z1337,Z5258,Z1337,Z1337⟩,⟨Z2242,(R (R Z5617 u39 39) u103 103),Z2242,Z2242⟩,⟨Z2965,(R (R Z6230 u64 64) u128 128),Z2965,Z2965⟩,⟨Z3873,(R Z7086 u71 71),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4198,(R Z7143 u71 71),(R u65 Z22 65)⟩,⟨Z1375,Z5279,Z1375,Z1375⟩,⟨Z2276,Z5643,Z2276,Z2276⟩,⟨Z3002,(R Z6406 u28 28),Z3002,Z3002⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R Z4442 u106 106),Z7316,(R u14 (R u12 Z460 12) 14)⟩,⟨(R u29 Z1507 29),Z5380,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u80 Z2474 80),(R Z5735 u106 106),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R Z3181 u64 64),Z6690,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z897,(R (R (R Z4622 u39 39) u103 103) u106 106),(R Z7605 u104 104),Z897⟩,⟨Z1799,(R Z5466 u106 106),Z1799,Z1799⟩,⟨Z2635,Z5813,Z2635,Z2635⟩,⟨Z3495,(R Z6811 u68 68),Z3495,Z3495⟩⟩,⟨⟨(R u88 Z1125 88),Z5203,(R (R Z7793 u64 64) u128 128),(R u88 Z1125 88)⟩,⟨Z2044,(R Z5544 u106 106),Z2044,Z2044⟩,⟨Z2796,(R Z6002 u68 68),Z2796,Z2796⟩,⟨Z3729,(R (R Z6951 u70 70) u104 104),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4232,Z7178,(R u1 Z40 1)⟩,⟨Z1407,(R Z5295 u106 106),Z1407,Z1407⟩,⟨(R u109 Z2314 109),(R Z5673 u106 106),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3031,(R Z6524 u28 28),Z3031,Z3031⟩⟩,⟨⟨Z550,Z4507,(R Z7371 u104 104),Z550⟩,⟨(R u29 Z1566 29),(R (R Z5396 u39 39) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2516 113),(R Z5754 u106 106),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3260 u128 128),(R (R (R Z6723 u68 68) u70 70) u104 104),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z941,(R (R Z4642 u39 39) u103 103),(R Z7690 u28 28),Z941⟩,⟨Z1826,(R (R Z5484 u39 39) u103 103),Z1826,Z1826⟩,⟨Z2669,(R (R Z5831 u39 39) u103 103),Z2669,Z2669⟩,⟨Z3564,(R Z6841 u68 68),Z3564,Z3564⟩⟩,⟨⟨(R u88 (R u72 Z1233 72) 88),Z5224,(R (R Z7839 u64 64) u128 128),(R u88 (R u72 Z1233 72) 88)⟩,⟨Z2151,(R (R Z5565 u39 39) u103 103),Z2151,Z2151⟩,⟨(R Z2839 u103 103),(R (R Z6060 u28 28) u70 70),(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3771,(R Z6994 u70 70),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4280,Z7222,(R u1 Z100 1)⟩,⟨(R Z1465 u76 76),Z5318,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u45 Z2331 45),(R Z5692 u106 106),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3051,Z6578,Z3051,Z3051⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4548,(R (R Z7500 u64 64) u128 128),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5419,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2550 113),(R Z5773 u106 106),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3341,(R Z6748 u68 68),Z3341,Z3341⟩⟩,⟨⟨Z993,(R Z4667 u106 106),(R Z7716 u28 28),Z993⟩,⟨Z1852,Z5501,Z1852,Z1852⟩,⟨(R u113 Z2720 113),(R Z5848 u106 106),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3619,(R (R (R (R Z6862 u64 64) u68 68) u104 104) u128 128),Z3619,Z3619⟩⟩,⟨⟨(R u93 Z1293 93),Z5242,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2217,Z5599,Z2217,Z2217⟩,⟨(R u49 Z2895 49),(R (R (R Z6166 u64 64) u71 71) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3845,(R Z7040 u71 71),Z3845,Z3845⟩⟩⟩,⟨⟨⟨(R u14 Z256 14),(R Z4343 u106 106),Z7260,(R u14 Z256 14)⟩,⟨(R u93 Z1490 93),Z5357,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2394 45),Z5719,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3093,Z6632,Z3093,Z3093⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4587,Z7546,(R u80 (R u72 Z811 72) 80)⟩,⟨Z1735,Z5449,Z1735,Z1735⟩,⟨(R u49 Z2588 49),(R Z5796 u106 106),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3434,(R Z6772 u68 68),Z3434,Z3434⟩⟩,⟨⟨(R u93 Z1076 93),Z4710,(R Z7743 u104 104),(R u93 Z1076 93)⟩,⟨Z1940,(R Z5525 u106 106),Z1940,Z1940⟩,⟨Z2771,(R (R Z5956 u68 68) u70 70),Z2771,Z2771⟩,⟨Z3677,(R (R Z6894 u70 70) u71 71),Z3677,Z3677⟩⟩,⟨⟨Z1344,Z5262,Z1344,Z1344⟩,⟨Z2247,Z5621,Z2247,Z2247⟩,⟨Z2970,Z6254,Z2970,Z2970⟩,⟨Z3877,(R (R (R Z7094 u64 64) u71 71) u128 128),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4214,(R (R Z7150 u71 71) u104 104),(R u65 Z26 65)⟩,⟨(R Z1383 u28 28),Z5283,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R (R Z2292 u76 76) u106 106),Z5654,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3009,Z6426,Z3009,Z3009⟩⟩,⟨⟨(R u12 Z475 12),Z4462,(R Z7344 u28 28),(R u12 Z475 12)⟩,⟨(R u93 Z1527 93),Z5384,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2499 49),Z5739,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3205 u128 128),(R (R Z6698 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z907,(R (R Z4627 u39 39) u103 103),(R (R (R Z7611 u64 64) u104 104) u128 128),Z907⟩,⟨(R Z1813 u103 103),Z5471,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2648,(R (R (R Z5818 u39 39) u103 103) u106 106),Z2648,Z2648⟩,⟨Z3501,(R Z6816 u68 68),Z3501,Z3501⟩⟩,⟨⟨(R Z1146 u70 70),Z5209,(R Z7803 u104 104),(R Z1146 u70 70)⟩,⟨(R (R Z2053 u8 8) u39 39),(R Z5552 u106 106),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2815,(R Z6012 u68 68),Z2815,Z2815⟩,⟨Z3739,(R (R (R Z6958 u64 64) u70 70) u128 128),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4243,Z7182,(R u1 Z44 1)⟩,⟨Z1411,Z5299,Z1411,Z1411⟩,⟨(R u109 Z2318 109),Z5677,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3035,(R Z6538 u104 104),Z3035,Z3035⟩⟩,⟨⟨Z557,Z4520,Z7378,Z557⟩,⟨(R u93 Z1580 93),(R Z5400 u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2522,(R (R (R Z5761 u39 39) u103 103) u106 106),Z2522,Z2522⟩,⟨Z3318,(R (R (R (R Z6730 u64 64) u68 68) u70 70) u128 128),Z3318,Z3318⟩⟩,⟨⟨Z962,(R (R Z4647 u39 39) u103 103),(R (R Z7697 u28 28) u104 104),Z962⟩,⟨Z1830,(R Z5488 u106 106),Z1830,Z1830⟩,⟨Z2675,(R (R Z5835 u39 39) u103 103),Z2675,Z2675⟩,⟨Z3572,(R (R Z6848 u68 68) u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u88 (R u72 Z1239 72) 88),(R Z5228 u106 106),(R (R Z7847 u64 64) u128 128),(R u88 (R u72 Z1239 72) 88)⟩,⟨Z2158,(R Z5571 u106 106),Z2158,Z2158⟩,⟨Z2846,(R (R Z6072 u70 70) u104 104),Z2846,Z2846⟩,⟨Z3794,(R Z7003 u70 70),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4288 u106 106),(R (R Z7240 u28 28) u104 104),(R u1 Z104 1)⟩,⟨(R u29 Z1472 29),Z5324,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2335 45),Z5698,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3060,Z6592,Z3060,Z3060⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4558 u39 39) u103 103),(R Z7516 u28 28),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u88 (R u80 Z1640 80) 88),Z5428,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u113 Z2554 113),Z5780,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3355,(R Z6754 u68 68),Z3355,Z3355⟩⟩,⟨⟨(R (R Z1014 u24 24) u28 28),(R Z4672 u106 106),(R (R (R Z7722 u28 28) u64 64) u128 128),(R (R Z1014 u24 24) u28 28)⟩,⟨(R (R Z1867 u68 68) u104 104),Z5505,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2742,(R Z5852 u106 106),Z2742,Z2742⟩,⟨Z3635,(R (R (R Z6868 u64 64) u68 68) u128 128),Z3635,Z3635⟩⟩,⟨⟨Z1316,Z5247,Z1316,Z1316⟩,⟨Z2225,Z5604,Z2225,Z2225⟩,⟨Z2942,Z6182,Z2942,Z2942⟩,⟨Z3856,(R Z7049 u71 71),Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R Z270 u8 8),Z4356,(R Z7268 u104 104),(R Z270 u8 8)⟩,⟨(R u93 Z1494 93),Z5367,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2411 109),Z5723,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3100 u128 128),(R (R Z6652 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z830,(R (R Z4592 u39 39) u103 103),(R (R Z7556 u64 64) u128 128),Z830⟩,⟨Z1751,Z5454,Z1751,Z1751⟩,⟨(R u113 Z2602 113),(R Z5800 u106 106),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3455,(R (R (R Z6778 u64 64) u68 68) u128 128),Z3455,Z3455⟩⟩,⟨⟨(R u93 Z1088 93),Z4730,(R (R Z7758 u64 64) u128 128),(R u93 Z1088 93)⟩,⟨Z1948,Z5530,Z1948,Z1948⟩,⟨Z2777,(R Z5974 u68 68),Z2777,Z2777⟩,⟨Z3691,(R Z6903 u70 70),Z3691,Z3691⟩⟩,⟨⟨Z1348,Z5266,Z1348,Z1348⟩,⟨(R u12 Z2252 12),(R (R Z5626 u39 39) u103 103),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z2976,Z6276,Z2976,Z2976⟩,⟨Z3881,(R Z7101 u71 71),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3907,(R (R (R (R Z7127 u28 28) u64 64) u71 71) u128 128),(R u1 Z4 1)⟩,⟨Z1354,Z5271,Z1354,Z1354⟩,⟨(R u12 Z2258 12),(R (R Z5631 u39 39) u103 103),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z2990,(R Z6358 u28 28),Z2990,Z2990⟩⟩,⟨⟨(R u1 Z408 1),Z4368,Z7279,(R u1 Z408 1)⟩,⟨Z1500,Z5372,Z1500,Z1500⟩,⟨Z2435,(R (R Z5728 u39 39) u103 103),Z2435,Z2435⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6668,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4604,(R Z7582 u28 28),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1762 u106 106),Z5459,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2613 113),Z5805,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3463,(R Z6800 u68 68),Z3463,Z3463⟩⟩,⟨⟨Z1114,Z5196,(R Z7771 u104 104),Z1114⟩,⟨(R (R Z1972 u70 70) u104 104),Z5536,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨Z2782,(R (R Z5988 u28 28) u68 68),Z2782,Z2782⟩,⟨Z3710,(R (R Z6924 u70 70) u104 104),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4222 u39 39) u103 103),(R (R (R Z7162 u64 64) u71 71) u128 128),(R u65 Z32 65)⟩,⟨Z1391,(R (R Z5288 u39 39) u103 103),Z1391,Z1391⟩,⟨(R u45 Z2300 45),Z5662,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3018,(R (R Z6448 u64 64) u128 128),Z3018,Z3018⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4482 u39 39) u103 103),Z7356,(R (R Z509 u76 76) u106 106)⟩,⟨Z1553,Z5389,Z1553,Z1553⟩,⟨(R u113 Z2509 113),Z5744,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3211,(R (R Z6712 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z927,(R (R Z4632 u39 39) u103 103),(R (R Z7622 u64 64) u128 128),Z927⟩,⟨Z1819,Z5476,Z1819,Z1819⟩,⟨Z2654,(R (R Z5823 u39 39) u103 103),Z2654,Z2654⟩,⟨Z3531,(R (R Z6832 u28 28) u68 68),Z3531,Z3531⟩⟩,⟨⟨(R u88 Z1175 88),(R Z5215 u106 106),(R (R (R Z7814 u64 64) u104 104) u128 128),(R u88 Z1175 88)⟩,⟨(R u45 Z2084 45),Z5558,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2828,(R Z6022 u68 68),Z2828,Z2828⟩,⟨Z3760,(R Z6965 u70 70),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z4251,Z7208,(R (R Z87 u68 68) u70 70)⟩,⟨Z1446,Z5308,Z1446,Z1446⟩,⟨(R u109 Z2323 109),(R (R Z5683 u39 39) u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3044,Z6554,Z3044,Z3044⟩⟩,⟨⟨(R Z563 u76 76),(R Z4526 u106 106),(R (R Z7391 u64 64) u128 128),(R Z563 u76 76)⟩,⟨(R u93 Z1593 93),Z5408,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2527 49),(R (R Z5766 u39 39) u103 103),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3326,(R (R Z6738 u68 68) u71 71),Z3326,Z3326⟩⟩,⟨⟨Z983,(R Z4656 u106 106),(R (R Z7707 u28 28) u104 104),Z983⟩,⟨Z1835,(R Z5493 u106 106),Z1835,Z1835⟩,⟨Z2680,(R Z5841 u106 106),Z2680,Z2680⟩,⟨Z3596,(R (R (R Z6855 u64 64) u68 68) u128 128),Z3596,Z3596⟩⟩,⟨⟨(R u88 (R u72 Z1247 72) 88),Z5234,(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨Z2197,Z5579,Z2197,Z2197⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6088 u70 70),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,⟨Z3818,(R Z7023 u70 70),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4323,(R Z7245 u28 28),(R u12 Z150 12)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5341,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2357 109),Z5711,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3080,(R Z6608 u104 104),Z3080,Z3080⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4565,Z7522,(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5435 u39 39) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2575,(R (R (R Z5789 u39 39) u103 103) u106 106),Z2575,Z2575⟩,⟨Z3375,(R Z6759 u68 68),Z3375,Z3375⟩⟩,⟨⟨(R u88 Z1028 88),Z4683,(R (R (R Z7732 u28 28) u64 64) u128 128),(R u88 Z1028 88)⟩,⟨(R u109 Z1905 109),(R (R Z5513 u39 39) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2751,Z5863,Z2751,Z2751⟩,⟨Z3644,(R Z6879 u68 68),Z3644,Z3644⟩⟩,⟨⟨(R Z1333 u28 28),Z5253,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2239,Z5611,Z2239,Z2239⟩,⟨Z2958,Z6206,Z2958,Z2958⟩,⟨Z3864,(R (R (R Z7067 u64 64) u71 71) u128 128),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4194,(R Z7138 u71 71),(R u65 Z19 65)⟩,⟨Z1358,Z5276,Z1358,Z1358⟩,⟨Z2263,Z5639,Z2263,Z2263⟩,⟨(R Z2997 u106 106),Z6386,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u65 Z446 65),Z4436,(R Z7309 u28 28),(R u65 Z446 65)⟩,⟨(R u29 Z1504 29),Z5376,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5732 u106 106),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6680,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z883,Z4616,(R (R (R Z7587 u28 28) u64 64) u128 128),Z883⟩,⟨(R Z1786 u39 39),Z5463,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2617 113),Z5809,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3489,(R (R Z6807 u28 28) u68 68),Z3489,Z3489⟩⟩,⟨⟨(R Z1119 u24 24),(R (R Z5200 u39 39) u103 103),(R (R Z7781 u64 64) u128 128),(R Z1119 u24 24)⟩,⟨(R (R Z1976 u70 70) u104 104),Z5540,(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨Z2786,(R Z5996 u68 68),Z2786,Z2786⟩,⟨Z3719,(R (R Z6948 u28 28) u70 70),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4227 u106 106),Z7174,(R u1 Z37 1)⟩,⟨Z1396,(R Z5292 u106 106),Z1396,Z1396⟩,⟨(R u45 Z2306 45),Z5670,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3028,(R Z6510 u28 28),Z3028,Z3028⟩⟩,⟨⟨(R u12 Z519 12),Z4490,Z7364,(R u12 Z519 12)⟩,⟨(R u29 Z1557 29),(R (R Z5393 u39 39) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2513 113),Z5749,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3237,(R (R Z6718 u68 68) u70 70),Z3237,Z3237⟩⟩,⟨⟨Z933,(R (R Z4638 u39 39) u103 103),(R (R Z7631 u64 64) u128 128),Z933⟩,⟨Z1823,(R (R (R Z5481 u39 39) u103 103) u106 106),Z1823,Z1823⟩,⟨Z2663,(R (R Z5827 u39 39) u103 103),Z2663,Z2663⟩,⟨Z3559,(R (R (R (R Z6838 u28 28) u64 64) u68 68) u128 128),Z3559,Z3559⟩⟩,⟨⟨(R Z1200 u71 71),Z5220,(R (R Z7831 u64 64) u128 128),(R Z1200 u71 71)⟩,⟨(R Z2133 u106 106),(R (R Z5562 u39 39) u103 103),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2836 u103 103),(R (R Z6032 u70 70) u71 71),(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨Z3764,(R (R Z6986 u28 28) u70 70),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4274,(R (R Z7214 u64 64) u128 128),(R u1 Z91 1)⟩,⟨(R Z1460 u76 76),Z5312,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u109 Z2328 109),(R Z5688 u106 106),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3048,(R (R Z6567 u64 64) u128 128),Z3048,Z3048⟩⟩,⟨⟨(R u12 Z574 12),Z4531,Z7494,(R u12 Z574 12)⟩,⟨Z1606,Z5415,Z1606,Z1606⟩,⟨(R u49 Z2531 49),(R Z5770 u106 106),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3335,(R (R Z6742 u68 68) u71 71),Z3335,Z3335⟩⟩,⟨⟨Z988,(R Z4662 u106 106),(R Z7712 u28 28),Z988⟩,⟨Z1839,Z5498,Z1839,Z1839⟩,⟨(R u113 Z2713 113),(R Z5845 u106 106),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3616,(R (R Z6859 u68 68) u104 104),Z3616,Z3616⟩⟩,⟨⟨Z1278,Z5238,Z1278,Z1278⟩,⟨Z2211,Z5585,Z2211,Z2211⟩,⟨(R u88 Z2879 88),(R Z6102 u71 71),(R u88 Z2879 88),(R u88 Z2879 88)⟩,⟨Z3829,(R (R (R Z7033 u64 64) u70 70) u128 128),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4336,Z7251,(R u1 Z195 1)⟩,⟨(R u93 Z1487 93),Z5347,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2383 45),Z5716,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3087,(R (R (R Z6626 u64 64) u104 104) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4576,Z7535,(R (R Z747 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5446 u39 39) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2579 49),(R (R Z5793 u39 39) u103 103),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3385,(R Z6766 u68 68),Z3385,Z3385⟩⟩,⟨⟨Z1042,Z4690,(R (R Z7740 u64 64) u128 128),Z1042⟩,⟨Z1931,Z5522,Z1931,Z1931⟩,⟨Z2768,Z5871,Z2768,Z2768⟩,⟨Z3656,(R (R Z6888 u70 70) u71 71),Z3656,Z3656⟩⟩,⟨⟨Z1341,Z5259,Z1341,Z1341⟩,⟨Z2243,(R Z5618 u106 106),Z2243,Z2243⟩,⟨Z2967,(R (R Z6232 u64 64) u128 128),Z2967,Z2967⟩,⟨Z3874,(R Z7088 u71 71),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4202,(R (R (R Z7144 u64 64) u71 71) u128 128),(R u65 Z23 65)⟩,⟨Z1380,Z5280,Z1380,Z1380⟩,⟨Z2285,Z5644,Z2285,Z2285⟩,⟨Z3003,Z6412,Z3003,Z3003⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4446,Z7325,(R u14 (R u12 Z470 12) 14)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5381,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z5736 u106 106),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨(R Z3182 u64 64),Z6692,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z904,(R (R (R Z4623 u39 39) u103 103) u106 106),(R Z7606 u104 104),Z904⟩,⟨Z1800,Z5467,Z1800,Z1800⟩,⟨Z2645,Z5814,Z2645,Z2645⟩,⟨Z3496,(R Z6812 u68 68),Z3496,Z3496⟩⟩,⟨⟨(R u88 Z1132 88),Z5204,(R Z7797 u104 104),(R u88 Z1132 88)⟩,⟨Z2047,Z5549,Z2047,Z2047⟩,⟨Z2802,(R Z6004 u68 68),Z2802,Z2802⟩,⟨Z3733,(R Z6953 u70 70),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4238,Z7179,(R u1 Z41 1)⟩,⟨Z1408,(R Z5296 u106 106),Z1408,Z1408⟩,⟨(R u109 Z2315 109),Z5674,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3032,(R (R (R Z6530 u28 28) u64 64) u128 128),Z3032,Z3032⟩⟩,⟨⟨Z551,Z4510,(R Z7372 u104 104),Z551⟩,⟨(R u29 Z1567 29),(R Z5397 u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2517 113),Z5755,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3261 u128 128),(R (R Z6724 u68 68) u70 70),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z957,(R (R Z4643 u39 39) u103 103),(R Z7691 u28 28),Z957⟩,⟨Z1827,(R (R Z5485 u39 39) u103 103),Z1827,Z1827⟩,⟨Z2671,(R (R Z5832 u39 39) u103 103),Z2671,Z2671⟩,⟨Z3566,(R Z6842 u68 68),Z3566,Z3566⟩⟩,⟨⟨(R u88 (R u72 Z1235 72) 88),Z5225,(R (R Z7841 u64 64) u128 128),(R u88 (R u72 Z1235 72) 88)⟩,⟨Z2152,(R Z5566 u106 106),Z2152,Z2152⟩,⟨Z2840,(R Z6062 u70 70),Z2840,Z2840⟩,⟨Z3773,(R Z6995 u70 70),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4281 u39 39) u103 103),Z7223,(R u1 Z101 1)⟩,⟨(R u29 Z1468 29),(R Z5320 u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2332 45),Z5694,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3052,Z6580,Z3052,Z3052⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4553,(R Z7512 u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5420,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2551 113),Z5775,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3351,(R Z6750 u68 68),Z3351,Z3351⟩⟩,⟨⟨Z999,(R Z4668 u106 106),(R (R (R Z7717 u28 28) u64 64) u128 128),Z999⟩,⟨Z1858,Z5502,Z1858,Z1858⟩,⟨Z2731,(R Z5849 u106 106),Z2731,Z2731⟩,⟨Z3620,(R Z6863 u68 68),Z3620,Z3620⟩⟩,⟨⟨(R u93 Z1299 93),Z5243,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2220,(R (R Z5600 u39 39) u103 103),Z2220,Z2220⟩,⟨(R u113 Z2921 113),(R (R (R Z6168 u64 64) u71 71) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3847,(R (R Z7045 u71 71) u104 104),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u14 Z264 14),(R Z4344 u106 106),(R Z7265 u104 104),(R u14 Z264 14)⟩,⟨(R u93 Z1491 93),Z5364,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2395 45),Z5720,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3094,Z6636,Z3094,Z3094⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4588,(R (R Z7551 u64 64) u128 128),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1736,Z5450,Z1736,Z1736⟩,⟨(R u49 Z2589 49),(R Z5797 u106 106),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3451,(R Z6773 u68 68),Z3451,Z3451⟩⟩,⟨⟨(R u93 Z1077 93),Z4716,(R (R (R Z7747 u64 64) u104 104) u128 128),(R u93 Z1077 93)⟩,⟨Z1943,Z5526,Z1943,Z1943⟩,⟨Z2772,(R (R Z5958 u68 68) u71 71),Z2772,Z2772⟩,⟨Z3679,(R (R Z6895 u70 70) u71 71),Z3679,Z3679⟩⟩,⟨⟨Z1345,Z5263,Z1345,Z1345⟩,⟨Z2248,Z5623,Z2248,Z2248⟩,⟨Z2971,(R Z6262 u104 104),Z2971,Z2971⟩,⟨Z3878,(R Z7098 u71 71),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4215,(R (R (R (R Z7151 u64 64) u71 71) u104 104) u128 128),(R u65 Z27 65)⟩,⟨(R Z1384 u28 28),Z5284,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z5655 u39 39) u103 103),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3011,Z6428,Z3011,Z3011⟩⟩,⟨⟨(R u14 Z478 14),Z4463,(R (R Z7345 u28 28) u104 104),(R u14 Z478 14)⟩,⟨(R u93 Z1530 93),Z5385,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2505 49),Z5740,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3206 u128 128),(R (R Z6700 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z908,(R (R Z4628 u39 39) u103 103),Z7612,Z908⟩,⟨(R Z1814 u103 103),Z5472,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2649,(R (R (R Z5819 u39 39) u103 103) u106 106),Z2649,Z2649⟩,⟨Z3505,(R (R (R Z6817 u64 64) u68 68) u128 128),Z3505,Z3505⟩⟩,⟨⟨Z1148,Z5211,(R Z7804 u104 104),Z1148⟩,⟨(R (R Z2054 u8 8) u39 39),Z5553,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2817,(R Z6014 u68 68),Z2817,Z2817⟩,⟨Z3741,(R Z6961 u70 70),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4246,Z7183,(R u1 Z45 1)⟩,⟨Z1412,Z5302,Z1412,Z1412⟩,⟨(R u109 Z2319 109),Z5679,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3037,(R Z6540 u104 104),Z3037,Z3037⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4521 u39 39) u103 103),(R (R Z7382 u64 64) u128 128),(R Z559 u76 76)⟩,⟨(R u93 Z1583 93),(R Z5401 u106 106),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2523 49),(R (R Z5762 u39 39) u103 103),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3319,(R (R Z6731 u68 68) u71 71),Z3319,Z3319⟩⟩,⟨⟨Z971,(R (R Z4648 u39 39) u103 103),(R Z7698 u28 28),Z971⟩,⟨Z1831,(R Z5489 u106 106),Z1831,Z1831⟩,⟨Z2676,(R (R Z5837 u39 39) u103 103),Z2676,Z2676⟩,⟨Z3575,(R Z6849 u68 68),Z3575,Z3575⟩⟩,⟨⟨(R u88 (R u72 Z1241 72) 88),Z5229,(R (R Z7848 u64 64) u128 128),(R u88 (R u72 Z1241 72) 88)⟩,⟨Z2159,Z5572,Z2159,Z2159⟩,⟨Z2852,(R Z6074 u70 70),Z2852,Z2852⟩,⟨Z3795,(R Z7005 u70 70),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4290,(R Z7241 u28 28),(R u65 Z128 65)⟩,⟨(R u29 Z1473 29),Z5328,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5701,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3066,(R (R Z6598 u64 64) u128 128),Z3066,Z3066⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4559 u39 39) u103 103),(R Z7517 u28 28),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u88 (R u80 Z1649 80) 88),Z5429,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u113 Z2555 113),Z5784,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3357,(R Z6755 u68 68),Z3357,Z3357⟩⟩,⟨⟨(R (R Z1015 u24 24) u28 28),Z4676,(R Z7723 u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨(R Z1868 u68 68),Z5508,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2743,Z5854,Z2743,Z2743⟩,⟨Z3637,(R Z6869 u68 68),Z3637,Z3637⟩⟩,⟨⟨Z1327,Z5248,Z1327,Z1327⟩,⟨Z2235,Z5607,Z2235,Z2235⟩,⟨Z2946,(R Z6190 u28 28),Z2946,Z2946⟩,⟨Z3859,(R Z7059 u71 71),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z314,Z4358,(R (R (R Z7271 u64 64) u104 104) u128 128),Z314⟩,⟨(R u93 Z1495 93),Z5368,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2412 109),Z5724,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R Z3101 u128 128),Z6656,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4594 u106 106),(R (R Z7560 u64 64) u128 128),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1757,Z5455,Z1757,Z1757⟩,⟨(R u113 Z2603 113),(R Z5801 u106 106),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3456,(R Z6793 u68 68),Z3456,Z3456⟩⟩,⟨⟨Z1091,Z4731,Z7759,Z1091⟩,⟨Z1949,Z5532,Z1949,Z1949⟩,⟨Z2778,(R Z5976 u68 68),Z2778,Z2778⟩,⟨Z3692,(R Z6907 u70 70),Z3692,Z3692⟩⟩,⟨⟨Z1349,Z5267,Z1349,Z1349⟩,⟨Z2253,(R (R Z5627 u39 39) u103 103),Z2253,Z2253⟩,⟨Z2979,Z6282,Z2979,Z2979⟩,⟨Z3882,(R Z7103 u71 71),Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3943 u39 39) u103 103),(R Z7128 u71 71),(R u1 Z8 1)⟩,⟨Z1355,Z5273,Z1355,Z1355⟩,⟨(R u12 Z2260 12),(R Z5632 u106 106),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z2993 u106 106),Z6366,(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4390 u39 39) u103 103),(R (R Z7282 u64 64) u128 128),(R u65 Z434 65)⟩,⟨(R u29 Z1501 29),Z5373,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2457 u16 16),(R (R Z5729 u39 39) u103 103),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6670 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4608,(R Z7583 u28 28),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1763 u106 106),Z5460,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2614 113),Z5806,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3465,(R Z6801 u68 68),Z3465,Z3465⟩⟩,⟨⟨(R Z1116 u24 24),Z5197,(R Z7774 u104 104),(R Z1116 u24 24)⟩,⟨(R (R Z1973 u70 70) u104 104),Z5537,(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨Z2783,(R Z5990 u68 68),Z2783,Z2783⟩,⟨Z3715,(R Z6925 u70 70),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4223 u39 39) u103 103),(R (R (R Z7166 u64 64) u71 71) u128 128),(R u65 Z34 65)⟩,⟨Z1392,(R (R Z5289 u39 39) u103 103),Z1392,Z1392⟩,⟨(R u45 Z2302 45),(R (R Z5664 u39 39) u103 103),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3019,(R Z6496 u28 28),Z3019,Z3019⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R (R Z4483 u39 39) u103 103),Z7357,(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1554 29),(R (R (R Z5390 u39 39) u103 103) u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2510 113),Z5746,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3233 u64 64),(R (R (R Z6713 u68 68) u70 70) u71 71),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z929,(R (R Z4633 u39 39) u103 103),(R (R Z7626 u64 64) u128 128),Z929⟩,⟨Z1820,Z5477,Z1820,Z1820⟩,⟨Z2659,(R (R Z5824 u39 39) u103 103),Z2659,Z2659⟩,⟨Z3533,(R (R Z6833 u28 28) u68 68),Z3533,Z3533⟩⟩,⟨⟨(R u88 Z1178 88),Z5216,(R (R Z7822 u64 64) u128 128),(R u88 Z1178 88)⟩,⟨(R u45 Z2095 45),(R (R (R Z5559 u39 39) u103 103) u106 106),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2831,(R Z6024 u68 68),Z2831,Z2831⟩,⟨Z3761,(R (R (R Z6970 u64 64) u70 70) u128 128),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z88,Z4252,Z7209,Z88⟩,⟨Z1448,Z5309,Z1448,Z1448⟩,⟨(R u109 Z2324 109),(R (R Z5684 u39 39) u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3045,Z6560,Z3045,Z3045⟩⟩,⟨⟨Z564,(R Z4527 u106 106),(R (R Z7394 u64 64) u128 128),Z564⟩,⟨(R u93 Z1594 93),Z5411,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2528 49),(R (R Z5767 u39 39) u103 103),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3328,(R (R Z6739 u68 68) u71 71),Z3328,Z3328⟩⟩,⟨⟨Z984,(R Z4658 u106 106),(R (R Z7708 u28 28) u104 104),Z984⟩,⟨Z1836,Z5494,Z1836,Z1836⟩,⟨Z2681,(R Z5842 u106 106),Z2681,Z2681⟩,⟨Z3613,(R (R Z6856 u68 68) u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u88 Z1249 88),Z5235,(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨Z2198,Z5580,Z2198,Z2198⟩,⟨Z2867,(R Z6092 u70 70),Z2867,Z2867⟩,⟨Z3823,(R (R (R Z7026 u64 64) u70 70) u128 128),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4325,(R (R (R Z7247 u28 28) u64 64) u128 128),(R u12 Z155 12)⟩,⟨(R u93 Z1484 93),Z5342,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2358 109),Z5712,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3081,(R Z6616 u104 104),Z3081,Z3081⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4566,Z7524,(R u14 (R Z696 u13 13) 14)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5438,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2576 49),(R (R Z5790 u39 39) u103 103),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3378,(R Z6760 u68 68),Z3378,Z3378⟩⟩,⟨⟨Z1030,Z4684,(R Z7733 u104 104),Z1030⟩,⟨(R u109 Z1906 109),Z5515,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2754,Z5864,Z2754,Z2754⟩,⟨Z3645,(R (R (R Z6880 u64 64) u68 68) u128 128),Z3645,Z3645⟩⟩,⟨⟨Z1335,Z5255,Z1335,Z1335⟩,⟨Z2240,Z5613,Z2240,Z2240⟩,⟨Z2959,Z6210,Z2959,Z2959⟩,⟨Z3866,(R Z7082 u71 71),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4195,(R Z7139 u71 71),(R u65 Z20 65)⟩,⟨Z1359,(R (R Z5277 u39 39) u103 103),Z1359,Z1359⟩,⟨Z2273,Z5641,Z2273,Z2273⟩,⟨Z2999,(R (R Z6398 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z455,(R (R Z4437 u39 39) u103 103),Z7313,Z455⟩,⟨(R u29 Z1505 29),Z5378,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z5733 u106 106),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3158,(R (R Z6686 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z894,Z4618,(R Z7597 u104 104),Z894⟩,⟨(R Z1788 u39 39),Z5464,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2626,Z5810,Z2626,Z2626⟩,⟨Z3491,(R Z6809 u68 68),Z3491,Z3491⟩⟩,⟨⟨(R Z1121 u24 24),(R Z5201 u106 106),Z7783,(R Z1121 u24 24)⟩,⟨Z2041,Z5541,Z2041,Z2041⟩,⟨Z2787,(R (R Z5998 u68 68) u104 104),Z2787,Z2787⟩,⟨Z3722,(R Z6949 u70 70),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4228 u106 106),Z7175,(R u1 Z38 1)⟩,⟨Z1402,(R Z5293 u106 106),Z1402,Z1402⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5671,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3029,(R Z6516 u28 28),Z3029,Z3029⟩⟩,⟨⟨(R u12 Z522 12),Z4502,(R (R Z7369 u64 64) u128 128),(R u12 Z522 12)⟩,⟨(R u29 Z1564 29),(R (R Z5394 u39 39) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2514 113),Z5752,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3258 u128 128),(R (R (R Z6720 u28 28) u68 68) u70 70),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z934,(R (R Z4639 u39 39) u103 103),(R (R Z7632 u64 64) u128 128),Z934⟩,⟨Z1824,(R (R Z5482 u39 39) u103 103),Z1824,Z1824⟩,⟨Z2665,(R (R Z5828 u39 39) u103 103),Z2665,Z2665⟩,⟨Z3560,(R Z6839 u68 68),Z3560,Z3560⟩⟩,⟨⟨(R u88 Z1229 88),Z5221,(R (R Z7832 u64 64) u128 128),(R u88 Z1229 88)⟩,⟨Z2147,(R (R Z5563 u39 39) u103 103),Z2147,Z2147⟩,⟨(R Z2837 u103 103),(R Z6034 u70 70),(R Z2837 u103 103),(R Z2837 u103 103)⟩,⟨Z3765,(R (R Z6987 u28 28) u70 70),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4276,Z7220,(R u1 Z92 1)⟩,⟨(R Z1462 u76 76),Z5316,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2329,(R Z5689 u106 106),Z2329,Z2329⟩,⟨Z3049,(R (R Z6568 u64 64) u128 128),Z3049,Z3049⟩⟩,⟨⟨(R u12 Z580 12),Z4546,Z7496,(R u12 Z580 12)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z5416,(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u49 Z2532 49),(R Z5771 u106 106),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3337,(R (R Z6744 u68 68) u71 71),Z3337,Z3337⟩⟩,⟨⟨Z989,(R Z4663 u106 106),(R Z7713 u28 28),Z989⟩,⟨Z1846,Z5499,Z1846,Z1846⟩,⟨(R u113 Z2714 113),(R Z5846 u106 106),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3617,(R (R Z6860 u68 68) u104 104),Z3617,Z3617⟩⟩,⟨⟨(R u93 Z1281 93),(R (R Z5239 u39 39) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2212,Z5587,Z2212,Z2212⟩,⟨(R (R Z2887 u104 104) u128 128),(R Z6114 u71 71),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩,⟨Z3830,(R Z7037 u71 71),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),(R (R Z4338 u39 39) u103 103),Z7252,(R (R Z244 u70 70) u71 71)⟩,⟨(R u93 Z1488 93),Z5352,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2385 45),(R (R Z5717 u39 39) u103 103),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3088,(R (R (R Z6628 u64 64) u104 104) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4579,(R (R Z7538 u64 64) u128 128),(R (R Z748 u13 13) u16 16)⟩,⟨Z1712,(R Z5447 u106 106),Z1712,Z1712⟩,⟨(R u49 Z2586 49),(R (R Z5794 u39 39) u103 103),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3432,(R (R Z6768 u28 28) u68 68),Z3432,Z3432⟩⟩,⟨⟨(R u29 Z1044 29),Z4691,(R Z7741 u104 104),(R u29 Z1044 29)⟩,⟨Z1936,Z5523,Z1936,Z1936⟩,⟨Z2769,Z5872,Z2769,Z2769⟩,⟨Z3672,(R (R Z6892 u70 70) u71 71),Z3672,Z3672⟩⟩,⟨⟨Z1342,(R (R Z5260 u39 39) u103 103),Z1342,Z1342⟩,⟨Z2245,Z5619,Z2245,Z2245⟩,⟨Z2968,Z6238,Z2968,Z2968⟩,⟨Z3875,(R Z7089 u71 71),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4203,(R (R Z7145 u71 71) u104 104),(R u65 Z24 65)⟩,⟨(R Z1381 u28 28),Z5281,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R (R Z2290 u76 76) u106 106),Z5645,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3005,Z6416,Z3005,Z3005⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4447,Z7327,(R u14 (R u12 Z471 12) 14)⟩,⟨(R u29 Z1509 29),(R (R Z5382 u39 39) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2490 49),(R Z5737 u106 106),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3183,Z6694,Z3183,Z3183⟩⟩,⟨⟨Z905,(R (R (R Z4624 u39 39) u103 103) u106 106),(R Z7607 u104 104),Z905⟩,⟨Z1801,Z5468,Z1801,Z1801⟩,⟨Z2646,Z5816,Z2646,Z2646⟩,⟨Z3498,(R Z6813 u68 68),Z3498,Z3498⟩⟩,⟨⟨(R u88 Z1134 88),Z5206,(R Z7801 u104 104),(R u88 Z1134 88)⟩,⟨(R Z2051 u39 39),Z5550,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2805,(R Z6006 u68 68),Z2805,Z2805⟩,⟨Z3735,(R Z6954 u70 70),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4240,(R Z7180 u104 104),(R u1 Z42 1)⟩,⟨Z1409,(R Z5297 u106 106),Z1409,Z1409⟩,⟨(R u109 Z2316 109),Z5675,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3033,(R (R (R Z6532 u28 28) u64 64) u128 128),Z3033,Z3033⟩⟩,⟨⟨Z555,Z4514,(R Z7375 u104 104),Z555⟩,⟨(R u29 Z1568 29),(R Z5398 u106 106),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2519 113),Z5757,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3263,(R (R Z6725 u68 68) u70 70),Z3263,Z3263⟩⟩,⟨⟨Z959,(R (R Z4644 u39 39) u103 103),(R Z7692 u28 28),Z959⟩,⟨Z1828,(R (R Z5486 u39 39) u103 103),Z1828,Z1828⟩,⟨Z2672,(R (R Z5833 u39 39) u103 103),Z2672,Z2672⟩,⟨Z3568,(R Z6843 u68 68),Z3568,Z3568⟩⟩,⟨⟨(R u88 Z1236 88),Z5226,(R (R Z7842 u64 64) u128 128),(R u88 Z1236 88)⟩,⟨Z2156,(R Z5567 u106 106),Z2156,Z2156⟩,⟨Z2841,(R Z6064 u70 70),Z2841,Z2841⟩,⟨Z3774,(R (R (R Z7000 u64 64) u70 70) u128 128),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4282 u39 39) u103 103),(R Z7238 u28 28),(R u1 Z102 1)⟩,⟨(R u29 Z1469 29),Z5322,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5695,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3054,Z6584,Z3054,Z3054⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4555,(R Z7513 u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R Z5423 u39 39) u103 103),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2552 113),Z5776,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3352,(R Z6751 u68 68),Z3352,Z3352⟩⟩,⟨⟨Z1005,(R Z4670 u106 106),(R Z7718 u28 28),Z1005⟩,⟨(R Z1865 u104 104),Z5503,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2734,(R Z5850 u106 106),Z2734,Z2734⟩,⟨Z3632,(R Z6864 u68 68),Z3632,Z3632⟩⟩,⟨⟨Z1304,Z5245,Z1304,Z1304⟩,⟨Z2223,(R Z5601 u106 106),Z2223,Z2223⟩,⟨(R u113 Z2928 113),Z6170,(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨Z3848,(R Z7046 u71 71),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u14 Z265 14),Z4346,(R Z7266 u104 104),(R u14 Z265 14)⟩,⟨(R u93 Z1492 93),(R (R Z5365 u39 39) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2398 45),Z5721,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3098,Z6638,Z3098,Z3098⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z4589 u39 39) u103 103),Z7552,(R u80 (R u72 Z823 72) 80)⟩,⟨Z1737,Z5452,Z1737,Z1737⟩,⟨(R u49 Z2590 49),(R Z5798 u106 106),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3452,(R Z6774 u68 68),Z3452,Z3452⟩⟩,⟨⟨(R u93 Z1082 93),Z4722,Z7748,(R u93 Z1082 93)⟩,⟨Z1945,Z5527,Z1945,Z1945⟩,⟨Z2774,(R Z5962 u68 68),Z2774,Z2774⟩,⟨Z3689,(R (R (R (R Z6900 u64 64) u70 70) u71 71) u128 128),Z3689,Z3689⟩⟩,⟨⟨Z1346,Z5264,Z1346,Z1346⟩,⟨(R u12 Z2249 12),Z5624,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2972,Z6266,Z2972,Z2972⟩,⟨Z3879,(R (R Z7099 u71 71) u104 104),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4216,(R Z7152 u71 71),(R u65 Z28 65)⟩,⟨(R Z1385 u28 28),(R (R (R Z5285 u39 39) u103 103) u106 106),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2297 45),(R Z5656 u106 106),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3012,Z6432,Z3012,Z3012⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4466,(R Z7346 u28 28),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1531 93),Z5386,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2506 113),Z5741,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3207 u128 128),(R (R Z6706 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z920,(R (R Z4629 u39 39) u103 103),(R (R Z7617 u64 64) u128 128),Z920⟩,⟨Z1815,(R (R Z5473 u39 39) u103 103),Z1815,Z1815⟩,⟨Z2651,(R (R (R Z5820 u39 39) u103 103) u106 106),Z2651,Z2651⟩,⟨Z3506,(R (R Z6829 u28 28) u68 68),Z3506,Z3506⟩⟩,⟨⟨Z1160,Z5212,(R (R (R Z7807 u64 64) u104 104) u128 128),Z1160⟩,⟨(R (R Z2055 u8 8) u39 39),Z5554,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2818,(R Z6016 u68 68),Z2818,Z2818⟩,⟨Z3756,(R Z6962 u70 70),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4247,Z7184,(R u65 Z69 65)⟩,⟨Z1440,Z5304,Z1440,Z1440⟩,⟨(R u109 Z2320 109),(R (R (R Z5680 u39 39) u103 103) u106 106),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3038,Z6544,Z3038,Z3038⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4522 u39 39) u103 103),Z7383,(R Z560 u76 76)⟩,⟨(R u93 Z1590 93),Z5403,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2524 49),(R (R Z5763 u39 39) u103 103),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3320,(R (R Z6734 u68 68) u71 71),Z3320,Z3320⟩⟩,⟨⟨Z979,(R Z4650 u106 106),(R (R (R Z7704 u28 28) u64 64) u128 128),Z979⟩,⟨Z1832,(R Z5490 u106 106),Z1832,Z1832⟩,⟨Z2677,(R Z5838 u106 106),Z2677,Z2677⟩,⟨Z3589,(R Z6850 u68 68),Z3589,Z3589⟩⟩,⟨⟨(R u88 (R u72 Z1243 72) 88),Z5230,(R (R Z7852 u64 64) u128 128),(R u88 (R u72 Z1243 72) 88)⟩,⟨Z2160,Z5573,Z2160,Z2160⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z6076 u70 70),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩,⟨Z3799,(R (R Z7010 u70 70) u104 104),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4296,(R Z7242 u28 28),(R u65 Z129 65)⟩,⟨(R u29 Z1474 29),Z5329,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2337 45),Z5708,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R Z6599 u64 64) u128 128),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R Z4560 u39 39) u103 103),(R Z7518 u28 28),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5430,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2556 113),Z5785,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3359,(R (R Z6756 u68 68) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u88 Z1020 88),Z4678,(R (R (R Z7726 u28 28) u64 64) u128 128),(R u88 Z1020 88)⟩,⟨(R (R Z1869 u68 68) u104 104),Z5510,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨Z2748,Z5856,Z2748,Z2748⟩,⟨Z3639,(R Z6870 u68 68),Z3639,Z3639⟩⟩,⟨⟨(R Z1328 u28 28),Z5249,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2236,Z5608,Z2236,Z2236⟩,⟨Z2947,Z6194,Z2947,Z2947⟩,⟨Z3860,(R (R Z7060 u71 71) u104 104),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R Z321 u8 8),Z4362,Z7272,(R Z321 u8 8)⟩,⟨(R u93 Z1496 93),Z5369,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2420 109),(R (R (R Z5725 u39 39) u103 103) u106 106),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3103 u128 128),Z6658,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4595 u106 106),(R (R Z7563 u64 64) u128 128),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1759 u106 106),(R (R Z5456 u39 39) u103 103),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2604 113),Z5802,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3458,(R (R Z6795 u28 28) u68 68),Z3458,Z3458⟩⟩,⟨⟨Z1095,Z4732,(R (R Z7762 u64 64) u128 128),Z1095⟩,⟨Z1956,Z5533,Z1956,Z1956⟩,⟨Z2779,(R Z5978 u68 68),Z2779,Z2779⟩,⟨Z3694,(R (R Z6909 u70 70) u104 104),Z3694,Z3694⟩⟩,⟨⟨Z1350,Z5268,Z1350,Z1350⟩,⟨Z2254,(R (R Z5628 u39 39) u103 103),Z2254,Z2254⟩,⟨Z2983,Z6286,Z2983,Z2983⟩,⟨Z3883,(R Z7105 u71 71),Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3963,(R (R Z7129 u71 71) u104 104),(R u1 Z14 1)⟩,⟨Z1356,Z5274,Z1356,Z1356⟩,⟨(R u12 Z2261 12),(R Z5633 u106 106),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z2994,Z6374,Z2994,Z2994⟩⟩,⟨⟨(R u65 Z440 65),Z4422,(R (R Z7286 u64 64) u128 128),(R u65 Z440 65)⟩,⟨(R u29 Z1502 29),(R (R Z5374 u39 39) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z5730 u39 39) u103 103),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6672 u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4612,(R Z7584 u28 28),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1765,Z5461,Z1765,Z1765⟩,⟨(R u113 Z2615 113),Z5807,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3467,(R Z6802 u68 68),Z3467,Z3467⟩⟩,⟨⟨(R Z1117 u24 24),Z5198,(R (R (R Z7775 u64 64) u104 104) u128 128),(R Z1117 u24 24)⟩,⟨(R (R Z1974 u70 70) u104 104),Z5538,(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨Z2784,(R Z5992 u68 68),Z2784,Z2784⟩,⟨Z3716,(R Z6926 u70 70),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4224 u39 39) u103 103),(R Z7168 u71 71),Z35⟩,⟨Z1394,(R (R Z5290 u39 39) u103 103),Z1394,Z1394⟩,⟨(R u45 Z2303 45),Z5666,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3023,(R Z6500 u28 28),Z3023,Z3023⟩⟩,⟨⟨Z512,(R (R Z4484 u39 39) u103 103),(R Z7362 u104 104),Z512⟩,⟨(R u29 Z1555 29),(R (R Z5391 u39 39) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2511 113),Z5747,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3234 u64 64),(R (R Z6714 u68 68) u70 70),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z931,(R (R Z4634 u39 39) u103 103),Z7628,Z931⟩,⟨Z1821,Z5478,Z1821,Z1821⟩,⟨Z2660,(R (R Z5825 u39 39) u103 103),Z2660,Z2660⟩,⟨Z3536,(R (R Z6834 u28 28) u68 68),Z3536,Z3536⟩⟩,⟨⟨(R u88 Z1179 88),Z5217,(R (R Z7826 u64 64) u128 128),(R u88 Z1179 88)⟩,⟨(R u109 Z2121 109),(R (R Z5560 u39 39) u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2834 u103 103),(R (R (R Z6026 u64 64) u68 68) u128 128),(R Z2834 u103 103),(R Z2834 u103 103)⟩,⟨Z3762,(R (R Z6982 u28 28) u70 70),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4256,Z7210,(R u1 Z89 1)⟩,⟨Z1452,Z5310,Z1452,Z1452⟩,⟨(R u109 Z2325 109),(R (R Z5685 u39 39) u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3046,Z6564,Z3046,Z3046⟩⟩,⟨⟨(R u12 Z567 12),(R Z4528 u106 106),(R Z7490 u28 28),(R u12 Z567 12)⟩,⟨(R u93 Z1595 93),Z5412,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2529 49),(R Z5768 u106 106),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3331,(R (R (R Z6740 u68 68) u71 71) u104 104),Z3331,Z3331⟩⟩,⟨⟨Z985,(R Z4659 u106 106),(R (R Z7709 u28 28) u104 104),Z985⟩,⟨Z1837,Z5496,Z1837,Z1837⟩,⟨(R u49 Z2682 49),(R Z5843 u106 106),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3614,(R (R Z6857 u68 68) u104 104),Z3614,Z3614⟩⟩,⟨⟨Z1254,Z5236,Z1254,Z1254⟩,⟨Z2199,Z5583,Z2199,Z2199⟩,⟨(R u88 Z2870 88),(R (R (R Z6098 u64 64) u70 70) u128 128),(R u88 Z2870 88),(R u88 Z2870 88)⟩,⟨Z3824,(R Z7027 u70 70),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4328,Z7248,(R u12 Z161 12)⟩,⟨(R u93 Z1485 93),Z5343,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2363 109),Z5713,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3082,(R Z6620 u104 104),Z3082,Z3082⟩⟩,⟨⟨Z724,Z4567,Z7525,Z724⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5441,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2577 49),(R (R Z5791 u39 39) u103 103),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3380,(R Z6762 u68 68),Z3380,Z3380⟩⟩,⟨⟨(R u88 Z1033 88),Z4686,Z7734,(R u88 Z1033 88)⟩,⟨Z1924,Z5516,Z1924,Z1924⟩,⟨Z2759,Z5867,Z2759,Z2759⟩,⟨Z3649,(R (R Z6884 u70 70) u71 71),Z3649,Z3649⟩⟩,⟨⟨Z1336,Z5257,Z1336,Z1336⟩,⟨Z2241,Z5616,Z2241,Z2241⟩,⟨Z2962,Z6218,Z2962,Z2962⟩,⟨Z3868,(R (R Z7084 u28 28) u71 71),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4196,(R Z7141 u71 71),(R u65 Z21 65)⟩,⟨Z1360,(R Z5278 u106 106),Z1360,Z1360⟩,⟨Z2274,Z5642,Z2274,Z2274⟩,⟨Z3000,(R (R Z6400 u64 64) u128 128),Z3000,Z3000⟩⟩,⟨⟨Z459,(R (R Z4438 u39 39) u103 103),Z7315,Z459⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5379,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u80 Z2468 80),(R Z5734 u106 106),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R Z3180 u64 64),(R (R Z6688 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z895,Z4620,Z7601,Z895⟩,⟨Z1789,(R (R Z5465 u39 39) u103 103),Z1789,Z1789⟩,⟨Z2628,Z5812,Z2628,Z2628⟩,⟨Z3493,(R (R Z6810 u68 68) u104 104),Z3493,Z3493⟩⟩,⟨⟨(R u88 Z1122 88),Z5202,(R (R Z7786 u64 64) u128 128),(R u88 Z1122 88)⟩,⟨Z2042,(R (R Z5543 u39 39) u103 103),Z2042,Z2042⟩,⟨Z2792,(R (R Z6000 u68 68) u104 104),Z2792,Z2792⟩,⟨Z3724,(R Z6950 u70 70),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4230,(R Z7177 u28 28),(R u1 Z39 1)⟩,⟨Z1406,(R Z5294 u106 106),Z1406,Z1406⟩,⟨(R u109 Z2313 109),(R (R Z5672 u39 39) u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3030,(R Z6518 u28 28),Z3030,Z3030⟩⟩,⟨⟨Z531,Z4506,(R Z7370 u104 104),Z531⟩,⟨(R u29 Z1565 29),(R (R Z5395 u39 39) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2515 113),(R (R Z5753 u39 39) u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3259 u128 128),(R (R Z6722 u68 68) u70 70),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z936,(R (R Z4640 u39 39) u103 103),(R (R Z7689 u28 28) u104 104),Z936⟩,⟨Z1825,(R (R Z5483 u39 39) u103 103),Z1825,Z1825⟩,⟨Z2668,(R (R Z5830 u39 39) u103 103),Z2668,Z2668⟩,⟨Z3563,(R (R Z6840 u68 68) u104 104),Z3563,Z3563⟩⟩,⟨⟨(R u88 (R u72 Z1230 72) 88),Z5223,Z7838,(R u88 (R u72 Z1230 72) 88)⟩,⟨Z2150,(R (R Z5564 u39 39) u103 103),Z2150,Z2150⟩,⟨(R Z2838 u103 103),(R Z6046 u70 70),(R Z2838 u103 103),(R Z2838 u103 103)⟩,⟨Z3767,(R (R (R (R Z6991 u28 28) u64 64) u70 70) u128 128),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4277,Z7221,(R u1 Z99 1)⟩,⟨(R Z1464 u76 76),Z5317,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u45 Z2330 45),(R Z5690 u106 106),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3050,(R Z6572 u104 104),Z3050,Z3050⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4547,Z7497,(R (R u12 Z587 12) u16 16)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z5418,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2549 113),(R Z5772 u106 106),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3339,(R (R (R (R Z6747 u64 64) u68 68) u71 71) u128 128),Z3339,Z3339⟩⟩,⟨⟨Z992,(R Z4666 u106 106),(R Z7714 u28 28),Z992⟩,⟨Z1847,Z5500,Z1847,Z1847⟩,⟨(R u113 Z2719 113),(R Z5847 u106 106),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3618,(R (R Z6861 u68 68) u104 104),Z3618,Z3618⟩⟩,⟨⟨(R u93 Z1287 93),(R Z5240 u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2214,Z5589,Z2214,Z2214⟩,⟨Z2893,(R Z6146 u71 71),Z2893,Z2893⟩,⟨Z3842,(R Z7039 u71 71),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u14 Z255 14),(R Z4342 u106 106),(R Z7257 u104 104),(R u14 Z255 14)⟩,⟨(R u93 Z1489 93),Z5353,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2386 45),(R Z5718 u106 106),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3092,Z6630,Z3092,Z3092⟩⟩,⟨⟨(R Z776 u71 71),Z4583,(R (R (R Z7545 u64 64) u104 104) u128 128),(R Z776 u71 71)⟩,⟨Z1723,Z5448,Z1723,Z1723⟩,⟨(R u49 Z2587 49),(R (R Z5795 u39 39) u103 103),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3433,(R (R Z6771 u68 68) u104 104),Z3433,Z3433⟩⟩,⟨⟨(R u93 Z1070 93),Z4700,(R Z7742 u104 104),(R u93 Z1070 93)⟩,⟨Z1937,(R (R Z5524 u39 39) u103 103),Z1937,Z1937⟩,⟨Z2770,(R (R Z5954 u68 68) u70 70),Z2770,Z2770⟩,⟨Z3675,(R (R (R Z6893 u70 70) u71 71) u104 104),Z3675,Z3675⟩⟩,⟨⟨Z1343,(R Z5261 u106 106),Z1343,Z1343⟩,⟨(R u12 Z2246 12),Z5620,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2969,(R Z6250 u28 28),Z2969,Z2969⟩,⟨Z3876,(R Z7091 u71 71),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4206,(R (R Z7146 u71 71) u104 104),(R u65 Z25 65)⟩,⟨(R Z1382 u28 28),Z5282,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R (R Z2291 u76 76) u106 106),Z5646,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3006,Z6422,Z3006,Z3006⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z4458,Z7328,(R u14 (R u12 Z472 12) 14)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5383 u106 106),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2492 49),Z5738,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3202,Z6696,Z3202,Z3202⟩⟩,⟨⟨Z906,(R (R Z4626 u39 39) u103 103),(R Z7608 u104 104),Z906⟩,⟨(R Z1812 u103 103),Z5469,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2647,(R (R (R Z5817 u39 39) u103 103) u106 106),Z2647,Z2647⟩,⟨Z3500,(R Z6814 u68 68),Z3500,Z3500⟩⟩,⟨⟨(R u88 Z1136 88),Z5208,(R (R (R Z7802 u64 64) u104 104) u128 128),(R u88 Z1136 88)⟩,⟨(R (R Z2052 u8 8) u39 39),(R (R Z5551 u39 39) u103 103),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R Z2810 u39 39),(R Z6008 u68 68),(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z3737,(R Z6955 u70 70),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4242,Z7181,(R u1 Z43 1)⟩,⟨Z1410,Z5298,Z1410,Z1410⟩,⟨(R u109 Z2317 109),Z5676,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3034,Z6536,Z3034,Z3034⟩⟩,⟨⟨Z556,Z4517,(R (R (R Z7376 u64 64) u104 104) u128 128),Z556⟩,⟨(R u29 Z1569 29),(R Z5399 u106 106),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2521 113),Z5759,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3317,(R (R Z6727 u68 68) u70 70),Z3317,Z3317⟩⟩,⟨⟨Z960,(R (R Z4646 u39 39) u103 103),(R (R (R Z7696 u28 28) u64 64) u128 128),Z960⟩,⟨Z1829,(R (R Z5487 u39 39) u103 103),Z1829,Z1829⟩,⟨Z2674,(R (R Z5834 u39 39) u103 103),Z2674,Z2674⟩,⟨Z3569,(R (R (R Z6847 u64 64) u68 68) u128 128),Z3569,Z3569⟩⟩,⟨⟨(R u88 (R u72 Z1237 72) 88),(R (R Z5227 u39 39) u103 103),(R (R Z7845 u64 64) u128 128),(R u88 (R u72 Z1237 72) 88)⟩,⟨Z2157,(R Z5570 u106 106),Z2157,Z2157⟩,⟨Z2843,(R (R Z6070 u70 70) u104 104),Z2843,Z2843⟩,⟨Z3793,(R (R Z7001 u70 70) u104 104),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4286 u106 106),(R Z7239 u28 28),(R u1 Z103 1)⟩,⟨(R u29 Z1470 29),Z5323,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2334 45),Z5697,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3055,Z6588,Z3055,Z3055⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4556,(R Z7515 u28 28),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),Z5426,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2553 113),Z5777,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3353,(R (R Z6753 u28 28) u68 68),Z3353,Z3353⟩⟩,⟨⟨(R (R Z1011 u24 24) u28 28),(R Z4671 u106 106),(R Z7719 u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨(R (R Z1866 u68 68) u104 104),Z5504,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2736,(R Z5851 u106 106),Z2736,Z2736⟩,⟨Z3633,(R Z6865 u68 68),Z3633,Z3633⟩⟩,⟨⟨Z1307,Z5246,Z1307,Z1307⟩,⟨Z2224,Z5603,Z2224,Z2224⟩,⟨(R u113 Z2934 113),Z6178,(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z3854,(R Z7047 u71 71),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u14 Z267 14),Z4349,(R Z7267 u104 104),(R u14 Z267 14)⟩,⟨(R u93 Z1493 93),(R Z5366 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2409 109),Z5722,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3099 u128 128),(R (R Z6651 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R (R Z4591 u39 39) u103 103),Z7553,(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨Z1750,Z5453,Z1750,Z1750⟩,⟨(R u49 Z2591 49),(R Z5799 u106 106),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3454,(R Z6775 u68 68),Z3454,Z3454⟩⟩,⟨⟨(R u93 Z1083 93),Z4726,(R (R Z7753 u64 64) u128 128),(R u93 Z1083 93)⟩,⟨Z1946,Z5528,Z1946,Z1946⟩,⟨Z2775,(R Z5966 u68 68),Z2775,Z2775⟩,⟨Z3690,(R Z6901 u70 70),Z3690,Z3690⟩⟩,⟨⟨Z1347,Z5265,Z1347,Z1347⟩,⟨(R u12 Z2251 12),(R (R (R Z5625 u39 39) u103 103) u106 106),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2973,Z6270,Z2973,Z2973⟩,⟨Z3880,(R Z7100 u71 71),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4217,(R (R (R Z7157 u64 64) u71 71) u128 128),(R u65 Z30 65)⟩,⟨Z1388,(R (R Z5286 u39 39) u103 103),Z1388,Z1388⟩,⟨(R u45 Z2298 45),Z5658,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3015,Z6434,Z3015,Z3015⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z4478,(R Z7348 u28 28),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1533 93),Z5387,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2507 113),Z5742,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3208 u128 128),(R (R Z6708 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z924,(R (R Z4630 u39 39) u103 103),Z7618,Z924⟩,⟨(R Z1817 u103 103),(R Z5474 u106 106),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2652,(R (R (R Z5821 u39 39) u103 103) u106 106),Z2652,Z2652⟩,⟨Z3512,(R (R Z6830 u28 28) u68 68),Z3512,Z3512⟩⟩,⟨⟨Z1167,Z5213,(R Z7808 u104 104),Z1167⟩,⟨(R Z2056 u8 8),Z5556,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2820,(R Z6018 u68 68),Z2820,Z2820⟩,⟨Z3758,(R (R Z6963 u70 70) u104 104),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4248,Z7202,(R u65 Z70 65)⟩,⟨Z1441,Z5306,Z1441,Z1441⟩,⟨(R u109 Z2321 109),(R (R Z5681 u39 39) u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3042,Z6548,Z3042,Z3042⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4523 u39 39) u103 103),(R (R Z7387 u64 64) u128 128),(R Z561 u76 76)⟩,⟨(R u93 Z1591 93),Z5404,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2525 49),(R (R Z5764 u39 39) u103 103),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3321,(R (R Z6735 u68 68) u71 71),Z3321,Z3321⟩⟩,⟨⟨Z980,(R Z4651 u106 106),(R (R Z7705 u28 28) u104 104),Z980⟩,⟨Z1833,(R Z5491 u106 106),Z1833,Z1833⟩,⟨Z2678,(R Z5839 u106 106),Z2678,Z2678⟩,⟨Z3591,(R Z6851 u68 68),Z3591,Z3591⟩⟩,⟨⟨(R u88 (R u72 Z1244 72) 88),Z5231,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨Z2162,Z5577,Z2162,Z2162⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6080 u70 70),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,⟨Z3800,(R (R (R (R Z7015 u64 64) u70 70) u104 104) u128 128),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4308,(R Z7243 u28 28),(R u65 Z130 65)⟩,⟨(R u29 Z1476 29),(R (R Z5332 u39 39) u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z5709 u39 39) u103 103),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R Z6600 u64 64) u128 128),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R Z4562 u106 106),(R Z7519 u28 28),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5432,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2557 113),Z5786,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3372,(R Z6757 u68 68),Z3372,Z3372⟩⟩,⟨⟨(R u88 Z1022 88),Z4680,(R (R (R Z7729 u28 28) u64 64) u128 128),(R u88 Z1022 88)⟩,⟨(R (R Z1870 u68 68) u104 104),Z5511,(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨Z2749,Z5859,Z2749,Z2749⟩,⟨Z3641,(R (R (R Z6873 u64 64) u68 68) u128 128),Z3641,Z3641⟩⟩,⟨⟨(R Z1329 u28 28),(R (R Z5250 u39 39) u103 103),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2237,(R (R Z5609 u39 39) u103 103),Z2237,Z2237⟩,⟨Z2953,Z6198,Z2953,Z2953⟩,⟨Z3861,(R Z7061 u71 71),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R (R Z322 u8 8) u39 39),Z4364,(R (R Z7277 u64 64) u128 128),(R (R Z322 u8 8) u39 39)⟩,⟨(R u93 Z1497 93),Z5370,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2421 109),(R (R Z5726 u39 39) u103 103),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3104 u128 128),Z6660,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4596 u106 106),(R Z7579 u28 28),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1760 u106 106),(R Z5457 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2605 113),Z5803,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3460,(R Z6797 u68 68),Z3460,Z3460⟩⟩,⟨⟨Z1101,Z5193,(R Z7769 u104 104),Z1101⟩,⟨Z1967,(R (R Z5534 u39 39) u103 103),Z1967,Z1967⟩,⟨Z2780,(R Z5980 u68 68),Z2780,Z2780⟩,⟨Z3707,(R Z6910 u70 70),Z3707,Z3707⟩⟩,⟨⟨Z1351,(R (R Z5269 u39 39) u103 103),Z1351,Z1351⟩,⟨(R u12 Z2255 12),(R (R Z5629 u39 39) u103 103),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2985,(R (R Z6292 u64 64) u128 128),Z2985,Z2985⟩,⟨Z3884,(R (R (R Z7106 u64 64) u71 71) u128 128),Z3884,Z3884⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27156 ok27156)
