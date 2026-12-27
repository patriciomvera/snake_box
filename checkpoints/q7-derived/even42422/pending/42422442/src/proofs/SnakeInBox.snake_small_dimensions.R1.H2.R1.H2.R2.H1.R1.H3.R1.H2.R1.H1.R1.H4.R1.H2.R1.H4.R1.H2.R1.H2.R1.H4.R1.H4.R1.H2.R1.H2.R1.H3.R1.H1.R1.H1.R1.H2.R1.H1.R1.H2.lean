import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s29708 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359055) (lf 57349) (lf 57349)) (node (lf 11745468587) (lf 131955623329876) (lf 11745468587) (lf 11745468587)) (node (lf 128107132035269) (lf 138001863508036) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835670185) (lf 13154222148) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 900812293645844612) (lf 1277980) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 31339638464533) (lf 7379508371979579588652) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309199059) (lf 7231862342004387381256) (lf 16309199059) (lf 16309199059)) (lf 1990771)) (node (node (lf 10256777044238822162438) (lf 138550143057966) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 106115288719529) (lf 882790748243132424) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827019) (lf 7305586271203111387150) (lf 1827019) (lf 1827019)) (lf 140204310192311)) (node (node (lf 1026915284316102788) (lf 136350046027806) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 12953575583) (lf 882790749048438804) (lf 12953575583) (lf 12953575583)) (node (lf 133056612319460) (lf 747687705345048612) (lf 133056612319460) (lf 133056612319460)) (lf 3514795))) (node (node (node (lf 2483134469) (lf 3440993) (lf 2483134469) (lf 2483134469)) (node (lf 95119165653132) (lf 8855220867485170778140) (lf 95119165653132) (lf 95119165653132)) (node (lf 59928820162629) (lf 1130538759688732742) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722466349) (lf 135253218738246) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112711552835723) (lf 2080894) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702322458773) (lf 8855256906177794457646) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443416773) (lf 7674674271766769500168) (lf 16443416773) (lf 16443416773)) (lf 66528305913909)) (node (node (lf 221195) (lf 139650191573046) (lf 221195) (lf 221195)) (node (lf 1564861) (lf 698139315498287116) (lf 1564861) (lf 1564861)) (node (lf 8389369933) (lf 8781478919489890746382) (lf 8389369933) (lf 8389369933)) (lf 16712130805)) (node (node (lf 127004935774343) (lf 109962706092076) (lf 127004935774343) (lf 127004935774343)) (node (lf 11953940565911115726917) (lf 1130531059885998102) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 15369543845) (lf 127554355527716) (lf 15369543845) (lf 15369543845)) (lf 3391773))) (node (node (node (lf 1105927) (lf 3244397) (lf 1105927) (lf 1105927)) (node (lf 855780147877691534) (lf 7379508369780556333096) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5436432455) (lf 1130538761970434152) (lf 5436432455) (lf 5436432455)) (node (lf 140203907735787) (lf 134156391448686) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 95667109314694) (lf 131951999451166) (lf 95667109314694) (lf 95667109314694)) (node (lf 101717107957927) (lf 9372080995515052818484) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967038151) (lf 9076689871766028861448) (lf 14967038151) (lf 14967038151)) (lf 139104664461493)) (node (node (lf 10551960982613777399822) (lf 139651667968076) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362575925) (lf 1098963530625744908) (lf 4362575925) (lf 4362575925)) (node (lf 6510338079) (lf 9002839851673342902292) (lf 6510338079) (lf 6510338079)) (lf 2056435)) (node (node (lf 7046766631) (lf 105565196386356) (lf 7046766631) (lf 7046766631)) (node (lf 56630687899719) (lf 16845668388) (lf 56630687899719) (lf 56630687899719)) (node (lf 15638257831) (lf 134151559610406) (lf 15638257831) (lf 15638257831)) (lf 3211559))) (node (node (node (lf 11208351879) (lf 3187075) (lf 11208351879) (lf 11208351879)) (node (lf 1369129474180087848) (lf 7896125290236420390952) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 53331750395977) (lf 630578721870413832) (lf 53331750395977) (lf 53331750395977)) (lf 7584211053)) (node (node (lf 10182981059645083369476) (lf 105564659515436) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9076653868811560468630) (lf 9372062998708729348180) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711950537) (lf 6789140486433576091660) (lf 16711950537) (lf 16711950537)) (lf 69826975031351)) (node (node (lf 29140078370853) (lf 105563585773596) (lf 29140078370853) (lf 29140078370853)) (node (lf 12684992669) (lf 1130517865209397262) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401457348688) (lf 828744802056470550) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 14093884496544365527102)) (node (node (lf 128104447402149) (lf 116561118134336) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259986953) (lf 882806692436803640) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751488355205353373736) (lf 127555697705016) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3391803)))) (node (node (node (node (lf 1138821) (lf 3342675) (lf 1138821) (lf 1138821)) (node (lf 15772016811) (lf 131955757547606) (lf 15772016811) (lf 15772016811)) (node (lf 15638077641) (lf 1130537660042870852) (lf 15638077641) (lf 15638077641)) (node (lf 9150634525732254580904) (lf 8560226107782356140102) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 9597722763) (lf 1425454) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025198314593337364) (lf 9297969755648862617644) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309182611) (lf 9002749773083725561864) (lf 16309182611) (lf 16309182611)) (lf 16443662515)) (node (node (lf 100615985488007) (lf 109963242962996) (lf 100615985488007) (lf 100615985488007)) (node (lf 136902151184565) (lf 1130517864806744072) (lf 136902151184565) (lf 136902151184565)) (node (lf 2056403) (lf 7305649321597894688782) (lf 2056403) (lf 2056403)) (lf 9372063017957968232630)) (node (node (lf 30239724216359) (lf 100066832859176) (lf 30239724216359) (lf 30239724216359)) (node (lf 17114325175) (lf 1130531059751780372) (lf 17114325175) (lf 17114325175)) (node (lf 7047258181) (lf 8560118002699601379364) (lf 7047258181) (lf 7047258181)) (lf 3227913))) (node (node (node (lf 4630814725) (lf 3162467) (lf 4630814725) (lf 4630814725)) (node (lf 1433647) (lf 7379454321087469649950) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 1130531063778312272) (lf 114912724082885) (lf 114912724082885)) (node (lf 110016382146554406048989228) (lf 1071971067906326608) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 112711552966797) (lf 109961632350236) (lf 112711552966797) (lf 112711552966797)) (node (lf 9002839869819446395028) (lf 9371846805035894243374) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002017000365523092) (lf 7305793433487435923464) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 112434528969722038816768052)) (node (node (lf 1269899) (lf 131954281152576) (lf 1269899) (lf 1269899)) (node (lf 2056381) (lf 1130494775330652172) (lf 2056381) (lf 2056381)) (node (lf 15101305037) (lf 9076689875064563744782) (lf 15101305037) (lf 15101305037)) (lf 16712130745)) (node (node (lf 819750800968704134) (lf 131952938975276) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 11953940565911115702276) (lf 1130538756467507222) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 7986815079) (lf 7674728331454972461094) (lf 7986815079) (lf 7986815079)) (lf 3359007))) (node (node (node (lf 4764803079) (lf 3457393) (lf 4764803079) (lf 4764803079)) (node (lf 1071961176664227982) (lf 7379517376979811090472) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7449698319) (lf 138005084799084) (lf 7449698319) (lf 7449698319)) (lf 140203907735727)) (node (node (lf 1204243) (lf 94569274638376) (lf 1204243) (lf 1204243)) (node (lf 135802505339063) (lf 9298122883533751631926) (lf 135802505339063) (lf 135802505339063)) (node (lf 16577650839) (lf 8781587002582412951560) (lf 16577650839) (lf 16577650839)) (lf 9298276040563618513076)) (node (node (lf 14966579351) (lf 139652204838996) (lf 14966579351) (lf 14966579351)) (node (lf 4094074909) (lf 16845471756) (lf 4094074909) (lf 4094074909)) (node (lf 1040479) (lf 108861583835156) (lf 1040479) (lf 1040479)) (lf 14020088513050675216444)) (node (node (lf 3825541157) (lf 139650057355316) (lf 3825541157) (lf 3825541157)) (node (lf 127008023044231) (lf 1130511269750145062) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577781959) (lf 8560172056890246201400) (lf 16577781959) (lf 16577781959)) (lf 3359023))) (node (node (node (lf 13356032135) (lf 3416479) (lf 13356032135) (lf 13356032135)) (node (lf 1369155863667114024) (lf 9371864816135868874792) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 123709085556937) (lf 639585921125171208) (lf 123709085556937) (lf 123709085556937)) (lf 62129722695761)) (node (node (lf 99516339626117) (lf 136350985551916) (lf 99516339626117) (lf 99516339626117)) (node (lf 66524279136309) (lf 138005084799003) (lf 66524279136309) (lf 66524279136309)) (node (lf 136354475983048) (lf 101164465455116) (lf 136354475983048) (lf 136354475983048)) (lf 136905775538359)) (node (node (lf 10773348927599102173188) (lf 131951865233436) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 4362592311) (lf 1071941932995690510) (lf 4362592311) (lf 4362592311)) (node (lf 1843421) (lf 108861718052886) (lf 1843421) (lf 1843421)) (lf 1148555360443547838)) (node (node (lf 101716168319113) (lf 139650862661696) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729796874249) (lf 1130531062167699512) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835915977) (lf 7674737355146901635140) (lf 136904835915977) (lf 136904835915977)) (lf 3506497)))) (node (node (node (node (lf 1204363) (lf 3490135) (lf 1204363) (lf 1204363)) (node (lf 3020201997) (lf 131956428636256) (lf 3020201997) (lf 3020201997)) (node (lf 8560226109437932765320) (lf 16845930564) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 109412288176133265261412394) (lf 9076734941847163109446) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 13624270987) (lf 1638472) (lf 13624270987) (lf 13624270987)) (node (lf 99517816152213) (lf 7527172396562072010796) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327135043605) (lf 7305658325498614562824) (lf 64327135043605) (lf 64327135043605)) (lf 9224480056519836713138)) (node (node (lf 819742003734659206) (lf 138550545711156) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1116998273120780468) (lf 1071941932593037320) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 9224371956932425629850) (lf 9076536752677232869390) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 2039929)) (node (node (lf 10847144907794660253702) (lf 116559507521576) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1581121) (lf 1130537656821645332) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 8560172045895129923620) (lf 7852564549) (lf 7852564549)) (lf 3244301))) (node (node (node (lf 13221568645) (lf 3178857) (lf 13221568645) (lf 13221568645)) (node (lf 7449468967) (lf 7527046293573482151976) (lf 7449468967) (lf 7449468967)) (node (lf 114912724033677) (lf 1130538760359821392) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826572574767) (lf 134154378182736) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 918828892453707914) (lf 138548935098396) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 31339772698647) (lf 9372026949020989390894) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426780905495) (lf 8781532959386884407304) (lf 65426780905495) (lf 65426780905495)) (lf 139104664576181)) (node (node (lf 10478164998020038606860) (lf 112163608428616) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 2056383) (lf 1130511268005314572) (lf 2056383) (lf 2056383)) (node (lf 16980353237) (lf 114358739402766) (lf 16980353237) (lf 16980353237)) (lf 16712016057)) (node (node (lf 1035927981531652230) (lf 100067235512366) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 117111747289221) (lf 828752501791981604) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927751) (lf 108862791794726) (lf 7449927751) (lf 7449927751)) (lf 3490079))) (node (node (node (lf 2617434119) (lf 3342709) (lf 2617434119) (lf 2617434119)) (node (lf 7583686701) (lf 7822320299542938452008) (lf 7583686701) (lf 7583686701)) (node (lf 12322920488879407054862) (lf 1130538762373087342) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 9372026984762366017710)) (node (node (lf 12013707411) (lf 112161460944936) (lf 12013707411) (lf 12013707411)) (node (lf 100617327796375) (lf 8855401035659521736776) (lf 100617327796375) (lf 100617327796375)) (node (lf 14430150857) (lf 127552476479496) (lf 14430150857) (lf 14430150857)) (lf 9298276040562678857908)) (node (node (lf 12953313437) (lf 138555109113976) (lf 12953313437) (lf 12953313437)) (node (lf 8389107741) (lf 1130494775464869902) (lf 8389107741) (lf 8389107741)) (node (lf 17114603743) (lf 134150351650836) (lf 17114603743) (lf 17114603743)) (lf 139105000128700)) (node (node (lf 57728185999397) (lf 116560447045686) (lf 57728185999397) (lf 57728185999397)) (node (lf 1035945575462789254) (lf 1130531060959739942) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1908841) (lf 8560181064089500958776) (lf 1908841) (lf 1908841)) (lf 3244337))) (node (node (node (lf 9740205152082650513412) (lf 3539325) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12282405043) (lf 9371909852132142661672) (lf 12282405043) (lf 12282405043)) (node (lf 123159329734856) (lf 7674512142180183867400) (lf 123159329734856) (lf 123159329734856)) (lf 13577312605488510992464)) (node (node (lf 810733704834072708) (lf 100067235512366) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35737953542185) (lf 1130481580922486792) (lf 35737953542185) (lf 35737953542185)) (node (lf 680011) (lf 1044912086612508684) (lf 680011) (lf 680011)) (lf 136905775440087)) (node (node (lf 125905692598437) (lf 92369580261406) (lf 125905692598437) (lf 125905692598437)) (node (lf 4228309039) (lf 9529679886) (lf 4228309039) (lf 4228309039)) (node (lf 942187) (lf 127553416003606) (lf 942187) (lf 942187)) (lf 3195139)) (node (node (lf 828755251310133384) (lf 131954818023496) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 110514274869385) (lf 1130538758749208632) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789388489) (lf 108864805060676) (lf 132506789388489) (lf 132506789388489)) (lf 3195205)))) (node (node (node (node (lf 1409359877) (lf 3473755) (lf 1409359877) (lf 1409359877)) (node (lf 95119232770189) (lf 139654083887216) (lf 95119232770189) (lf 95119232770189)) (node (lf 15772262603) (lf 1130531063107223622) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930667) (lf 127556637229126) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 42334217805837) (lf 1835104) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702859493557) (lf 9298113870836938735660) (lf 134702859493557) (lf 134702859493557)) (node (lf 16443416787) (lf 9002758780282980319240) (lf 16443416787) (lf 16443416787)) (lf 68727329415253)) (node (node (lf 963870386419851398) (lf 112162400469046) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 516157) (lf 10402988040) (lf 516157) (lf 516157)) (node (lf 6510321693) (lf 8781397854696597929998) (lf 6510321693) (lf 6510321693)) (lf 66528306077753)) (node (node (lf 96218610196615) (lf 139649252048936) (lf 96218610196615) (lf 96218610196615)) (node (lf 1613893) (lf 1130494776001740822) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 8781541981979301953572) (lf 15638241477) (lf 15638241477)) (lf 3162391))) (node (node (node (lf 11074183301) (lf 3342697) (lf 11074183301) (lf 11074183301)) (node (lf 96218744414351) (lf 6715398561528040243240) (lf 96218744414351) (lf 96218744414351)) (node (lf 936861435992506508) (lf 1071984265065775208) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8523735143) (lf 134155988795496) (lf 8523735143) (lf 8523735143))) (node (node (lf 96217938911371) (lf 100066161770526) (lf 96217938911371) (lf 96217938911371)) (node (lf 93696104730989123407855654) (lf 9150485879449511854132) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12618104422856248573974) (lf 8560181037701221892104) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 139104933028021)) (node (node (lf 8117414155484147122316) (lf 116561923440716) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1400987) (lf 1044920335097200652) (lf 1400987) (lf 1400987)) (node (lf 16980353181) (lf 134149948997646) (lf 16980353181) (lf 16980353181)) (lf 1040507)) (node (node (lf 22542605918217) (lf 136351119769646) (lf 22542605918217) (lf 22542605918217)) (node (lf 1026937276696404100) (lf 1044925283906158628) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 6912794663) (lf 114360350015526) (lf 6912794663) (lf 6912794663)) (lf 3260709))) (node (node (node (lf 10134560903) (lf 3277175) (lf 10134560903) (lf 10134560903)) (node (lf 4362444841) (lf 9150485872852442087464) (lf 4362444841) (lf 4362444841)) (node (lf 7583965261) (lf 16846340214) (lf 7583965261) (lf 7583965261)) (lf 1144045712696983726)) (node (node (lf 7748434236364146507923) (lf 136350717116456) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 9298276015816687157320) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711868617) (lf 130851011411976) (lf 16711868617) (lf 16711868617)) (lf 69827109511223)) (node (node (lf 12886196380) (lf 92369446043676) (lf 12886196380) (lf 12886196380)) (node (lf 16980123837) (lf 1130511268139532302) (lf 16980123837) (lf 16980123837)) (node (lf 17114587295) (lf 91269531746326) (lf 17114587295) (lf 17114587295)) (lf 2089087)) (node (node (lf 7046766601) (lf 138550679928886) (lf 7046766601) (lf 7046766601)) (node (lf 57729259987013) (lf 1098969578946330662) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751488355205487820840) (lf 8560226100085774745656) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3424567))) (node (node (node (lf 110512261111943) (lf 3441023) (lf 110512261111943) (lf 110512261111943)) (node (lf 16308953267) (lf 9372026945722454507560) (lf 16308953267) (lf 16308953267)) (node (lf 1728595) (lf 7305586267904576503816) (lf 1728595) (lf 1728595)) (lf 132507124957392)) (node (node (lf 954862087519248516) (lf 116559910174766) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 11511308765289750364200) (lf 738675560167014408) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1810635) (lf 6051198666989325418510) (lf 1810635) (lf 1810635)) (lf 140204310421687)) (node (node (lf 125906229502117) (lf 105563719991326) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341871) (lf 1130485979774369812) (lf 8523341871) (lf 8523341871)) (node (lf 1990885) (lf 135249997512726) (lf 1990885) (lf 1990885)) (lf 3350935)) (node (node (lf 1044936279962468488) (lf 117661435084876) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15638012103) (lf 936856485035114564) (lf 15638012103) (lf 15638012103)) (node (lf 128108474212521) (lf 9002947964452679057476) (lf 128108474212521) (lf 128108474212521)) (lf 3162439))))) (node (node (node (node (node (lf 90119) (lf 3457359) (lf 90119) (lf 90119)) (node (lf 11611234443) (lf 136353669906516) (lf 11611234443) (lf 11611234443)) (node (lf 15638012101) (lf 1071964473856475204) (lf 15638012101) (lf 15638012101)) (node (lf 9150666052579048063176) (lf 130855037943876) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 109962438189190) (lf 1294366) (lf 109962438189190) (lf 109962438189190)) (node (lf 64325255864357) (lf 7527082324569524437036) (lf 64325255864357) (lf 64325255864357)) (node (lf 14295916691) (lf 7305649318299359805448) (lf 14295916691) (lf 14295916691)) (lf 7986913395)) (node (node (lf 100615985488019) (lf 139649654702126) (lf 100615985488019) (lf 100615985488019)) (node (lf 136902151184567) (lf 1130511267736879112) (lf 136902151184567) (lf 136902151184567)) (node (lf 2056415) (lf 6125057700878335901710) (lf 2056415) (lf 2056415)) (lf 135805189939383)) (node (node (lf 1026919682362613892) (lf 138549069316126) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 17114341567) (lf 1130511268542185492) (lf 17114341567) (lf 17114341567)) (node (lf 1876069) (lf 9002758795676143108132) (lf 1876069) (lf 1876069)) (lf 3547567))) (node (node (node (lf 4630618117) (lf 3490145) (lf 4630618117) (lf 4630618117)) (node (lf 103365704237196) (lf 9150485866255372320796) (lf 103365704237196) (lf 103365704237196)) (node (lf 44535388872717) (lf 13288824902) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792429645) (lf 1044949470007853136) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 95118293049477) (lf 94568469331996) (lf 95118293049477) (lf 95118293049477)) (node (lf 6936804533563976614036) (lf 9150404811357684154414) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14295802005) (lf 8560117987306438590472) (lf 14295802005) (lf 14295802005)) (lf 68727329169461)) (node (node (lf 1286299) (lf 109964048269376) (lf 1286299) (lf 1286299)) (node (lf 1548467) (lf 698140415009931276) (lf 1548467) (lf 1548467)) (node (lf 6241755165) (lf 9002839848374808018958) (lf 6241755165) (lf 6241755165)) (lf 136905775554745)) (node (node (lf 100617059360903) (lf 112161729380396) (lf 100617059360903) (lf 100617059360903)) (node (lf 11953868503918762827780) (lf 137998776500246) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1099005867796758692) (lf 8560118003799113007142) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3440925))) (node (node (node (lf 1006706695) (lf 3309933) (lf 1006706695) (lf 1006706695)) (node (lf 1071961176664260774) (lf 7822230227550390878248) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7449747527) (lf 15570526312) (lf 7449747527) (lf 7449747527)) (node (lf 132507192090799) (lf 135256305746036) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 95668115988618) (lf 136350046027806) (lf 95668115988618) (lf 95668115988618)) (node (lf 101717107957911) (lf 7527136373262611120182) (lf 101717107957911) (lf 101717107957911)) (node (lf 14967038103) (lf 108860778528776) (lf 14967038103) (lf 14967038103)) (lf 139104664330421)) (node (node (lf 86441664369572064459407374) (lf 131955623329876) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362575917) (lf 1107970729880502284) (lf 4362575917) (lf 4362575917)) (node (lf 778327) (lf 7674728321559367811092) (lf 778327) (lf 778327)) (lf 2056427)) (node (node (lf 31338833174537) (lf 131953475846196) (lf 31338833174537) (lf 31338833174537)) (node (lf 5839052807) (lf 828753601303609382) (lf 5839052807) (lf 5839052807)) (node (lf 16577847527) (lf 135251071254566) (lf 16577847527) (lf 16577847527)) (lf 3260711))) (node (node (node (lf 13355835527) (lf 3219847) (lf 13355835527) (lf 13355835527)) (node (lf 11216124835161132335144) (lf 8855355982071061905448) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 62128917192781) (lf 76974940848136) (lf 62128917192781) (lf 62128917192781)) (lf 62129856913489)) (node (node (lf 99516339626131) (lf 112161729380396) (lf 99516339626131) (lf 99516339626131)) (node (lf 1515577) (lf 9372081013107238862932) (lf 1515577) (lf 1515577)) (node (lf 123159665344712) (lf 7305649320498383061004) (lf 123159665344712) (lf 123159665344712)) (lf 113038991888536552793096246)) (node (node (lf 10773132750418941878276) (lf 112160655638556) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 16980091053) (lf 1044920335231418382) (lf 16980091053) (lf 16980091053)) (node (lf 193520556818512) (lf 101165136543766) (lf 193520556818512) (lf 193520556818512)) (lf 115457101795695841518534718)) (node (node (lf 101716168335497) (lf 117660629778496) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729796874309) (lf 1130511270958104632) (lf 57729796874309) (lf 57729796874309)) (node (lf 136905372803303) (lf 12348915768) (lf 136905372803303) (lf 136905372803303)) (lf 3350935)))) (node (node (node (node (lf 1204357) (lf 3424597) (lf 1204357) (lf 1204357)) (node (lf 1053937981860438154) (lf 136353804124246) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14027399305) (lf 1107993270875504708) (lf 14027399305) (lf 14027399305)) (node (lf 9150666052579047833768) (lf 936857581392625734) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 11476770955) (lf 1474612) (lf 11476770955) (lf 11476770955)) (node (lf 101716973740197) (lf 9371756731943835041836) (lf 101716973740197) (lf 101716973740197)) (node (lf 1089988771796639890) (lf 90169080578056) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 16577880275)) (node (node (lf 118208171532423) (lf 116560312827956) (lf 118208171532423) (lf 118208171532423)) (node (lf 136901614280873) (lf 1044920334828765192) (lf 136901614280873) (lf 136901614280873)) (node (lf 1728667) (lf 8560027918612425900046) (lf 1728667) (lf 1728667)) (lf 9150697582724241866934)) (node (node (lf 30239724199943) (lf 105564391079976) (lf 30239724199943) (lf 30239724199943)) (node (lf 12819226783) (lf 137998642282516) (lf 12819226783) (lf 12819226783)) (node (lf 7047258149) (lf 828752498637864996) (lf 7047258149) (lf 7047258149)) (lf 3260681))) (node (node (node (lf 9463472261) (lf 3195235) (lf 9463472261) (lf 9463472261)) (node (lf 3154468903) (lf 9371909846634584522782) (lf 3154468903) (lf 3154468903)) (node (lf 114912724082829) (lf 138002668814416) (lf 114912724082829) (lf 114912724082829)) (node (lf 1957999) (lf 1098992666073202768) (lf 1957999) (lf 1957999))) (node (node (lf 774704907278172292) (lf 116558702215196) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9002857884217955877012) (lf 8855355985369596788782) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 7674728314962298044424) (lf 1761367) (lf 1761367)) (lf 139104933028083)) (node (node (lf 1286173) (lf 136352327729216) (lf 1286173) (lf 1286173)) (node (lf 1564851) (lf 828747552983023628) (lf 1564851) (lf 1564851)) (node (lf 16980386013) (lf 108861181181966) (lf 16980386013) (lf 16980386013)) (lf 16712114409)) (node (node (lf 1035927981531660455) (lf 136350985551916) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 117111747322053) (lf 10403102742) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274567) (lf 107763280150566) (lf 7047274567) (lf 7047274567)) (lf 3408159))) (node (node (node (lf 1543626759) (lf 3482023) (lf 1543626759) (lf 1543626759)) (node (lf 8781505959233624260750) (lf 7896026211044618059816) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7449665551) (lf 1269868) (lf 7449665551) (lf 7449665551)) (lf 140203773485231)) (node (node (lf 1543675923) (lf 95668786282536) (lf 1543675923) (lf 1543675923)) (node (lf 101717107859607) (lf 9150666030031676768320) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116066455) (lf 9002947931467330224136) (lf 135804116066455) (lf 135804116066455)) (lf 9298276040563618382004)) (node (node (lf 12819095695) (lf 136355548954736) (lf 12819095695) (lf 12819095695)) (node (lf 8389107765) (lf 1130485979371716622) (lf 8389107765) (lf 8389107765)) (node (lf 778271) (lf 936830093601931284) (lf 778271) (lf 778271)) (lf 14020088513050138345532)) (node (node (lf 2751766537) (lf 105565330604086) (lf 2751766537) (lf 2751766537)) (node (lf 126458200129735) (lf 1130512369261789222) (lf 126458200129735) (lf 126458200129735)) (node (lf 16577781927) (lf 9076680890955053170744) (lf 16577781927) (lf 16577781927)) (lf 3457327))) (node (node (node (lf 7305658333200028598407) (lf 3441021) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3691421747) (lf 8855392010868080934952) (lf 3691421747) (lf 3691421747)) (node (lf 132505178579145) (lf 9076437670186895654920) (lf 132505178579145) (lf 132505178579145)) (lf 7584194665)) (node (node (lf 117108525670533) (lf 138550008840236) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737953558569) (lf 2056219) (lf 35737953558569) (lf 35737953558569)) (node (lf 136354475966664) (lf 891789699281633292) (lf 136354475966664) (lf 136354475966664)) (lf 140204444672231)) (node (node (lf 10773348927599370608644) (lf 136349911810076) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 4362592303) (lf 1130534357884059662) (lf 4362592303) (lf 4362592303)) (node (lf 1843409) (lf 936831193113559062) (lf 1843409) (lf 1843409)) (lf 1148555359906676926)) (node (node (lf 128105521160357) (lf 112163608428616) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912455614661) (lf 138001058201656) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835915945) (lf 8560181070686570725444) (lf 136904835915945) (lf 136904835915945)) (lf 3522881)))) (node (node (node (node (lf 80273610948740) (lf 3359067) (lf 80273610948740) (lf 80273610948740)) (node (lf 7315234853) (lf 138553498501216) (lf 7315234853) (lf 7315234853)) (node (lf 1663051) (lf 936857584546742342) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 114362497499206) (lf 16040943819) (lf 16040943819))) (node (node (lf 7453250302387237781643) (lf 1671244) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702322573477) (lf 7822338316140471222316) (lf 134702322573477) (lf 134702322573477)) (node (lf 12544308438262509879364) (lf 7674593206973476683784) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 2007157)) (node (node (lf 963857191810515078) (lf 139650057355316) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1116994424628740264) (lf 1130534357481406472) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 6510321749) (lf 90169483231246) (lf 6510321749) (lf 6510321749)) (lf 66528440393833)) (node (node (lf 10847144912192706764806) (lf 131952670539816) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1441187619047702584) (lf 1130538756333289492) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852564517) (lf 107763145932836) (lf 7852564517) (lf 7852564517)) (lf 3195157))) (node (node (node (lf 10000375941) (lf 3211625) (lf 10000375941) (lf 10000375941)) (node (lf 7449468943) (lf 8855211866882985787432) (lf 7449468943) (lf 7449468943)) (node (lf 121509793800333) (lf 13959913552) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584210991) (lf 135253889826896) (lf 7584210991) (lf 7584210991))) (node (node (lf 918828892453707908) (lf 139648446742556) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 65424767508519) (lf 7822239241346715402292) (lf 65424767508519) (lf 65424767508519)) (node (lf 12618104422856248672326) (lf 9002893888271801679880) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 134706483601589)) (node (node (lf 10537312397) (lf 131954818023496) (lf 10537312397) (lf 10537312397)) (node (lf 1466539) (lf 891797947766325260) (lf 1466539) (lf 1466539)) (node (lf 14832803997) (lf 127552879132686) (lf 14832803997) (lf 14832803997)) (lf 1121531563521933496)) (node (node (lf 1384489) (lf 112161863598126) (lf 1384489) (lf 1384489)) (node (lf 1026937276964864197) (lf 882795697320525860) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 7449927719) (lf 8560226090190170095654) (lf 7449927719) (lf 7449927719)) (lf 3178789))) (node (node (node (lf 4764917767) (lf 3162487) (lf 4764917767) (lf 4764917767)) (node (lf 4362461225) (lf 7896107275837910876200) (lf 4362461225) (lf 4362461225)) (node (lf 1712209) (lf 16846274670) (lf 1712209) (lf 1712209)) (lf 1080995317913796782)) (node (node (lf 12013723795) (lf 116559507521576) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418967) (lf 9150593976835685220424) (lf 135801968418967) (lf 135801968418967)) (node (lf 16711868629) (lf 1071931485487726600) (lf 16711868629) (lf 16711868629)) (lf 2023543)) (node (node (lf 15100797085) (lf 139654620758136) (lf 15100797085) (lf 15100797085)) (node (lf 12953559221) (lf 828747553117241358) (lf 12953559221) (lf 12953559221)) (node (lf 15101321375) (lf 90170020102166) (lf 15101321375) (lf 15101321375)) (lf 1139548161054572732)) (node (node (lf 57727112224777) (lf 117659958689846) (lf 57727112224777) (lf 57727112224777)) (node (lf 126458200121478) (lf 137999850242086) (lf 126458200121478) (lf 126458200121478)) (node (lf 66528037642313) (lf 8781541992974418231352) (lf 66528037642313) (lf 66528037642313)) (lf 3195187))) (node (node (node (lf 9740205152082650513412) (lf 3359103) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12148170899) (lf 9150593959243499175976) (lf 12148170899) (lf 12148170899)) (node (lf 131956429430988) (lf 81372987424776) (lf 131956429430988) (lf 131956429430988)) (lf 132507192074449)) (node (node (lf 954848892909928580) (lf 105564793733166) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524816023605) (lf 698139315229851656) (lf 66524816023605) (lf 66524816023605)) (node (lf 104576584825608356753915930) (lf 127552744914956) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 136905775440055)) (node (node (lf 99517145063557) (lf 94568603549726) (lf 99517145063557) (lf 99517145063557)) (node (lf 4228309023) (lf 10403037198) (lf 4228309023) (lf 4228309023)) (node (lf 1594336947366314084) (lf 10067214358) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3219847)) (node (node (lf 1044936279962468516) (lf 136352864600136) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14027399367) (lf 16845832248) (lf 14027399367) (lf 14027399367)) (node (lf 132506789388457) (lf 8560226106682844512324) (lf 132506789388457) (lf 132506789388457)) (lf 3227973)))) (node (node (node (node (lf 2483101701) (lf 3318163) (lf 2483101701) (lf 2483101701)) (node (lf 103915460010125) (lf 139654620758136) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980235) (lf 138001997725766) (lf 13758980235) (lf 13758980235)) (node (lf 68726792478797) (lf 13288439878) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9887797121270128132100) (lf 1966192) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 101716973625493) (lf 9150666019036560490540) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916693) (lf 91268592222216) (lf 14295916693) (lf 14295916693)) (lf 68727329415221)) (node (node (lf 237595) (lf 116560447045686) (lf 237595) (lf 237595)) (node (lf 516147) (lf 16845438984) (lf 516147) (lf 516147)) (node (lf 6241820749) (lf 91268994875406) (lf 6241820749) (lf 6241820749)) (lf 1693419988264583224)) (node (node (lf 127005338443943) (lf 95669054717996) (lf 127005338443943) (lf 127005338443943)) (node (lf 46734412161093) (lf 1130504671606538262) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241445) (lf 108862657576996) (lf 15638241445) (lf 15638241445)) (lf 3211543))) (node (node (node (lf 13221666949) (lf 3391851) (lf 13221666949) (lf 13221666949)) (node (lf 131403384971431) (lf 7379481348182792060968) (lf 131403384971431) (lf 131403384971431)) (node (lf 990906280989769868) (lf 1130534363923857512) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 69826438291503) (lf 135255500439656) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 96217938911367) (lf 105563719991326) (lf 96217938911367) (lf 96217938911367)) (node (lf 93696104730989123407855638) (lf 8855355988668131672116) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430134471) (lf 891787500258377736) (lf 14430134471) (lf 14430134471)) (lf 136905641205973)) (node (node (lf 1302559) (lf 131955086458956) (lf 1302559) (lf 1302559)) (node (lf 2056363) (lf 85221547278348) (lf 2056363) (lf 2056363)) (node (lf 6510338135) (lf 82473304375316) (lf 6510338135) (lf 6510338135)) (lf 1007723)) (node (node (lf 57727112241189) (lf 138550143057966) (lf 57727112241189) (lf 57727112241189)) (node (lf 1026937276964839556) (lf 90170356236324) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16040927463) (lf 1044926380263669798) (lf 16040927463) (lf 16040927463)) (lf 3309861))) (node (node (node (lf 11208302727) (lf 3342711) (lf 11208302727) (lf 11208302727)) (node (lf 7583670313) (lf 9298059825442386935848) (lf 7583670313) (lf 7583670313)) (node (lf 6510223433) (lf 6051162634893771505672) (lf 6510223433) (lf 6510223433)) (lf 1974385)) (node (node (lf 1220629) (lf 138549740404776) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 9372062992111659581512) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101239497) (lf 134149546344456) (lf 15101239497) (lf 15101239497)) (lf 66528440148023)) (node (node (lf 15033680028) (lf 94568469331996) (lf 15033680028) (lf 15033680028)) (node (lf 12685058221) (lf 891797947900542990) (lf 12685058221) (lf 12685058221)) (node (lf 1843297) (lf 7231952421693516349462) (lf 1843297) (lf 1843297)) (lf 14093884496544902529118)) (node (node (lf 57728185999369) (lf 139650191573046) (lf 57728185999369) (lf 57728185999369)) (node (lf 40136939708425) (lf 1130537658029604902) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807456308923179341512744) (lf 8781587028970692018232) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3178809))) (node (node (node (lf 92368171745412) (lf 3473791) (lf 92368171745412) (lf 92368171745412)) (node (lf 16308920467) (lf 6641611587432091074604) (lf 16308920467) (lf 16308920467)) (node (lf 5839167571) (lf 7674521149379438624776) (lf 5839167571) (lf 5839167571)) (lf 16175186128)) (node (node (lf 1237015) (lf 123156980039726) (lf 1237015) (lf 1237015)) (node (lf 106115288719541) (lf 747682759421771784) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056413) (lf 81373390077966) (lf 2056413) (lf 2056413)) (lf 135805995245751)) (node (node (lf 125906229436549) (lf 112160789856286) (lf 125906229436549) (lf 125906229436549)) (node (lf 8523341855) (lf 747682760227078164) (lf 8523341855) (lf 8523341855)) (node (lf 1925351) (lf 6789149506826970382372) (lf 1925351) (lf 1925351)) (lf 3416479)) (node (node (lf 1044936279962452104) (lf 131955086458956) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 13490512009) (lf 1130517868833275972) (lf 13490512009) (lf 13490512009)) (node (lf 136905372803273) (lf 9076734940747651481668) (lf 136905372803273) (lf 136905372803273)) (lf 3211591))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3244369) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 15772000427) (lf 138552693194836) (lf 15772000427) (lf 15772000427)) (node (lf 13490495625) (lf 1130534361507938372) (lf 13490495625) (lf 13490495625)) (node (lf 9150666052579048063144) (lf 134153572876356) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 109962438189188) (lf 1376296) (lf 109962438189188) (lf 109962438189188)) (node (lf 64325255864341) (lf 7896017206044386557996) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309215443) (lf 8560027915313891016712) (lf 16309215443) (lf 16309215443)) (lf 16577896691)) (node (node (lf 118208171532435) (lf 100067638165556) (lf 118208171532435) (lf 118208171532435)) (node (lf 136901614297257) (lf 891797947497889800) (lf 136901614297257) (lf 136901614297257)) (node (lf 1826971) (lf 6789140487533087719438) (lf 1826971) (lf 1826971)) (lf 9372063017957968363734)) (node (node (lf 1026919682631049348) (lf 139648580960286) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12819292335) (lf 1130512368053829652) (lf 12819292335) (lf 12819292335)) (node (lf 7315726437) (lf 91270471270436) (lf 7315726437) (lf 7315726437)) (lf 3178761))) (node (node (node (lf 2483200005) (lf 3514795) (lf 2483200005) (lf 2483200005)) (node (lf 846771849111306380) (lf 8855392004271011168284) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928820162573) (lf 16845946950) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792233005) (lf 8781695128555888640080) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112710479093893) (lf 98966515908636) (lf 112710479093893) (lf 112710479093893)) (node (lf 9002857885867424759972) (lf 9371765740242601426990) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443416725) (lf 9076626821371245559816) (lf 16443416725) (lf 16443416725)) (lf 112434676557187077582389332)) (node (node (lf 1302683) (lf 112163071557696) (lf 1302683) (lf 1302683)) (node (lf 1548459) (lf 738675560435449868) (lf 1548459) (lf 1548459)) (node (lf 8389369885) (lf 101164599672846) (lf 8389369885) (lf 8389369885)) (lf 16712130793)) (node (node (lf 127005875364007) (lf 116559775957036) (lf 127005875364007) (lf 127005875364007)) (node (lf 11953940561512800755716) (lf 1130534358420930582) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1892455) (lf 101166210285606) (lf 1892455) (lf 1892455)) (lf 3490077))) (node (node (node (lf 1543577607) (lf 3162479) (lf 1543577607) (lf 1543577607)) (node (lf 1071952929991475342) (lf 9150395800859894513704) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5436399631) (lf 16846225512) (lf 5436399631) (lf 5436399631)) (lf 140203907735783)) (node (node (lf 95668115988614) (lf 138549069316126) (lf 95668115988614) (lf 95668115988614)) (node (lf 135802102669491) (lf 9298023804341949300790) (lf 135802102669491) (lf 135802102669491)) (node (lf 16577650887) (lf 8560226073697495678984) (lf 16577650887) (lf 16577650887)) (lf 134705544077493)) (node (node (lf 10671546511) (lf 136353669906516) (lf 10671546511) (lf 10671546511)) (node (lf 4362575901) (lf 1130538755796418572) (lf 4362575901) (lf 4362575901)) (node (lf 8523604055) (lf 107762072190996) (lf 8523604055) (lf 8523604055)) (lf 2072701)) (node (node (lf 57728185999399) (lf 136351522422836) (lf 57728185999399) (lf 57728185999399)) (node (lf 12027736550504451858438) (lf 1130504672680280102) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16040911047) (lf 7305793459875714990136) (lf 16040911047) (lf 16040911047)) (lf 3309863))) (node (node (node (lf 11208417415) (lf 3375485) (lf 11208417415) (lf 11208417415)) (node (lf 1369155862459154472) (lf 9150503887250951602216) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 62128917192777) (lf 6051171642093026263048) (lf 62128917192777) (lf 62128917192777)) (lf 7584211049)) (node (node (lf 117108525670547) (lf 123156845821996) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737953558581) (lf 9298276037806919712880) (lf 35737953558581) (lf 35737953558581)) (node (lf 136354475983060) (lf 7674674273965792755724) (lf 136354475983060) (lf 136354475983060)) (lf 140204444672243)) (node (node (lf 10773348927599370633253) (lf 117658213859356) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 16980091037) (lf 1130531059349127182) (lf 16980091037) (lf 16980091037)) (node (lf 193520556802128) (lf 7674728322658879438870) (lf 193520556802128) (lf 193520556802128)) (lf 1148555360443678942)) (node (node (lf 128105521160359) (lf 136352327729216) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535120437257) (lf 1130512370469748792) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789404873) (lf 134152767569976) (lf 132506789404873) (lf 132506789404873)) (lf 3375425)))) (node (node (node (node (lf 1138823) (lf 3539285) (lf 1138823) (lf 1138823)) (node (lf 1417261) (lf 138552827412566) (lf 1417261) (lf 1417261)) (node (lf 128107132035209) (lf 1130538759554515012) (lf 128107132035209) (lf 128107132035209)) (node (lf 9150666052578913616040) (lf 8781587036667273412678) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 13624254603) (lf 1490998) (lf 13624254603) (lf 13624254603)) (node (lf 101716973740181) (lf 7084369473998944649260) (lf 101716973740181) (lf 101716973740181)) (node (lf 1744981) (lf 6789149491433807593480) (lf 1744981) (lf 1744981)) (lf 16577880243)) (node (node (lf 118209782210711) (lf 131953475846196) (lf 118209782210711) (lf 118209782210711)) (node (lf 136902151184553) (lf 1130531058946473992) (lf 136902151184553) (lf 136902151184553)) (node (lf 2056395) (lf 8781388847497343172622) (lf 2056395) (lf 2056395)) (lf 9372063017957162926262)) (node (node (lf 10846928735012546469894) (lf 109962437656616) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 17114325167) (lf 1130534358286712852) (lf 17114325167) (lf 17114325167)) (node (lf 7315693637) (lf 101166076067876) (lf 7315693637) (lf 7315693637)) (lf 3293449))) (node (node (node (lf 10000343173) (lf 3309923) (lf 10000343173) (lf 10000343173)) (node (lf 4228243495) (lf 6420241649148895789096) (lf 4228243495) (lf 4228243495)) (node (lf 112713566560397) (lf 1130534362313244752) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574827) (lf 13959528528) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 918820095354028164) (lf 131951865233436) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 9002857885867424645268) (lf 9150666020136072118318) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426781003799) (lf 8560172030501967134728) (lf 65426781003799) (lf 65426781003799)) (lf 136905641320661)) (node (node (lf 10478164980977407000588) (lf 138551351017536) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564843) (lf 1130504670935449612) (lf 1564843) (lf 1564843)) (node (lf 15101304989) (lf 936826795067047950) (lf 15101304989) (lf 15101304989)) (lf 136905641238713)) (node (node (lf 1035923583082487942) (lf 138550008840236) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 125907840344261) (lf 16845553686) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047274535) (lf 7674737338654227218470) (lf 7047274535) (lf 7047274535)) (lf 3440927))) (node (node (node (lf 2617368583) (lf 3178869) (lf 2617368583) (lf 2617368583)) (node (lf 3154485289) (lf 9150404808059149271080) (lf 3154485289) (lf 3154485289)) (node (lf 12322920488879407054918) (lf 2056300) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 140203773452463)) (node (node (lf 5570207763) (lf 100066832859176) (lf 5570207763) (lf 5570207763)) (node (lf 135802102669479) (lf 9372081002112122585152) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798001593970114710) (lf 114358336749576) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9150688575524852891828)) (node (node (lf 122606218043535) (lf 138554572243056) (lf 122606218043535) (lf 122606218043535)) (node (lf 4094009373) (lf 738675560569667598) (lf 4094009373) (lf 4094009373)) (node (lf 8523603999) (lf 114359142055956) (lf 8523603999) (lf 8523603999)) (lf 114852565098911132447113276)) (node (node (lf 7046766629) (lf 109963377180726) (lf 7046766629) (lf 7046766629)) (node (lf 117661167575174) (lf 1130517866820010022) (lf 117661167575174) (lf 117661167575174)) (node (lf 15503777959) (lf 107764488110136) (lf 15503777959) (lf 15503777959)) (lf 3178801))) (node (node (node (lf 1188972292462395396) (lf 3473789) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 3691405331) (lf 9298113868637915480104) (lf 3691405331) (lf 3691405331)) (node (lf 132506252353741) (lf 78074452492296) (lf 132506252353741) (lf 132506252353741)) (lf 7584194641)) (node (node (lf 117110136348821) (lf 139649520484396) (lf 117110136348821) (lf 117110136348821)) (node (lf 66524816023607) (lf 698134917183275016) (lf 66524816023607) (lf 66524816023607)) (node (lf 778333) (lf 936825695555420172) (lf 778333) (lf 778333)) (lf 140204444672215)) (node (node (lf 99517413531813) (lf 138548935098396) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362592287) (lf 1130537656418992142) (lf 4362592287) (lf 4362592287)) (node (lf 843877) (lf 114359276273686) (lf 843877) (lf 843877)) (lf 9408965512754617893054)) (node (node (lf 128104447385737) (lf 116561655005256) (lf 128104447385737) (lf 128104447385737)) (node (lf 13490512069) (lf 1130534360702631992) (lf 13490512069) (lf 13490512069)) (node (lf 128108608430249) (lf 9002902928456405270596) (lf 128108608430249) (lf 128108608430249)) (lf 3547567)))) (node (node (node (node (lf 1089541) (lf 3391835) (lf 1089541) (lf 1089541)) (node (lf 7315234829) (lf 136355548954736) (lf 7315234829) (lf 7315234829)) (node (lf 630859) (lf 1130517868967493702) (lf 630859) (lf 630859)) (node (lf 16040943787) (lf 1044943972449714246) (lf 16040943787) (lf 16040943787))) (node (node (lf 1155085) (lf 1736788) (lf 1155085) (lf 1155085)) (node (lf 103916265447589) (lf 9298077842039919706156) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544308438262509879316) (lf 8560036922513145774088) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 68727597867123)) (node (node (lf 963870386419851410) (lf 105565330604086) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1116998273120780456) (lf 1130537656016338952) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 6510321741) (lf 7305658328797149446158) (lf 6510321741) (lf 6510321741)) (lf 66528440393785)) (node (node (lf 10847144912193109417990) (lf 136350717116456) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12953575609) (lf 16845537300) (lf 12953575609) (lf 12953575609)) (node (lf 6778560549) (lf 8560181053094384680996) (lf 6778560549) (lf 6778560549)) (lf 3277077))) (node (node (node (lf 11074117765) (lf 3228009) (lf 11074117765) (lf 11074117765)) (node (lf 61026049777679) (lf 9297933724652820332584) (lf 61026049777679) (lf 61026049777679)) (node (lf 990906280989769924) (lf 16846028880) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 8523735147) (lf 15570141288) (lf 8523735147) (lf 8523735147))) (node (node (lf 1171471) (lf 95668115193886) (lf 1171471) (lf 1171471)) (node (lf 65424767508503) (lf 7896026217641687826484) (lf 65424767508503) (lf 65424767508503)) (node (lf 12618104422856248672278) (lf 107761266884616) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 139104933028069)) (node (node (lf 14832345237) (lf 136352864600136) (lf 14832345237) (lf 14832345237)) (node (lf 1466523) (lf 1130512367516958732) (lf 1466523) (lf 1466523)) (node (lf 16980353229) (lf 9530343438) (lf 16980353229) (lf 16980353229)) (lf 2056315)) (node (node (lf 2751782949) (lf 117659421818926) (lf 2751782949) (lf 2751782949)) (node (lf 954875284611965060) (lf 891802896575283236) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7986798663) (lf 936839989206581286) (lf 7986798663) (lf 7986798663)) (lf 3195173))) (node (node (node (lf 4765048839) (lf 3211639) (lf 4765048839) (lf 4765048839)) (node (lf 7583686697) (lf 8265042157312772997160) (lf 7583686697) (lf 7583686697)) (node (lf 5436448841) (lf 1130538762775740532) (lf 5436448841) (lf 5436448841)) (lf 1144046262788374702)) (node (node (lf 14161207443) (lf 123156577386536) (lf 14161207443) (lf 14161207443)) (node (lf 135801968320663) (lf 9150666034429723279432) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101255881) (lf 1098953083654602760) (lf 15101255881) (lf 15101255881)) (lf 69827109511283)) (node (node (lf 15101075615) (lf 139654889193596) (lf 15101075615) (lf 15101075615)) (node (lf 12953559213) (lf 1130504671069667342) (lf 12953559213) (lf 12953559213)) (node (lf 17114587351) (lf 7305658333195195957270) (lf 17114587351) (lf 17114587351)) (lf 139104999932092)) (node (node (lf 3825541129) (lf 131953610063926) (lf 3825541129) (lf 3825541129)) (node (lf 1646665) (lf 1071947981182058534) (lf 1646665) (lf 1646665)) (node (lf 66528037642281) (lf 9076689898154307928120) (lf 66528037642281) (lf 66528037642281)) (lf 3424565))) (node (node (node (lf 1188989886728839174) (lf 3383707) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 16308936883) (lf 9150666016837537234984) (lf 16308936883) (lf 16308936883)) (node (lf 131956429430984) (lf 6124994647185017716744) (lf 131956429430984) (lf 131956429430984)) (lf 132507124957392)) (node (node (lf 954862087519248530) (lf 109962840309806) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 66524279119913) (lf 1130484879457419272) (lf 66524279119913) (lf 66524279119913)) (node (lf 1827037) (lf 9396125708) (lf 1827037) (lf 1827037)) (lf 136905775308983)) (node (node (lf 125906229469349) (lf 98966650126366) (lf 125906229469349) (lf 125906229469349)) (node (lf 8523341879) (lf 9530466318) (lf 8523341879) (lf 8523341879)) (node (lf 1892581) (lf 130851950936086) (lf 1892581) (lf 1892581)) (lf 3260675)) (node (node (lf 1044928033423917192) (lf 138551887888456) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128107132035271) (lf 891820488761327684) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835899593) (lf 936856481880997956) (lf 136904835899593) (lf 136904835899593)) (lf 3293509)))) (node (node (node (node (lf 4630585349) (lf 3375457) (lf 4630585349) (lf 4630585349)) (node (lf 846771849111306380) (lf 139654889193596) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128656552321162) (lf 1130534361642156102) (lf 128656552321162) (lf 128656552321162)) (node (lf 68727060930637) (lf 130855172161606) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 95118293049483) (lf 2031736) (lf 95118293049483) (lf 95118293049483)) (node (lf 134702591025317) (lf 7084369475098456277038) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443482325) (lf 7231952413996934955016) (lf 16443482325) (lf 16443482325)) (lf 68727597867093)) (node (node (lf 253979) (lf 131953610063926) (lf 253979) (lf 253979)) (node (lf 417835) (lf 698136016963354636) (lf 417835) (lf 417835)) (node (lf 8389369941) (lf 7305739393590442262542) (lf 8389369941) (lf 8389369941)) (lf 1693419988264484920)) (node (node (lf 100616656707719) (lf 100067101294636) (lf 100616656707719) (lf 100616656707719)) (node (lf 55531042086981) (lf 1130511268676403222) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443547845) (lf 114360215797796) (lf 16443547845) (lf 16443547845)) (lf 3277079))) (node (node (node (lf 13221798021) (lf 3457387) (lf 13221798021) (lf 13221798021)) (node (lf 131403384971407) (lf 6715425583125804515368) (lf 131403384971407) (lf 131403384971407)) (node (lf 990904631520952460) (lf 1099005862830047336) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8523735087) (lf 15972810860) (lf 8523735087) (lf 8523735087))) (node (node (lf 783713206178758790) (lf 112160789856286) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93696104703966975552176150) (lf 9150539922645040398388) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16577650899) (lf 8781541966586139164680) (lf 16577650899) (lf 16577650899)) (lf 136905641205941)) (node (node (lf 10551960965571011592206) (lf 136353133035596) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 2056347) (lf 1071941932861472780) (lf 2056347) (lf 2056347)) (node (lf 794719) (lf 90169885884436) (lf 794719) (lf 794719)) (lf 2072827)) (node (node (lf 3825541159) (lf 139649654702126) (lf 3825541159) (lf 3825541159)) (node (lf 1630279) (lf 1071946881670430756) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 127554489745446) (lf 16577798375) (lf 16577798375)) (lf 3326245))) (node (node (node (lf 13355786375) (lf 3424633) (lf 13355786375) (lf 13355786375)) (node (lf 7583834157) (lf 9371846801737359360040) (lf 7583834157) (lf 7583834157)) (node (lf 7583965257) (lf 7231754255613330292744) (lf 7583965257) (lf 7583965257)) (lf 62129856946281)) (node (node (lf 29139004465157) (lf 139649252048936) (lf 29139004465157) (lf 29139004465157)) (node (lf 9076626847213796245654) (lf 9298239989218691383372) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711950549) (lf 135249057988616) (lf 16711950549) (lf 16711950549)) (lf 69826975260759)) (node (node (lf 15033958558) (lf 95667980976156) (lf 15033958558) (lf 15033958558)) (node (lf 12685058205) (lf 1130512367651176462) (lf 12685058205) (lf 12685058205)) (node (lf 1585320401457348688) (lf 7305739397988488773654) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 14093884496544902529086)) (node (node (lf 101716168335525) (lf 109964048269376) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729796874311) (lf 1130538757541249062) (lf 57729796874311) (lf 57729796874311)) (node (lf 108807751456828358694338600) (lf 9076734934150581715000) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3211577))) (node (node (node (lf 109960357789828) (lf 3506559) (lf 109960357789828) (lf 109960357789828)) (node (lf 1089971177462849682) (lf 7527055302971760164908) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 12470512451469814947858) (lf 675614718144200712) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 132507124957392)) (node (node (lf 47830836371475) (lf 131953073193006) (lf 47830836371475) (lf 47830836371475)) (node (lf 101717107974313) (lf 1130494775062216712) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810587) (lf 6051207674188580175886) (lf 1810587) (lf 1810587)) (lf 140204310323415)) (node (node (lf 810742502202318980) (lf 116558836432926) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 12953575607) (lf 1130494775867523092) (lf 12953575607) (lf 12953575607)) (node (lf 1990887) (lf 7305658340891777351716) (lf 1990887) (lf 1990887)) (lf 3449251)) (node (node (lf 1400875) (lf 138552156323916) (lf 1400875) (lf 1400875)) (node (lf 128106595147913) (lf 1044942876092203076) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803241) (lf 114362363281476) (lf 136905372803241) (lf 136905372803241)) (lf 3293511))))) (node (node (node (node (node (lf 1106053) (lf 3293521) (lf 1106053) (lf 1106053)) (node (lf 11745452171) (lf 139652204838996) (lf 11745452171) (lf 11745452171)) (node (lf 128106595131529) (lf 1098986071620747332) (lf 128106595131529) (lf 128106595131529)) (node (lf 8855486620552901755048) (lf 135253084520516) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1006739467) (lf 1409068) (lf 1006739467) (lf 1006739467)) (node (lf 64324987297813) (lf 8855247897879028072492) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134419) (lf 738665112927502344) (lf 14430134419) (lf 14430134419)) (lf 16443662547)) (node (node (lf 118209782145171) (lf 105565196386356) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115288703145) (lf 1130512367248523272) (lf 106115288703145) (lf 106115288703145)) (node (lf 1728715) (lf 7231862345302922264590) (lf 1728715) (lf 1728715)) (lf 9372063017957968363702)) (node (node (lf 1368103) (lf 98967321215016) (lf 1368103) (lf 1368103)) (node (lf 12819292319) (lf 1044920335634071572) (lf 12819292319) (lf 12819292319)) (node (lf 7852597349) (lf 7231952429390097743908) (lf 7852597349) (lf 7852597349)) (lf 3211529))) (node (node (node (lf 4630683653) (lf 3539297) (lf 4630683653) (lf 4630683653)) (node (lf 103365704188044) (lf 9298113862040845713436) (lf 103365704188044) (lf 103365704188044)) (node (lf 59928551661581) (lf 1044949473161969744) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016824881924623630630988) (lf 127557308317776) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 112711552835717) (lf 100066027552796) (lf 112711552835717) (lf 112711552835717)) (node (lf 9002857885867424759956) (lf 8855337970971087274030) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704470204565) (lf 101164197019656) (lf 134704470204565) (lf 134704470204565)) (lf 112434676557187077582389300)) (node (node (lf 1269907) (lf 116561118134336) (lf 1269907) (lf 1269907)) (node (lf 1548443) (lf 747682759690207244) (lf 1548443) (lf 1548443)) (node (lf 15101305045) (lf 107761669537806) (lf 15101305045) (lf 15101305045)) (lf 136905775456441)) (node (node (lf 127005875298439) (lf 117659287601196) (lf 127005875298439) (lf 127005875298439)) (node (lf 11953940565910847266820) (lf 1130537656955863062) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 7449944167) (lf 7305793449980110340134) (lf 7449944167) (lf 7449944167)) (lf 3522845))) (node (node (node (lf 2617319431) (lf 3285391) (lf 2617319431) (lf 2617319431)) (node (lf 1071961176664260750) (lf 9297969753449839362088) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7449747471) (lf 138004682096748) (lf 7449747471) (lf 7449747471)) (lf 132507192058031)) (node (node (lf 783713206178758790) (lf 139648580960286) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 105015777091751) (lf 7896107283534492270646) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430036119) (lf 936823496532164616) (lf 14430036119) (lf 14430036119)) (lf 9298276040563618513108)) (node (node (lf 12819095703) (lf 138552693194836) (lf 12819095703) (lf 12819095703)) (node (lf 8389140541) (lf 10403020812) (lf 8389140541) (lf 8389140541)) (node (lf 6376054815) (lf 7674737328758622568468) (lf 6376054815) (lf 6376054815)) (lf 14020088513050675347548)) (node (node (lf 57727112241161) (lf 138550545711156) (lf 57727112241161) (lf 57727112241161)) (node (lf 127008023060679) (lf 882796796832153638) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911015) (lf 7674728341350577111096) (lf 16040911015) (lf 16040911015)) (lf 3326247))) (node (node (node (lf 13355901063) (lf 3391869) (lf 13355901063) (lf 13355901063)) (node (lf 1369155863667130408) (lf 9298077839840896450600) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 12396716473473078755400) (lf 6124958618387998687240) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 7584211025)) (node (node (lf 117110136283283) (lf 131952938975276) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339772813353) (lf 137997836312584) (lf 31339772813353) (lf 31339772813353)) (node (lf 136353804878024) (lf 828739304498331660) (lf 136353804878024) (lf 136353804878024)) (lf 136905775538391)) (node (node (lf 10773348923201055662084) (lf 123155772080156) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 1564735) (lf 137998239629326) (lf 1564735) (lf 1564735)) (node (lf 1843423) (lf 107762206408726) (lf 1843423) (lf 1843423)) (lf 1148555360443678910)) (node (node (lf 128104447402121) (lf 138551351017536) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259970569) (lf 1130517868027969592) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789404841) (lf 135252279214136) (lf 132506789404841) (lf 132506789404841)) (lf 3408193)))) (node (node (node (node (lf 1204359) (lf 3424599) (lf 1204359) (lf 1204359)) (node (lf 7315234859) (lf 139652339056726) (lf 7315234859) (lf 7315234859)) (node (lf 15638012041) (lf 13154607172) (lf 15638012041) (lf 15638012041)) (node (lf 7449976939) (lf 9002947965552190685254) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476787339) (lf 1572928) (lf 11476787339) (lf 11476787339)) (node (lf 134702591025331) (lf 7896026213243641315372) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327135158293) (lf 7231871349203642138632) (lf 64327135158293) (lf 64327135158293)) (lf 16309182643)) (node (node (lf 118209782145159) (lf 136351522422836) (lf 118209782145159) (lf 118209782145159)) (node (lf 864792845495992488) (lf 137997836976136) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1663131) (lf 9002749776382260445198) (lf 1663131) (lf 1663131)) (lf 9372058511608756486326)) (node (node (lf 10847144912193109426215) (lf 112161460944936) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 17114325151) (lf 1098963531162615828) (lf 17114325151) (lf 17114325151)) (node (lf 7315693605) (lf 7305793448880598712356) (lf 7315693605) (lf 7315693605)) (lf 3326217))) (node (node (node (lf 11074084997) (lf 3342691) (lf 11074084997) (lf 11074084997)) (node (lf 3154436111) (lf 7084324435803647606824) (lf 3154436111) (lf 3154436111)) (node (lf 121510062301381) (lf 1130537660848177232) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523751535) (lf 130855843250256) (lf 8523751535) (lf 8523751535))) (node (node (lf 918828891447050372) (lf 136349911810076) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1499191) (lf 9298239972726016966702) (lf 1499191) (lf 1499191)) (node (lf 65427317907527) (lf 882780301003620360) (lf 65427317907527) (lf 65427317907527)) (lf 136905641320629)) (node (node (lf 10478164998020038606868) (lf 139650862661696) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564827) (lf 882790748511567884) (lf 1564827) (lf 1564827)) (node (lf 14832804045) (lf 9076734911060837531662) (lf 14832804045) (lf 14832804045)) (lf 16712114361)) (node (node (lf 1035927981128999046) (lf 139649520484396) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 125908377247941) (lf 747687708499165220) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986864231) (lf 8781541983078813581350) (lf 7986864231) (lf 7986864231)) (lf 3473695))) (node (node (node (lf 4764852231) (lf 3195253) (lf 4764852231) (lf 4764852231)) (node (lf 4362461229) (lf 7527172394363048755240) (lf 4362461229) (lf 4362461229)) (node (lf 12322848423588385046542) (lf 1130537662861443182) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 1144046262788374758)) (node (node (lf 10134659219) (lf 105564391079976) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669463) (lf 8855355999663247949896) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101255893) (lf 1044909887589253128) (lf 15101255893) (lf 15101255893)) (lf 9298262528114529304756)) (node (node (lf 8191210140077751713934) (lf 139654083887216) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389107757) (lf 747682759824424974) (lf 8389107757) (lf 8389107757)) (node (lf 15101321431) (lf 1044916484659019796) (lf 15101321431) (lf 15101321431)) (lf 139105000128732)) (node (node (lf 31338833158153) (lf 112162400469046) (lf 31338833158153) (lf 31338833158153)) (node (lf 126457260597382) (lf 1044926383417786406) (lf 126457260597382) (lf 126457260597382)) (node (lf 9076870068535266164902) (lf 7674737348549831868472) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3211569))) (node (node (node (lf 1188989884648439812) (lf 3506557) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 11289920813158069854226) (lf 9150548923247225389096) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 132506252353737) (lf 7305577260705321746440) (lf 132506252353737) (lf 132506252353737)) (lf 7584161873)) (node (node (lf 117110136283269) (lf 98967723868206) (lf 117110136283269) (lf 117110136283269)) (node (lf 66524279136297) (lf 1130480481410842632) (lf 66524279136297) (lf 66524279136297)) (node (lf 778323) (lf 114358605185036) (lf 778323) (lf 778323)) (lf 140204444672183)) (node (node (lf 95119098552453) (lf 139648446742556) (lf 95119098552453) (lf 95119098552453)) (node (lf 8523358271) (lf 1130538755930636302) (lf 8523358271) (lf 8523358271)) (node (lf 876647) (lf 1044917584170647574) (lf 876647) (lf 876647)) (lf 3187075)) (node (node (lf 128105521160329) (lf 123158724870216) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595147973) (lf 1130537659237564472) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803301) (lf 9076689904751377694788) (lf 136905372803301) (lf 136905372803301)) (lf 3178821)))) (node (node (node (node (lf 872488965) (lf 3440987) (lf 872488965) (lf 872488965)) (node (lf 59926403915789) (lf 138554572243056) (lf 59926403915789) (lf 59926403915789)) (node (lf 7181279307) (lf 1044943975603830854) (lf 7181279307) (lf 7181279307)) (node (lf 1126030764498567338) (lf 9076843028238220197958) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 42333143932933) (lf 1753174) (lf 42333143932933) (lf 42333143932933)) (node (lf 103916265447573) (lf 9371864818334892130348) (lf 103916265447573) (lf 103916265447573)) (node (lf 14295916741) (lf 747672312182259720) (lf 14295916741) (lf 14295916741)) (lf 66528306159701)) (node (node (lf 963870385950048390) (lf 109963377180726) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1116998273120764072) (lf 1130538755527983112) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 8389402717) (lf 7674593210272011567118) (lf 8389402717) (lf 8389402717)) (lf 66528440295481)) (node (node (lf 100617059377319) (lf 138549740404776) (lf 100617059377319) (lf 100617059377319)) (node (lf 106115624304824) (lf 738675561106538518) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443580645) (lf 891802893421166628) (lf 16443580645) (lf 16443580645)) (lf 3326229))) (node (node (node (lf 13221601413) (lf 3309929) (lf 13221601413) (lf 13221601413)) (node (lf 91277957943849737030778894) (lf 9371720700947792756776) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8117504253868195217548) (lf 138004279427176) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449960495) (lf 130857453863016) (lf 7449960495) (lf 7449960495))) (node (node (lf 3154370575) (lf 98966650126366) (lf 3154370575) (lf 3154370575)) (node (lf 65424633159703) (lf 9150404814656219037748) (lf 65424633159703) (lf 65424633159703)) (node (lf 12618104419007622332438) (lf 7674737322161552801800) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 139104933028053)) (node (node (lf 14832345229) (lf 139651399532616) (lf 14832345229) (lf 14832345229)) (node (lf 2056371) (lf 936833944040112140) (lf 2056371) (lf 2056371)) (node (lf 14832738461) (lf 130851414065166) (lf 14832738461) (lf 14832738461)) (lf 1024123)) (node (node (lf 31338833174565) (lf 131953073193006) (lf 31338833174565) (lf 31338833174565)) (node (lf 1026932878649892996) (lf 1130512369127571492) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7986798631) (lf 8781587019075087368230) (lf 7986798631) (lf 7986798631)) (lf 3227941))) (node (node (node (lf 9597689991) (lf 3252619) (lf 9597689991) (lf 9597689991)) (node (lf 7583834159) (lf 8855337967672552390696) (lf 7583834159) (lf 7583834159)) (node (lf 6510223437) (lf 16846323828) (lf 6510223437) (lf 6510223437)) (lf 1144046262788341934)) (node (node (lf 14161436819) (lf 131952670539816) (lf 14161436819) (lf 14161436819)) (node (lf 7010591510958326464662) (lf 9372026963314640552008) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711950551) (lf 9127690248) (lf 16711950551) (lf 16711950551)) (lf 69827109511255)) (node (node (lf 15101075613) (lf 86871887822876) (lf 15101075613) (lf 15101075613)) (node (lf 12953559197) (lf 882790748645785614) (lf 12953559197) (lf 12953559197)) (node (lf 14967038111) (lf 7674593214670058078230) (lf 14967038111) (lf 14967038111)) (lf 1139548161054572732)) (node (node (lf 7046897705) (lf 136351656640566) (lf 7046897705) (lf 7046897705)) (node (lf 44535120453701) (lf 1130534359494672422) (lf 44535120453701) (lf 44535120453701)) (node (lf 108807751488355205487820872) (lf 108863999754296) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3408183))) (node (node (node (lf 1188989886728839172) (lf 3408255) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 12282388627) (lf 9298239969427482083368) (lf 12282388627) (lf 12282388627)) (node (lf 1080987069898653896) (lf 6789077433839769534472) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 16175186152)) (node (node (lf 954862087049461892) (lf 112161863598126) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 66524816023593) (lf 1130485978969063432) (lf 66524816023593) (lf 66524816023593)) (node (lf 1810643) (lf 135249326424076) (lf 1810643) (lf 1810643)) (lf 140204310421719)) (node (node (lf 99517413499013) (lf 100066161770526) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228243487) (lf 16845488142) (lf 4228243487) (lf 4228243487)) (node (lf 1925349) (lf 134150485868566) (lf 1925349) (lf 1925349)) (lf 3293443)) (node (node (lf 8560118005452542083208) (lf 139651399532616) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 114912455614601) (lf 1130512371275055172) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835899561) (lf 8781587035567761784900) (lf 136904835899561) (lf 136904835899561)) (lf 3342661)))) (node (node (node (node (lf 1409392645) (lf 3408225) (lf 1409392645) (lf 1409392645)) (node (lf 103365704237220) (lf 7527046286976412385308) (lf 103365704237220) (lf 103365704237220)) (node (lf 1679437) (lf 1130537660177088582) (lf 1679437) (lf 1679437)) (node (lf 68727060930605) (lf 134153707094086) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 112710479093899) (lf 2064508) (lf 112710479093899) (lf 112710479093899)) (node (lf 103915996881045) (lf 7896026214343152943150) (lf 103915996881045) (lf 103915996881045)) (node (lf 14832803989) (lf 7305739390291907379208) (lf 14832803989) (lf 14832803989)) (lf 68727597867061)) (node (node (lf 221203) (lf 138550679928886) (lf 221203) (lf 221203)) (node (lf 94905178124558540946620442) (lf 1130481581190922252) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6241820701) (lf 7674674275065304383502) (lf 6241820701) (lf 6241820701)) (lf 136905775554793)) (node (node (lf 127005875314855) (lf 105564659515436) (lf 127005875314855) (lf 127005875314855)) (node (lf 46734412128261) (lf 1130512368188047382) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443547813) (lf 1044925280752042020) (lf 16443547813) (lf 16443547813)) (lf 3326231))) (node (node (node (lf 7231862348606289805445) (lf 3195245) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 131403384938639) (lf 7084360464600666636328) (lf 131403384938639) (lf 131403384938639)) (node (lf 990906280989720716) (lf 1130537662458789992) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 110621361578709332567834670) (lf 16509747308) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 86871016292486) (lf 116558836432926) (lf 86871016292486) (lf 86871016292486)) (node (lf 93696104730989123407757334) (lf 9371900851529957670964) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14430134423) (lf 9002902895471056437256) (lf 14430134423) (lf 14430134423)) (lf 136905641074869)) (node (node (lf 10551960982613777399830) (lf 138552156323916) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9224227824150015983770) (lf 1130534357749841932) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8523620447) (lf 91269397528596) (lf 8523620447) (lf 8523620447)) (lf 2089211)) (node (node (lf 2751782921) (lf 100067638165556) (lf 2751782921) (lf 2751782921)) (node (lf 5839069255) (lf 11007123492) (lf 5839069255) (lf 5839069255)) (node (lf 15638257863) (lf 130853024677926) (lf 15638257863) (lf 15638257863)) (lf 3162407))) (node (node (node (lf 10134610055) (lf 3449251) (lf 10134610055) (lf 10134610055)) (node (lf 7583834153) (lf 7822338313941447966760) (lf 7583834153) (lf 7583834153)) (node (lf 7584096337) (lf 7674476113383164837896) (lf 7584096337) (lf 7584096337)) (lf 62129856946257)) (node (node (lf 46732801187861) (lf 95669054717996) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651826838) (lf 9150666041026793046100) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711852233) (lf 82472767504396) (lf 16711852233) (lf 16711852233)) (lf 69826975260727)) (node (node (lf 15033958556) (lf 100066027552796) (lf 15033958556) (lf 15033958556)) (node (lf 16980091061) (lf 936833944174329870) (lf 16980091061) (lf 16980091061)) (node (lf 193520556818524) (lf 7674674279463350894614) (lf 193520556818524) (lf 193520556818524)) (lf 14093884496544902398014)) (node (node (lf 92919941079177) (lf 112163071557696) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120453641) (lf 16845684774) (lf 44535120453641) (lf 44535120453641)) (node (lf 108807751488355205487591464) (lf 114361557975096) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3359035))) (node (node (node (lf 900812293645844612) (lf 3539327) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1482805) (lf 8855220876281263800364) (lf 1482805) (lf 1482805)) (node (lf 14430150867) (lf 82472499068936) (lf 14430150867) (lf 14430150867)) (lf 16175136976)) (node (node (lf 47832447049751) (lf 136351119769646) (lf 47832447049751) (lf 47832447049751)) (node (lf 136901614297269) (lf 1130504670667014152) (lf 136901614297269) (lf 136901614297269)) (node (lf 1827027) (lf 6789077437138304417806) (lf 1827027) (lf 1827027)) (lf 140204310323383)) (node (node (lf 1026919682631073957) (lf 131951999451166) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 12953575599) (lf 1130504671472320532) (lf 12953575599) (lf 12953575599)) (node (lf 1990891) (lf 8560036937906308562980) (lf 1990891) (lf 1990891)) (lf 3482023)) (node (node (lf 3154485291) (lf 139651667968076) (lf 3154485291) (lf 3154485291)) (node (lf 14027399365) (lf 1130531062973005892) (lf 14027399365) (lf 14027399365)) (node (lf 132506789159081) (lf 127556503011396) (lf 132506789159081) (lf 132506789159081)) (lf 3342663))))))
set_option maxRecDepth 524288 in
private def p29708 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8bc0c8483990721f1a7eac2b10e320a143a98fa29fa7001c2ce84a107713f460998007001e128c0794fcf9d421fea7e6c7090e16170c78e4fcb90361f127e1c7fd1f86175a7e4c50108693f1e2c285dc9f8b170c38784c38afe196225fc4c3097e14427e1c81b106d3f0611881909f7f1c1c32585809f7b252c31789529d8701a47614fbb8b3a12847a24fb9806604cc7b64fb7856e3e8a41cc7e3107217627dac5b509620f127d9cf8900923ec641b80730f1b206c3c64faf80b2020216fc5c900ba0f4216ec2dd06560b7a7d6c5970e5618227d5c5970e5a18227d4c2b3038a064c7a785de9f4f131c1e841118016001c0884fa5800e044a7d1c5ad00a2064a7d0c0cb0562064c7cfc1010f863e76423879c9f3707bc7ccc40f01053e5e03183ce855b05cc07782a9855a0c8c1544e9f80d23a7a7cac4c507953e4e20085990c05046627d84f507121da208ac119001e04527c8c6ef1e093e3e17886d09f1b00d40be42e785ce0bc44e546d1938a0bdc4e046cb8da215e43654f8b88d214a421f4f898b5617727c3c5a103093e1604480aa9f071a143644f818b3a1b22164c2c9058a0cfa7bfc38505ad3df63f188389ef7008410b81669ef303b4153470d811202ba384c7090afa1c32433c31f10ce21927bbc5cb03613dd61bf8eb89ee70304101808904491f6642f87d89ee31b6c36b89da9edf087c113820301593db604480ac89031204348484f90c6213a7b5c089017d3da610180129ecf0acc0c94f658452194a7b1c05507893d86138833e9ebf00ec0794f5d8b8e16027adc6550f093d667ac89110d3a242a7acc69f0d42251a7abc1670f6b01c43da8f5590c61e1a7a9c8350fa3215c3e84f518bb606447a7c6551061201e40d88069e9b21843e64eff801e3bfa7a5c3e907ba2c1a7a4c20104813d1e34e8a429017217c4054f45880a3d0e01883b89e8316043a0868b0a21219e43a87de82d73a540b5477b90ce1dec40f855e90bb21ac38d877d8efa21723a3c5170e8d3cfe43087f89e7b0acc5244f3b80b201f279cc1d511093cde44b888d01fe220a79ac5bb0c053cbe3a08f2e9e6716241f183a49e63194c100833e9e5f1a1c28847db8502162c01281688ea70be43df88610fb51b0e36187529e5b033c07940b38ab20e3c3b540b1816200240594f2b8e7e155438087689e5304741bb80b702813c9e2fd8f2588d619fa791c3830e7e1b943b44f21869e18943a54f1f904620943f447558e7e0d6429587549e3b154478d46b78e7a14c435b87569e371cfc1c1876a9e3312d474c87ac81f314d43aa40f581ea002c07c4085805e167c14e81e90305020e042800701051dce01d83b48ee300143b987709e2f184c20e4eb780ce3ada78ac73f0dca1da427f86909e2715843b08f1190e6207275bc4cb1d6d3c3e2cc83b29e1b166c0f086069e170b2c0f281ae9e1319942d385de9e0f162c0b34f0587121d9a781c4c507a13c060a281131dff004405f4efd82ba14b40ac4efb8a5e10ea77cc5bf07a13bde13882d89deb00ec07b4ef39dbe1f72778c86110613bbe06781168edb1cfc3b64eed807a004a775c47f0a213ba677285dc9dcf080410e479390c61e4a422c86110892da65b58b690a213b9676f88329dc7168401e83b68feb206c3fa4ee1828a044400880bc9dbf218c3da4edd828a030a76dc6850e153b6617289869daf131c1f983cc9dab0fd4769c5bf079d3b4626383f307a13b3e068833e9ca700e415080f68f7b051472947798ef21ef23cbc7790f2d024e09480929d9b3a4c1d34ebd8b8a173412147a99d7a1ea2765c62b048d3b262278ec78efe1eba3a3c7370e8d394e05f80110221200e72988029d8b1cfc0d885c70b961db2761c5cd079d3b062e581ae92c325e40a989609d7f04ac0af4ebd90ea207275dc0eb01ca004a75cc201048d3ade2e483d29d6b05540ab89569d673a6c2b04eb18b9a0f4a757c5cd03613ab623f84a89d571fcc3c8c8570f21200643a88008f2b211c3ca484190ae2102754c6850d8d3a9e29484369d4b14ac1af8ea38e7a1d52750c8630fe13a7e2e681ae9d3b1e8440f477f8efe200a74dce51103d204641288109d331df44074e9786b20e5a74ac7f510361eea3eac3551ced1e8e3ea885f0f451d9e39f87669d271fc443188329d23049409480be9d1f1a7c1a587489d1b08041214e8b8b7a180a744c20102e2087a306c5750e0d182e30585750c193a1e2be857f0c9d3a162ba85770c9d3a0e3c0886e9d03025473b4e7f8b861c1a424c77f1091397e1a68e5e9cfb21cc4324e71869239c273dc2e11cf30ccc1254e778402088a73ac7bf10c21fba739c73d06c61d5a414c737105139c639b85250d3e1d22737ce57072539b63f387a190d21e82735c35b1cd30804733c16d043d39960b6835b0439398e0538e6182ee089272fc5250c3e1d2a72ec2711cb708041ad833e9cb3046c292812e9caf39443f34e5586b6088a414c5250e911fae2ce83b88caf1ecc32ac8610f7d031632a857b0cad030e061800d01891e0e3c187ea8edf1dbc41485729ca7212c43d47cb90961f2a3e4c8750f91394643488669c9f21d43d44e4d90fa1ec641287b090e721d44394e4b86b6087a3d2c87310ea1f923c0c7810f49392622f853d0ac1391e08e854106da04fa2b2c4190869158e2b284ed0ac5391630b83390a21) (ReplayFast.packedGroup 6 0x3d2683c52908690b7e68982df00b6397c8348d9c9a0b039c06c4cfd8b0e1c642ee42df9a26367422282de99f316441d342df85be3be46cd42df85be344a41cc4a307710b7e82782df1b3a11146be42df9b3a41ac16f8d0300b6397c68390271fc10b7e0418d8f20d633f46ce82df1df2341c3ef8cf91a1216e40d981ef1a0a0efc7d042df9fc2342c7e5805d05be3fbc2d680311f76344468680811a1e0adc38986630366161c41c8fa2a0db0c84170506b9b3a413c834c4451b353a3e2de87270c1135f66be8e8ea0cf0234056501b84e603627e7c05b00fd3b862de871f2035362613b80d89af73b846c481c11af51fce7e783c48bc320143f945df8bc215b42ef4771810e1dc2832c8310bad1fae25387eaa09f01741e648758e2e21d277cc05d1df141362ac814ea04b106c0494bb7976a2edc2884e7b870a39ea6c7c89100b2363c77c8f3b006236746cd83d71b25365639584a89a0f34241eb8d069b2307047bd4d7d9b2a07046be4d8f9b3a016479d803111220f346c88d9507c6363a766cff70b12009c7664e8f9b2a34246be8e8f0b5a405432a88310bb616146cb5015809a08bc2d68190a023201c41b4ff78b12176a7f7c5c507a13f8668583dd1a113f2e68583e31a0d3efe7e58f7a9b230f741eb8d909f67161c38c85e09e4317dc392872b0d2216026cccf211a12111c6cc4fa99d0e1c1279ace851e693e3e72888149e4311142218d0c9dc3075c0de8d7e9d6b171c0d64e8f8cde3652002c7950009397e2e683d09c8b14642af49618b863efa43ac5ad1f5121a61f08fb290c716b482748598b0a3f8242bc5ad2099212e2019024908f017c77047bd80be1ef241ec7431c8920ee15990108ea7011c3a9482f8cc23fda416c0551fdd209602a901490470e447c7481b8e6e3c82361c73d0d85206675a8960825f046c0974141823a05023a6c7370e9904c608d8130825b046c0964143823a050a09fc11d027d04f608e813c8ebb1ce43ae47638e721d8a3afc7390ebd1d6e39c875a902b1cdc72f47ed8e6e3a3a3a4c7370e911d2e39b874a8ec31ce43b047a78fda1e9a3f1c82510451e3e3f1878e8eef206c3bb47fd90361ff2308c84b0c21202643488088eeb21a43ba431f90d20c7a3e9c8750fa5204e4238858900b215c402426f90c609ba308c83d0c21202641d86108ae720bc2b947e1905a15ca279c81909e51f4e40984f28eeb2054279447d901211f218fc7e1063d09be3e9826e800b1dd400247778eee0012831c5c507953f6e02c90009ef701547ed44818e821202794c58f1ef503e639e80f88fb7152c79441d183a21f6a76bc0671dad3b460338ed09e1b170478640d9824e0362348c7410d211d9639f87648ed31cfc3b4476b8e7e1daa09cc1230271185e3a186168ea31cf43a8474f8e7a1d3a0a7c125029d1d5e39e875690530d444144ec180ca3b02815c5c920553c2e0328f0a9e570e2479540b38e7e02ca757c0691d5d39ce29a8e72a0c310c41db505f86660cb416c504b8cb6193a113c5ad2096064a110c221064a089a82ec05d079d416e00880aaa09f0704827505980ba415e2e283ce9de30fec26282de8f7f16ac3df8ef11f1139761c28e5ca07b051405e503180b6078c7f247c78fc61f1a7f0c1d720611fe60e2903c8f7f1efc3fc81931fc20f1282ac2c1067d1e7e34184b1056e1e7a829c07b20a30024060504f846219947a84fd5806210147d7485b838a3f523cfc1010dc6216c3cf480f89e6203c25a504d838a1c5c03b904b9e9e1772760c2d51d813c0602c8f009db71c8476d50498a0e1332823c2cd0e520c52822c2cd2087172c0d54f958b923e52820c01d00e540fe11a8190a03b1cbc80e503d8b5a3ff281dc06505aa3dda42fc01900e5205e25184e6901f203c42f8816a0730b2c74f503780c60f4a81ac5890b4e19942ed4fe58b963f92758c0691d613df63c78f7d0bb540ce7be878ea06319ac2ed502f9eb601b2816c7c70ae61f8c4174fa780ce3e9a24dc49b0a2140ae03384cb07a13e860288fa0a023070c02385b70e2a4042789c53f1e2540a61c881588ea70a1438a8752907f218c41f50278062079c040475383860acc3a98076a04b00c40404ff7842a16342138ff69f3f01240658f9ea0473d341325021845209927cfc2b709623e7c7ed501f805a020280ec4a109cd1f7e2cc87de90a31f1c35487e310a13f660a281128fbf128c7ec479d90ea1f7c18f478b8f3a211c3c5501b8d0a1c1280cc57f0ca5405e2488a42a02b0ac47ed5013805a01f21fec5bf07fa0f3a808c0770d06403e371885b0f8d4036016807aa01715dc32950098b7a1812803c605200b16041048643048d400e213821513454006015807a9e9b3d343df4fff8b2e1822430c02b00f91e6643087989ffb0ac40c94ffb89920b3c08a4ff9852e0a3419f4ff78c1e18a27fac0cb02013fce09981589f4f16fc1fc8fa69fe3051405f4fef856e3ed47ed8fcb9f961ff27f6c04500e510ce219842d0a213fae11480c09e0716f41fc8f029fd31b942c0485b8fc6216a415c863105615ca429c86110a53f9e2cc86089ecf011c03bc5b71ecd01d603a800100ed3f9616681ae9fc700741d34fe189560abc08b4fdf8f421eaa7aac209067d1fc67aa87f09fbb16dc15b81929fb300ec7ec4fdb8b72064a785c5c11e153f6620183b89faf)) (q (ReplayFast.packedGroup 6 0x2dec57981e107ce2e1a8ddc1b30cc200bc09481271dda00545978aed0b1a46e459381e11672169c8d551b98252049411885b3008e06443e2878d018e46b687d8b1c977708cc0638b1c96772eec8d68b3a9777084410a8bba969f2d3c119822f17a92d3e287850509fa142c5a7823116d146de0948125018d46d61b68392966f2cdc2128421165d2cde59b842717f146ce8d981b503962bea8d9cbaf037e2be28d8c427181d46be0938129002546b61098b24a35704a40938eed165e00540178aed07ce176c41b878d0252049487d80bf16391b0e298835f0d8505fe14e817ea35306640cd83d2a34f026409851a58336173a8d1c7430c2614428d0c1050216004a8cfc4cd08fe13aa8cec207048d1ac635886c10b01466e29f910f1e22157a8ccc57d0aea1b32887c375221d465e2ce87eb077246560528138a32705048c8c7a90abd463e23a84389be737cc66283db1c1146361eb83e5193d462e1f283e319a146266fe8cb507d237fa8c3c3650ead46168698510a2b714e48ad4d81990e367c0e38d80a3070e348c0c6ed049315543b4424584920cb4122481b8a2a3acc40d517f88f61f4a8bec19705b945ee3249174a2f3417c12144b58dae12d28bbc55122eb0e343b551738a2e1fb28b8c48701b145be1ac8ea2828715341bd86e1028545b603081a8a2d740ac72f82d89017202c435516986f615343b051678aaa3c6a898c0db22614596290874aa2c706640d18312a2c31a2c245515f90ba20a288ac71b222a1d7a0a1c0ff0ec639340a14ecb816a3b2a3aec6310eb94576289855ca21f14fc887515b86ca3a8a8acc521103512d623d84b4a2af1ae43ab480b901612528aac1a31efd454e1b791358a8a44d28a8c36f0ebd44de2a49136a29f21c488c514d86961a8c3a4514b86c614aa8a4c54b06f644da8a3c16d054545163188760892709c415344139016104c2498399086d450e0ce82d6a2831534888513f8a0e10ea89ec7d90f5914ae2958ea2a277171c0d5513990e61d82406c7a7101944de3178760a26b1b5c3af513382da0a92898c693054d0ae60c482b888a31054228512f80c2004a896c7e30ab944ae76384509df3170c77c512986f61d7c7268140a24f17241e551258a92105440151238c7a1d82764c54b01fe0efc7648142a24321dc72887ec90071d844018450a23f0ccc10f511d865a087a88dc51d0d3a1d2288cc69d1051445e73e8748a22b1df443c449989321442889c6e10ebd44461ba910f8db21d7a886ce850b76181a885c5c103552046408887ca21310742885107894a1b2a882c03902f9440e07d86d305b544060cb8240a1ff0c04181860a9aab166c0bf4c7980ce0f3263acd5518f201540298c7498f33554648805118f1355602280470092355287ec889016e220a779d0ab05063bca87dc04300d941ae067803320d543e60678eeca1ef16e40c847b58f6a425a87ad0bb0bbd43ce068827ca0d301848344fd980be3f62878c66f0bb543be1c785590ed143b62a88768a1d7018c82b50e98ce6181a67cc49119f1439e2d083ff20c13ad60308eb4a1cb09fc0b450198afa4062871c035030143062d090c0a1c3131c1e94f938ce63e4a858c0392161437e19f90dd8d1209f286dc065059606ba856d0ad0f75436601c859f0542060a508c457142120e61f68838a1af162c84b50d58b4200f41dd50d3811a3c5a868c27d0af2060a867c7d104c943362d583e10036162c85f50cb8c2a082a864c57f0aee1b32842c58b0b4e19948429096a18f005c0218070a18b033c14d80f6a073077481c50c3898e0fb472f50c1807a0ee285fcf7d00e142f626084bb0a211e563ca8168a17720dc3c68074a1730a6c0784ff180be3fc285bc56b09c510062cc840120c11fae01d87eaa0c300dc83050b58b26425a83ac1e120e93f062d98fc0a167040425583d2a16307ac2cd90af8536060a855c283215542b63c6806c87eb16fc1fa50ab8b2605a2854c4190c2d429e13882da9de73bcc17c47958f2a0382852c56b08e940f602f903ca14701c47ad8190a1431cc4204860a87eb0fd47cb509f8b9a06b210dc2950435427633783dd0bb5426e2058082a1330ac44c45097804208440b34ffd80a23ff284ac4c7209d424e2cf8182a12309c41c282da9ea709947a985dea11f15d41e7508d805e0202845c575030142261ad8e76a10f166c0c050859dbe20cc2ed47798fee1de40b4508380aa16e47e0421b843605f2840c13302b541fe0d98082a0fb015c430507b805e01f283cc02f044141de2ca81671d2a0e9a83ac5c10b3606bc0d681831cba0602839c5a1030541c62d0818087fb01741fe506f805e01ea3dcc05700f91e563ca87b8a0d7129407b4d0b8b5a342a21fc5ad038e064221cc43909f210fa7f5c5b900aa19547f58190a0d308fc2e381b09d6b08fc75a449f870e0b6a24dc49f09353b6e2e582d51db5409e1be83968eeb157c3ba881e9fdf09c41514fe18b9606b2689c2090b01129e25383ba85bf0b7c6894fa98b863ea216fc2df088a3672755c58d010e008c10a809b1d560e9216fc2df07f6366a7e5c1591dfa04e2799c4211e653f0e1c4833e825704ac7d1c55b02b53be6743870e9b1f016403d4d7d8a561d3a688c5850cd23f0a687c5850cd2175a686c5c507a51fe602887f89a17162433785db1062195480a4d098266) (ReplayFast.packedGroup 6 0x2c141ec8b00946312841d94a2d8092433250fc05510c5210e0e690d6907b01241e247b583b201d2340c1cf00e5141620187310c11000e0018c4a87eb0114036409b810e026a001c3270672088c8d7800316322d1c28784fd006210f41fa8123024a14121fac031042a0fd2282c56b02b50fd659b89a282ff1fdc05ec78f00e9000e5a380bd235e0054001817f0a0a0fd431d8e9116c518ee024866b0b0a07641f085ab217d0fd602480150c760fd45fe803d1772072c8568f2887eb0f6c1fa463b8cd616140ec83e10b563df48634505802a16bc10a8c170cd6076428287870f9e099411491b721f62d6a282c5850a1e049c28284fd0a1604a47508edf1e522edc7768bf5084e0f9c1d245af8b8a06c61f983ce82ff000c10a91af002a05fc2128b37184e00f433581d91b3a435c3db87bb0fa21e341328229236e43ec5af417f8a1e13f421d8215064e0ce411188e2800702f48d7801502fe163c0e590970f761e3431d85af0396163c84b87bb0f1a1edc3c88215002a1a041ea806d0006010c04d842503611a060e5858f212e1eec3c687b70f2208543da90c70006026c2128b3716be304c1f790ea8c7705fc8d78ed50396163c84b87bb0f1a005461185af809201b20d8cb5f21d6304a0bfc0bd0b7608548d78015064e0ce4111850f024e13f409481b102fe06cc5df8eed0072166c0b981eb087a16bc4d18427166e2f845e38673008e01b43c2865500ee302c38f84090c0516be27e850f087a0c9c091850b0eae12a42d78a83143e2a5454986a301be2e3a2d7c427166e2f846038b810ce60a14543861d15110cd61d2832f8fe201c20bfc1b1177e085405e91af064e0ce4111850f024e13f428581291dda00e42cd843d065e0cd40bf8757095216bc0df8bc716f62f642138491152516be5188a35166e18743398a32866b08545e18be1037e400a197c21503aa0cd20d8c215064e0ce4111850f024e13f409481b103aa0cbc5df8eed087a0cd68d88a30865f07845df41b1836207840f28bb0836302f42dd8215235e0c9c19c8223024e0cbc0948eb5035a06bc19a8eed0b3635540d8857f0c86401c78682ff07aa2d4c5f083f5884e3aaa19acbb1066a19cc8504335864e0ce4111850f09fa29ea0d8ceb50b76049c193833502523bb401c859b1aaa3d740d88b5317c20a9c21386af1d560f5430441b1866a142c7f281b084c7210c3fa83a4836305fc34840bd86720cbc05e8e91048d02f68d783270672088c5a78b3b1622198405e85af15f218ec0d891c5175d06c65a780bd0b5e18ec1318af9064e0ce411191af1622198459d801502520494340883d036228b41fa87890fa22ecc59e4a8b8a82464a1facb3b002a143c28284fd0a1643ec0368b4d00922edc1fa8a7b8876367421289a2945b00543308af9107a07ec5dc82cb172e011403685a70b0a1984287850509fa142c3c4878d0fa220dc5d985db169a0f541f08f97176d20f62d285cd0b822ed45dc80490b0a0f8485f4681825204945de8a2c8c772be40d991b303b206b42e08bb88b5f02f45a785af036646cc0e581cd035a170458545af84c60c9c19c8223235e2d3c5888b3b0cc23ca43db87d1176604a409280c716e5098e05e83270672088c8d78b4f16222cec27e85050a1e142c41e8015164a2bb42c781cb02ce1ecc32a82630b5e2c9c0238fc08b5f183c3308b250b1e00540e581670f6e21043148edf10661eec3c687b30f320c9c19a8a97167217040f281b1165616bc59b863b0ede1a042c085970be62d041528283150d18ee2d88b3307ea46b22d7cb2b164a0c9c19a803b0b322c84151858105021a0453d876f0b5e18ec5a186f915152a5e2d385db07aa0f9c1f08b2f166600ec8618e5f1d5e2c8459184ab055e29f60228ff484c70c9c19c8223025204945dd8a2c817b0c9c19c8223235e2d3c5888b3b017a2c9413181b3039a06d459c91ab164d098e2c78661002a048c09281670f6e1f448db8b1d046640a413140bd89fa143c8d78031087a0c9c19c8223169e2c443308b3b0252049454b8a7d1e521edc42087d1105e2ecc05e8b56976708cc1324a7d806204a40928bb3084e29f45dec233167b02f45a64a97806206cc59e8bb3084e29f41188a97175d2cf60d98031039a06d44d1842717fa46ac5e34b119676143c27e8b3d177a30e48dc8b11006210f46018427146207340da8bd4a37330e40e588c8a007109c5184c39967a00540d98f290f761e3461c8031162206cc287850509fa142c094812521f6031c5b44c39967a143c27e843d1806109c4d14b4f864e0ce4111850f024e13f40948eed087a2d3c601900316792f565ea8c39235717040d64b4f89fa143c09481271dda10f48d7802f002a0c9c19c82230cc246ec5a78b2f15da16348dc8b27035a16942e08b3903b246aa8dcc1bf23712d3e0948125042a46f42138a7d152e031c5a74a9794fa141419781ad0b961db431e8a96a37b085458091bd178e06b42e08bfd03b223228dec231037e28b28ddc661007200bc09481271dda00540d98173237608548de8b0123822f1c8e2c2310b66011c1328f4d032147060d98129024e3bb40ee81e117c22ff42d391c1238742ec42c51c1865e0cd41ea83e107d22fd45fc8eaf1cbe173476891bf898a0b6a8dec2150246109c2c6882f14fa287c541884304621fd41d283a901be))) (q (q (ReplayFast.packedGroup 6 0x31140ed8b1a81270cfc2868092a473172c03081aca29f16f438347a786a239643d3914ea46f151c1bd8d5501fe47fa91ac291067d48ce6d28c9b039e3612918c35b02ee03a4151505380ae414a917c059022d48b6015821c9cc3398403d52218402090474680b50c564884588522b8b82090a914c0591b1e489e0058116a44b091c12085c700b606ba730d0011cc1420615190811cc93dde0fd81f300b63dda911c02d055148867269168a28704248a1521f8dde43ba90ec38b1cb5486e051821ca3bb0e2c32491dd23791bd637a810d05b548660549208a1ef14cc87b50658ede419290bc0070351485664581bb19a1482e13891f11cba1d049054ec58ab20e3c762521386660aaa908c3470e91483e380876ca41b1ae4777475d8db21d72905c2711cba0e143a19028a41305b411052078d7a05d4154431b8166190418d520582e60a8a8eec38d0c9a090c2e590fa9d8b3b148ee90faa24715248915203a18621fa900c75f23ff393409f51038ebe440c09f51fda18247ee27b8507087947e62fe86769d9745a47658b10a3ef1d2c7418bcea3eb0cac15151f38e86081419f51f186b605e435e82a4987330e486151ef80ae01fa8e4c0a9239147b62fe816d03e547ae09382731cb547a6292835123d204ba8ebc0bb23ad465607491949fb73f6c0a751e99d0620a28c2c35b02f2089209bc137015246128f3c0e301d2004a8e5c38904e217ec8e88f910dde472c3208f5d05b147962979130a3c70eac21c51e18d263de61ae8f78a3bf0d6c804c333201140ee076815e9d8b40ec7628061057d402e2ba900aa3bb41a47628065029d476e0cc807903ed476619983250549475e05c8012a3ab09d434851d3854a0a9c01c8180a3a309d43578f14a39f10f41ff843aa39b09cc00951cb8d7a1cca8e4c5370271433e37f90cea37b090c8de8246a38f106420d820aa38b13f42878b210875421e01a9086a38301847f251bd80c206ba8ddc5fb0cf946e613a833ea36f15e42ba870aa02b405415551b1867e08142c0511386b6444a8d6c693234f03b484b51979b1e0afa8c3c011022d459632b8168a29b1a2c2c0514980ae0afa8a2c05b035144ce054815ea2630eac21a512f811e082a894d0ef165e02ca88fc1770441444e10f910185160cfa87dc559071e1db287bc0ed0271435e3268580a19f1be42c050cd840a42a2863c3691cdd430e3c18392a17f0d84859c0a9044542861b080a91ced427e1c3833e97eb05b45fa82a2a13b03fc2a3813ea12f0d6c0b68bf5055542162838434a0ef0d6c07680a9027141c630e9164a09b081c5fe45a3875a168a814c5810de6069416c502382ea160280ac333044940261488224a00f1a6441546f38dd21bcc2c0449f84e2127a801c35b02f23fd6100821e9e27190c32385809d930dcc76447398e723c4a580c5ad16013fa62d5909c9a170f8c6854a7b8d7e29ea632c59d18c92dce1bc914496c7161c5b14b5f8b262d7a1fac01907e914162cc850494672dcc5194fd78a9a44a27dac1cd210928b60e98a2c9f0f00a483b473b809a3f5a308c73b0c21202639d88089d5f0d34757475f8a9a1d7a6aac3751aa92fe61af8bf8979f0d445e74f7f80aa43da7bec51d229933e60138cf89db7132476d4839807620e210dc03504353d960e090149e33014c7da44a78b3a129a786c03d20e114ae1ac852a9ddf14e48c34e5f80d2397a76ac03d1f0d39268a48f111c913abe29191a681d703ac09c4a7b84e203b453d4eab8a9a2194727887302823a4611991688ebf0dec3af4e6786a214943d08e51025e44c44144e45832e3dfa6aac5452225319e2a883890ed131961d98537232d30e62a68e4f10e604fc15a875e984f14fc2af4c238336191c7464c138a763912605c6490165021e78c813e803f0cb4190821e800b021c00f8004980f157c601cf110ebd2ff61c2910097f31ae43a84bf586660c8c7334be18486091c044912e97b30d6c185816d223e44ca5eac34722352f3e2928130978f0cb419082229787156c0ae4bbf871a19243b34bbd8a961da43b283670c5644ac0a04bbb8dd63fa218dc38f0ab202cc3b486451fd10afe1c7904c857b0afc18d82bc8c7f183c31f4bb98036162c434443f808e10fa253c03b094d2ede02d81e710952ed60148595074d2ec62de87250c112ebe02c8eee972f319c0da8c64971f049c0948b42970317143274b7387c20f9c5fa4b638b521c4c2ee4b5f850e05a2521c491050e290a5adcfd3079d089e1588226818f017c0634b578b72015432a8f6503212d4e014859502cd2d3e0308f6a969b2d341ed83e518252d365fa83df17f12d1e44580df11012d0e01a80129683011c4314b3d800e3a4259dc58907492ce6759874a96671c9c8044b2f8b86194a3cac593050e1e52518c59d14612cae32b8166964f0ce41938123025202b40588035043d2c96015807e964716540148f569643143c09184fd025202c4055803708692c760ed8074962315340a04b05a10e2a522f0c5e107492c062c281c70bb52be629283510e952bb6034909e952f048c0928158952b06fc0ec8bce9527005c31d4a898462408c7e04005800a0382421c843150f433c3db479987e243aa1d1c7f1074501be02280cb00de1e143cc90b28c0b07843024a3187fe28c2541c123024a056a53dc2ff054d28d635887569467) (ReplayFast.packedGroup 6 0x34161398d04a323045406c413d8a82464409e53638d8a0a92240c6b30901127628b8515127d126624e8498a6c30aa4153835b030146c61ad91b0944f145c28c8513144d2cde59b8c4aa6bf0cac19082aa9523109c548535d80ba4232880c541232204fa14ac29522013f0e39f82711f854d6e4c4899505da262a80ac14501b100ee1ad8037007640529acc333064a0aaa9abcfb51b39484e2cd85971ede088410f803324254d562ad815ea6a7166c74748c980be018492146bb91921aea9a6c35d024628be8e6833e8d7723cc35d934d145d4d462be85750d8d1ea65ea83471cdd05062b087a902814d3e0e08f7e85730dc415c534d849a233a8c9c54106da464a46fc7e30ac5232646488df04b2232a9a5c89d05da22328c3c343068e23aa470c00d230d2326127825311911aee12688e08d5b1ab435d5341824a4d040a74f8d9e1a3e3421c53498f422f3c04a822085131a8414453479cfa1d2a160c33f058209027c3c3d91f0d4d162cf86c8a6870c04183827ca0bf0c140cb905f17f94d06169833ea40f0c2c903533f871e487c8c08116a66735347188db910b6389a169c2d326654cf68498750a5c30024970533b8012001c05f53398306003c2bc827ca29b4534288533784fa0cfa35ac6b50ea14cd68eb8b2ea2eb15548ba533381a64cc6346827c857709ac1b982baa3930d848e440eb8a660d8405180eaa65f0d5497c4cc583763312881c38522054cb6806802d001e03da35bc3590d6d4cae01c821ca63f09dc98f5329868e1d2a993c5c91e814c9637d84cc8e9b0d2c3a65323806a04e2990c57d09854c7e1828e44a5f30df497c5201870a065c1bd854d1c8a480416c531d86c603e2988c1dd043905be0b79310a6370d8c19f531988322cba366c59d0d994b1604a92c4a47f17cc91f428986920a2496553178122107286ed0dd262b004400780c0a6271064288442d8a5e144421684a8a623029c10e530f87064b9a347c68f090e09f2967c37f06aa4b3a986c27905b14c2e0cb838524414c260cb83851d194a6e1b7929aa60f122434853058e8209ec19f53038022002c0564ecb9c9e21cc765530186824bca97fc5ff0ced4bf69658e831ef9430e1a890c2a4b3496431450c390ee21fc2a390c2a5f70e041898396a5f30c0c1cb428981be0a2297bc16f014e088297ac35525c94bce1b782f307254bc63f2887322694bbe29a874ea5db11ac975c5ff0cfd4ba61bf92e7861a0e5a3a7c6b50e9d483e1c4920ea5cb0df41808396a5c716fc2c052e1800e0302932c38724c945e61c2819706024b843d8887d0ebe45a4369862b22f14b86180837b0a9a2c4409f80b501f64b7e5fe83331c89151e1a88546a5bb0cfc047c23d011d4b6e0d1824085a30b4412052d9840239dc96bc21f25ab00d4969c59b03054b4613c86ad0901440e727887322060ccc76552cf84023a0443b87ab1d954b367388e7d2269478e23591e29cb339646c6828710514b2e1a4851f01be04ba964c7e7258f0da41c94e818f423a02765c37b1d9542761b9909c9d033a045e752c583fa088a8a0c52522424502961c375226d44f601e90728a8f1e847288e59050a20a215dc0ff0a8e0aec89e813e82c305846c652c18b2e1b2295fcbcf0f47025421c42898f460a2295ec00b001e01ea35dc6bb0b014aee111821f257300d484952b7806a00cc151522786de44da86bc64b21ad02be9569227015d4ad62c58168a567001c07952b1854e00e415252af8b860912956c00d000e02ba955c54d06f604fa588c37b16214aa6297843d0a0e12a2953c4ff029d4a96103809f20494a8e0578138a5430dbc2a483930f4a444294fc62b016a091294ec57f0af61c2a084c10922a905ee074817b05514a6e9018760a533068c8aa805f04894a5e2aa876ca4f70d7487b80ed24f52d3e1238b4f04854a56151927903014a4e0cd8244a52309c435e86af20513d563a18f54a51f0dfc933528d8212040c009528ba2ae019412051b98e8246e2944c033006a0aa28abc2470482171c0d750cb86be455a775c52f1dd5023e04790caa50f4004015800d01554a1634a876ea507452403e51958a6e0d748ca5281a01a400409c527f8d0a1834363520586ba03a490246f5870e1bd293ec6bf1ef149ee93c90e30545440e2a6837b1c9e21cc88152798546167c1535143870e450a84fc271213d408e0768f79055209d4811527790fa1d8a93ac3970702056a939c10d248549c602b807aa4df00dc7c2526d8aae053a935ce57105149a61a99252a4cf0d4c1cb52658aae04340a752638b961c1a930c78110f9497e2fe867ea47b16ec91e4e6d9cda0e4a92ec0331edd021e23d8547010d496e906815e900715244015259908220d2730c2011cc2495e02b805b04810a4e1998293043d4206183839702da0c1c1ad832b065a0e04840511da23a0e5a3aec3710eb949561bf8396a4370d6c0bb921aa45b0d6c0bb922ca4a70e0c1cb46c18d821d42928c00d0351480636980fb2401493e0ea81d9037e368a7ebc6d71fad49361a88e58a497121437386af23a947fe1bd854d23fe45a2206c40d0105492666881cd1915491e1ec8cb6a4430dec9105245993607046684e6186b63982921c27105ad452602c9148a48304cc84b51f786a214948fb523f8bce160291ec5bd0ed9485690a8c9aa0ef14cc83b523b97e6)) (q (ReplayFast.packedGroup 6 0x2f2c1e284ab1e024f9c16c93eea7cf1d0c19d83310e7e170c9f386589e034f847808b50a7df077c5d78b7d03d206cc32888331d424fcc202840b17922f3401393eea7e700bc79d4b29898e31e23ccc3370662077c0f48ef105b21d0c3a0934f0b022f242cf8bdb19f22df42638bae8317062c778818b0366077c9f286550e861cfc3cc805527e62ca49fa823127c630729fac1b3031e0abc4234b2986761d04198873f0452090c0c785c3055e1324387479983be07a40c58001036619444198ea106760cc43cc82430b864d3c5e48b3b0b864d3c5e48bcb009e2d4402c81451ed62ca42138bd28f332f2c0278edd16a1062e0ef81e927ca19540c5879927e62f2c0278b50a7e73d9402a8b5c8f330cdc1988798a7e32f9402a8bc48317062c9f4c3370662077c0f4879985b21ef20c5c79903be0cec19882411112062c9f44799866e0cc40ef81e905b200049f286550e860cec39f8799048223c49f48f6504624fac5b553e98e861cfc5a8823327d62f5a3ccc3370662077c0f482d903664f9432888331d42195419d93e9031e211c12190eb0f320fdc5e48bcd27df3ccc5e953eb8b8a19629f4c229066e0cc40ef81e905b2211a84ac3fb21294f9e7808240a7cb07b40d981df03d220c43288c44a7c7170c32c534f8e861d042d085809f6708a432c46518e8614343a0833d0a0613ec3288b810b424c9c2c085a50b8a4f9c42c8cfd1e121c5c7dd8c549e133c246234b818e861cfc7d98bc517c616b481a8ff717da196c5c04fb38e8614343a0833d0a0613ec7d993270b0216942e2934f180a303438b8f08a69f162481a85dd0e2e3142825cc47206a30027d9c59f1f5216b45e98bdb0cd63eca7d4c85919fa3122328c02f0e861cfc9f193e527da19441148bf31f522f249f48ff70b86412a7d4cc25269e1f143fe882f0956304402a873f0b123fdc9e888570cb61c447d48c588ca34fb439f865117c64fac7fb53ed8b5616b45e546518e861cfc9f685c30ca2196c7fb8c10a7db316439f87170bbe4fae32d80c4a7d32f2c5e48bdd0e2e4f429f2c7430e8216842c085a50b864f949f3cbf11f762d8c5f753e590b233f47dd8c48a7c70cec198824327c62f945e58c1d0b6640d467e8bf71f76307a9f1cc530b563c2433290350bb6160c2c38c110e2219949f18055088608c47e087c50ffa20bc25584051f760edc5538c2f08da13a29f1cfbb17b54f8632a8f6517ae112c5e553df98322ffc1ed8b0ca7bb16242c38c088bc310842c685e108cd4f6e0f48082a7b3070402a8f50a7af084c0b353d5809a07041178f5080ff016c01781df00fd4f4e18492549673118c30e8b38927f24fc4a68625127524fe310861f127d4f462c483d91f1143ce14890f2a79f16b42ee527791ce235c12c89289ea316b47a847b18a9a0de43ed863d0f6249da168c33305a14eae1b78517275518c63188738a79b0d3c30f8b38a797150428b8140a7930bb496353c787061da20b5c59502d52c962058b249eaf084c0e58f56a5730a7495c53c586b6396c8f98652a78710642c053c18cce2a229dfc7410e861602919c2af1ef506de91981c3036e322a373c6e70b014ef633689329ec7005c7b153bb808e3d8e0df8070905f16e47b14263884e008c131882e96a7084c5a9416185e20582901d20322a14ee629f887d22a14ede499846112754ed64fd89a9013225a2601c53f180505ae0b583a8a767119449853b19b3a38c41418ddea567003c95953af86aa494a88ec35522393a5674a83a8a75b0d643a84fdf8a4a157474d8828827f49347ef813ea7570d1c6138c07103e209c728878324221c541c953a990ba48429d3c35901f11d9e1c68766a74b146444053a387224d529d0c5bf07954e7e2b18f1f25e54e761bd9134a73702dc89553998a76157a405cf7d0d46202a9cbc349025d46ae03091aaa72b1b5c25c539386f2301a42ac8550dc5472e17f91caa3db0c2c8f64bb983a62ee2685c1c11a151ad61b186b4a2470de48914a7b86ba29ea5afc02516bd4c1e13d9306a7230ce41938222a71f006c6ce406f803201ba3dfc0550f7d3c862f58f208f3f01543cf4b398a2e2ce28b5c06722d54e361ae91e7239a0aaa54ec375153939b61a28e6ca60b049c9824eab86d63aaa89cc53f2272157a9c5c4c707a14e261b7836b06d22a929c3c2a50fd60a8a9c2c34f0e910d361a68130a7070c8416d4e6d9cda04c29bbc59926ed28ae29f85410a7628aa9c0c59d07754dfe29f8541118d3a0e741915887a3019c1e8537d801a001c055512d8b9a16026d9c1d3037236ca01dc03b076921f6896887c9807300c2b05139a27220729bdc53f22a14de60da81cb19254dd620883ad0b014dce86a8410a6cf0dbc39c50f7a5123db27f0c0611fc134161ae90f68903120c682427584ea120248bc91726ce4dcc9ba4917926a24dc8cd8916a13f049484f4fb99f720a8a9bbc03707714dd64a08461126d1c36944870c9fc345b47f090a692731454289893899db084c1088ceca6e711848cd8918a6e3474c2be86c6a6df165c2cd82a4a6cf4d9c49a524f8b320ee2646ce9b0e9100ee01e803a8e3b1df438e429386b60a4a51ac35f1469301e29f8c06837b493c0de81c103ae32320ded24f192a06f4651536d86ba47348f382a6a6d714dc21a53698e3221a29b3c46112794d96138838905ad) (ReplayFast.packedGroup 6 0x1d602389f30b5a132c0f581b31f822d147df8c2d0cde01d414e829b189e2e342c38019167f176c81993ba80eb011c7e085a10b5a064c15787430a1a0cf428184fb0e7e2cfc6289327183a01d43c2878d1e7e20dc41785df09561c443844b3f808e3f047b28b6b269e1d0439e86d31f6e173c5d280631dda2cfc7b1878d106e2d8c2ef8c4f0e224d12776c0470112311c7768b01019e20dc5c6878d10bd43e614e8c489f7f27cc0d984cb0b5a011c0c98b45269e170c7df843f045201d462ac5ad0e821cf439f87850f1a3cfc41b882f018a196c2ef85db0e221b6c2c3903d18a93efe9a785c30b8a3d943a0873d16ba308460a8fb70cde2e7c7df878d106e2d8c2ef8c1f0e2240f614e93449f7f017c0238f6300e22cd400c808921f22e125a2c1b3008e3f044f98f65269e10fc1148fbf106e1e347b192e30b8a170c5a28b5d18422cd47db8089207a2e7a5a2d34f036627cc2d680471f823efc41888370f1a3d8c97185c31e7e064c265833b06521cfc41783ff21ce2d1411186db0dc23b541858adaa5c7439c59f4fbf8366011c7e0934f13e6132c0f590951f7e170c6234fbfa12a011c7e0934f188e17147df50958cd62c027dfd34f087e08a439f85cf018a196c5808c4c9f671d0c19d83310e7e171487582410cb13c06873822293e7132c0f58c4493bb08349a780470b8a30ec61b89cd8cc22a22265c185099607e23a9c7410e7e1c1438384ab055e3c02265cba917e606141948331066e3e842f585bd0bda16ec16c84cb072e1d4a41dc6d718b11d4e4f989cd05da2772265c33706620b642cd8121031e43047d98bcb1842132c255883b0ea53ece1ef833b06520cdc61a87df0942100415382231da93e862cd93be9e033efc4174ba9830a2c6a3bbc4c90e0904863a1874125c5047e08f81210eed1d4e2508c1e87d74d3c2d087430a1a0cf428184fb264e17141f58c510cba38fa1f5d34f0b8a0fac6238bd70b0a011c42b83d521824f842508b8d0ea6313a1f5c65d0cc62f4c61583eb21824f842508b8b0ea631225c9c73d0e221c4c5f784a126a12e46554862f154d2de60238ac9906e1e344284ab5884e0e92551c04710ad21461f39040844f011c3a187410e7e4d3c2c085830b3e2144551879f1752315438c822695471d0439f8aa290a31d0439f885115471e7c62048518e821cfc1f38c0d0f3f1314387469b8b0a19742ec44cb86760cc4121873f17963074159823115462a7c36b8aa4831f30940c5cc1107b62c6a0c2c1b303be07a40c5818f1e021a6c1ea802f06520cdc77888510b424d3c8608fbb09460a9c0c284cb17ca2f2c5648b9e89973bc442884a31f764fb419b833105ae0f5419d83290e7e0f745b484cb0e221c24255879f179a2f9a3cfc71917b62e447d08ba68997170c3cf93ed156a195441884ca956b0ca419b82a717262ad45be8bdb050a27123cfc3370b864fb419882d70de21e7c418865516f22e4e5e28bed27e23f025bccbdf156b01544128fc11749214661283d918211fe625286c68f3f1d0439f87090e1e1c442e184cb8996176234dcf01031e062c1ea81e903be06cc2818509212a4fb4266869b1f661e7c3fc8c249027123427147f987aa0f645ce8bc917c61fe415884b10e2e15ac3e18fa109c6204c5c186e3094a1a0c604479f98420f64606469b8a06142426690c11f761234251869b17e22f745d48b9310b6315234dc329066e0a9c9f6833105ae1a6c5e28b9b17ca2dfc5f780cb0e261e7a34dd3ed0d362e645e58b7d17b60ad4258828515691a6e38b82b30d362e9c5bc8b9f0b0e0a1434188511ef51a6e38b87f90f86204c34d84b11593307c42d8b848d370acc39e8fa115922ad4371869b17214f862d08838a12b01740c583d520f53f165f98acb8e2e316254dc4cb15362ab41278aca9e033c040c54fb39f660f741f18bf69f6730541ec8bfa9e030f549f94bcda0c2088a5b4c5850f33161c624465184ca1f343e88655106a3dfc2ec858717b5132e3328c52831f07b4622418d8e861cfc9f5418b83da062c0c7818d1831063e0c581ed03664f9432a81e917d2077c5e8818f17423cfc39f80550b723dfc7bd882f1f821cec11482af212a12ac7e28c3a831b062c0f681b327ca19540f48be903be2f440c78ba10e821cfc3288b65045e013439d818d00ee169415784cb188119460f681df03d2062c0d993e50caa2fa45e8818f17423adc9f4418f8e861cfc0288ffd05623f042d2818d1f6630ea0c5d3e51e7e19540f481df03660cc419b818b05ae19447b285ad0f322e6c5a58b6917520acc7bd818f173e08c41fd90eb17492da639f8ef1173e01547bf882f1f8208a42558fc517491e662d687430e7e01447fe8fb703223f045f68bf104524f8a328c1df066e0cc40f4818b05ae4f9479f802f0e821cfc5cc865127da2f2c0298f19078a2f74255870f0b864f845eb8b510886015c5e6840b00f91946017805d07f601f20c5c1b303be07a432888331d42062c2d285ad0f324fb20c5c1b327ca19543a0873f03163c047b28191032608a4157909516d21724265c4cb0e1d2da679f81b30caa3f040c982af032208a47b2850d0e82140c27d873f0a124f9c38785c3108e2da29f3c4ab078a211c5ae5095855e07a484a884716a942560d993e50caa01dc4238b6e9e03062c0ef81e927ca3cfc1988337212a)))) (q (q (q (ReplayFast.packedGroup 6 0x17243cf40bd9d3e46fc72f407580ea05fc1ea8ec302fe02f403a81e1030a2c1c60c83e907ce30543ae8bf682ff02f40bf8c248adb0114428417f80ea2b342cf80690b9a27ac0bf8ba903ba07840d987430e7e438456485af159615b22d7c1b300ea07840ee8ba902fe2b342cf89eb0b9a01a48708ac902e2160c00e873d186e2e8402280710f0e3a841d2841f07e626822b6c0690ada2e6c0228aaf206a16bc5f6456d8ada2c743c68837206a16bc6274ac998522f9c6178ac918552b2e32d866b0cca193c62349eb93d62ea405e807503ba07840d98bf717c62ffc566859f18023024564c66b0ad927ae5d480bd00ea07740f081b30e861d042d0934f1eba2b342e58335983a2f9460c8c210cca1c5c87a417f80ea05fc2cf8acd017a306c03a81e1017a05fc2cf8acd183219bc22981850e8614343a084fb066a10d42088bf708422b3c7ae8678866b2ea403a80bd02fe167c56681e1183207745f281b3269e16948e1417f975201d40ee81e1036605fc5658ac90b9a2b349a7858313d60cd433485db106620dc750878d16622c745f1433597fe2e8400e8421008a0cd259ac6690bb620cc41b8ea10f1a2cc45c183f5173927ae03485cd21c126864fa89eb0c4a2682564c17f175202f403a81dd03c206cc5f28ac918312cc600e8f3295972b2c0bf8ba900ea07740d98beb15932b247d44acd8e861d04896417f975201d40ee81e10b4a4d3c0bf8c37036601d40f081dd175216949a7817f159a2cb65f5856d18912b363378acb80ea078461b417f8cda06cc0bf8ab197c62ffc604856d8e322b242ef417f8ada0074210817f0749189e41f90070c4d02f60c280bd1635186e30d882a8ebb01d40ee8329066e0ffc86084a109460a9c3ae40bd817a01d40f08c44817b01d40d987430e8216ac1f080bd0b424d3c7ae85cb15622b345658fc71e112b360d983e121752b2641b878d16392ac603a80bd0e861d042d08f5d03ba2fb42218be721ce2cb45498bea817b01d40ee80bd17e52abe00e8fb0817b2ac405e8c570b12007402481b30e821cf42cf885110d21e1c3888ea10d8e1234510463ba7a23a4c51040bd87c216ac0d980bd0c7620f205ec0bd0ffd18ee5588c0900ea0f842d5804903662abc5ce863b16622b2441b878d00e600645c182a120d52b2642c8c008c77005c31d8c00955f12ac3a0873f1e3230343908aae95630f842d5807503ba06cc5588be3217633f2558c1b300ea07741f0804915922ac2560c7410e7e2aba558c5ab19fa2fca557c5cb0e0901d603a8bde955b00e486249f387ce02245ed8a9b17ba2d8c41988371d421e34510848d13e52a6e3a0873f0e5210fa4f9c01d19f22df401c829b01ee033c7f68b988ffb140c2d084fb0e86143419e932717ba0fa404483ed27c22f6c5be8b63003220dc3c683f500e22e6402084c707991e661ec8cf889971d0439e903c80eb061403a8b1a887f1724262870480eb27cc26580750f823a843cc8a9b13e601d432a8831087e0f840d98799212a4f743fe8b6318911ff64f980750caa20c40d9843f07c216b42ed865b1f121c44023879910c642543fe8e3f0b86412a3fec7430e7e193c3a98c508f33132c4f980750f8a1954418843f07c202243fe882f095642544f981b3155a1e6438889f309961cfc17e90f90e121c4c71f47998eba30ac3cc8fe8955b27cc26581b31f12177c2c3866f21f21d746174aa1a69e16845b4880895371d0439e829d0b3e1b3c2468c11144316241f38fe2887f01d432a88310f8227cc2d684cb03d60b8c0d9832909f6022421f85a1269e2da4404875d07fe105c87382fd06160a6c1838139155a19ac2ec8a211f66170c60f87131841288633585ad06760cc439e873f048619dc54d82310c1e2ac45108aaf154220ac36c869522bd2ab63a1833b0a1a0cf4281833109f6312460d8fb3264e090c62386771c7e199411887131559202640483e921e120263a1850d067a140c27d8c15185e4c9c2e28c31185a1c4c3f0c6650bb110fe265808900ea195441887c50f1a27cc0d993dd087e1f841f483e717f51f862d685db0fc219bc5fd47e1808e410221fc4cb011201d432a88310f823a844f985ad087e0f541f99095183510fe9ee81b318220f9c7f185dd091a1c442b584ea80eb011c4f984cb03d606cc03a83d507d20f9c1f08089101205d4185816d060e10fc5fb8fc10fc110fe023843f0d2f3d947e08696887f16b40238193055e10fc11487410e7e439c7e08a9b1f6639fc60f8c2118362cd4389821511d12a6e3a1850d067a140c27d8c4f183a19dc9938a9b0e263142404cf651f821a5c3ae8bf70fc33ecc602475d882e3b5234bcc2d182a43ac5b0441786760ca478040898e821cf414e872f268901d64f984cb036601d40448c11003a2d12044c1b3099627cc03a841716f2011c0d989f300ea20dc3c68f6310623f047b2843f045230145ac8b3101121a5c7db8b9d00be06347f58bf68d2f30143a1873f27c6303220bd3dd0366011c7e085ad03260abc21f8229212a176c2ee865b0e221a5c5b1875d003a10fc12b822b0366011c7e085ad03264eec3c3878d1d422cec20b8fe28ebb1d0439f8c0d1cfe301234bc73f018a313a20bc73d0e7e1a8434e86970fc2105c40488770eba2b341838ac0968b16243a0873d053a167c3679345091a1c441d38e93279d) (ReplayFast.packedGroup 6 0x71c3a946dd94b629443518a408d4b00bc14d92bd01ed013e409804f0dba196c2da840d030a01d4044840b1822215c5868b150b121c4c2eb883310623a8479f87991e322bd457b8acf155a123435248578dba30442068c45009216d42c48ad5106e1e340ec88509027013c36e8c110112196c2da840d030a01d44098aaf1592162442b848d155a27b458a8ad510623cfc4344ad58cb606140ec85da90d316d443449ed891a162432d85b50e2612442eb88311e7e2bd4434c83d095642da42bcac9081a196c4098075155e02242da818509f614243528acf095227b2352c589030a01d42ba90db0c362c546248bdb1fc63a4c580461b8b121a0c38985d710663a844278a2107421a9430d8b0e9027311428181850da614241de84cd0b6a01d42c488690bae20cc4188ea11e7e3c6442b856b1026288242bc08315ed013e5648c110dba103402785890cb616d40c28bf30e2e215c2eb88311e7e3c6456a923a809f2fcc0c285b50cb63fdc4188f3f1e32162442b8ad5106e1e34027844b175a2ddc58d883d09563f640088ff095ab01d45578ad4809f061403a8c53175a2f7c5578eb51636013c8204ad595962e6242bc05510ad013e03a804900a6013c5788b4b155f00bc2058fae8dbb1b7420681850e861cfc6228c5318221624626866b018a193c11485c727b22f7a53ac1c717bd21a63698a4d01123f1236ecac90cca103436e85751592061403a886915ae02245578ad514ea102c91d4ad78b6a10340c28075149a4f7456a8a750bae102c4198ad7247521a620686dd0aea2b242da86d3030a01d4388886927ba1ccc2eb883315af3a845678ad198ae30443cc8b94959f00e485748698e220ef420686dd15921b4c31585cf0b6a061403a90d9011230445ca8589004e175c41988311d423cfc1d28f19175a0194626842716922c9491d886916352b2e017840b1f9d2b262068c448dbb1d0c3a086dd0b012abe3698fc48dbb1b74330840d0cca30da36ec40d0b3e29342c185b5030a01d436e8c37180231242eb883310623a8479f87991e32112c5c58ba316ce033c02f8fd920de12ac41e8b0e8dbb183c206859f149a160c2da81850dba2abc26c89f0955f1cf456a8ae509a22b7c6228c570d324192526cc450e26315a36ec59f0b0610340c28075188a183c2da873f0bae20c479f88451e32112c3b78683174e2db402f8a4d0dba2b5c31f8a79081608a458a81ad038e2f6a526cad1107a102c58a440d881210324f5c1bf0ea5070e0e18f66881b10344f580750b36063c0c2874306761d041988a4d0b021704121843f17bd29367d085c1037e2f7a4f5c0750b36063c62946978c6618f456b443f846228ea206c075081a2c6a0c2c3d5087e061477189ea831f16ec8744185887e06141ea86972182063a4eec73109d5213628684fb08691a5e21f8185031e21343ef8696909b1a5c2cd83d500ea277430586090b76213452684010cf5293621f89eb830a063a426c0750a1a13ec4268f0d0879277634b807509f614244ee913d1b29277619483370d7e1cc4153484d86760ca411146978d2e10fc0c293df161a30641ef83c918511a5e0c2843f0d2e213458383d907922c0a426c185087e1a5c1f383e107922fda34bcf4b16120f8460a443f87aa105e03a8082879301d420b8f0c830b0f540c2843f079105f603a833b0652088c0be443f80ea4d720c2c1850b5e10fc5ff84cb8b5e16845668bd100ea3c340df89dc887f06141ea83e913d610fc0ec8696887f01d4388843f1e1a4d3c42687170e262e4c2658417185d213628184fb0e86143419e85a1264e01d47868417186110fe38887410e7e1f8421f8c0c8fc31c4438b871317c6132c604469780ea1d0c286833d0a0613ec6088f0d0b4244f49a78ee321820834566932704fe16942e2841f091a293434b8c2d18a2128462786830d52213432a8fb71dae2e9234bd34f0b4a1f840238ee3083e01d4786820d106620c441f86550d2e2a96307865d0c511a5e1de86970a0613ec3a1850d067a16849938e3f1f6e3b5c5d14a4d97a62f5c307865d24b21a6a4f5c18507aa304486084a116d126861598a4c879316bc58683c90b0a2c3a1e4c185160616845668afd269e1714589850309f61d0c286833d264e2c5c1ea85af161a26841e48b0893430f54860848d269e169403a913d04fe198c2508b150e261a0c354884f106607042ec43c980ea3c342d0833b06522f320c2c743067614343a0833d0a060cc427d873f066e06142c483e713422b3499385810b4a17144f5804100ce018c02e83c915ee0b841258af115fa2c5c58982b7046a2a7c55281950c6a1b7481649eb830a0f9c4d08acd07aa0f8c4f58afd0e821d0c2c085c50a0613ec286833d264e2c5c584807506620cdc76b8af705c20adc3aecb1315fa0cec198824303821d724f5c075211926860c283e707aa15ce2cf85750b120cc419b8f97211e0104033806900ba2bdc57e8b0f162a2bc42d68fb31626183c11a8573162e2a6c16b817e8ae71a0c15b85730f8e06523cfc0750101061603a85af030a2c341ea935c8b5f166c090418587ca0f5403a833b066230a40c28a9b18823b5c5d085af1d3e2f4415b8fb31876090c0df875d846228e22d7ca9b06620cdc0f0cec305c106161ea8ed717d201d41988337174202f45e882d7038642620bfc7410e7e)) (q (ReplayFast.packedGroup 6 0x90c01a923b00c640e47f28be10112036458b8b150536186c3518aba87ef01d40d8c02f03610716531862b06760cc41238aed155608cc21141b180ba01ea05ec619017a16bc62240bd982230d405e804f184a0fdc58d40bd8c32071461a8c4d0b0a02f40d88c52844f071c11341b18e861cfc2e286590c9e08a432d81b114ea06144f98227808e3d4205ec1c5186a31342c283f303ae0fcc2e8818500ea0cc419b8bed03b615cc76880bd05ae2e945eb8a49056a089a2b9c5cd0b922f5c5518c50849700bc315818500ea0cec198807f23de2f2c5ae824b046a23d20e2cc350c3207141fbc02f00ba0fdc3cf41c58b4e313432e8585030a071458181d92176176a0d8c5cd00d206c20e2cc350c32169c626865d0b0a061403a82630c6e189457792b9162a15cc7508833206a175c0e287110e26215c58b4573830a01d467c8af5159e0fcc2b94625830a197403a873d0e7e00740ec9035106620d475087d10c4918ee14d91048c6f06142e8923b206a20c44228c350c32169c626865d00ea0cec198863b0d4a18fc1f986368d4b08a41188aed15f918ee0c29035106a1f444198ea1189a197403a873d0e7e0074312c625167518de315863d1d86090c51d462591b62374312863d04c918660278c248a371fc49dd439d837e011c85141d79d863eca0e2c0750382076457e83f726b9013e0e287430e82105c027859b073902163a1833b06621cfc32780c50b8e0902027c417009e01d4042844516ca3ad45e881bf0a362c32042c417009e186422285ab030a01d45b384230b8e07640eb8af116aa40c404290db16de2db45a587131a223c6230cc04f00ea3ad430c81d90a362bf230cc1c1009d146e02b906e88472d940e08b50882f110c629439f80ae065603a906e809f3044027884d030a01d43a187410e7a1cfc0ca8027189a16341cf859b038a10845278a6714d20e942c087ef0b4a17a42dd85bd0bca2994531865f0c32314436a876e873f31340ca802701b6013c426818500ea13ec39e8509073e167c25484170b56108c617849114da297c30e8ecc88473ccc7498422882f30a461f84210922297a1cfcc4d0b1a0654013804f109a061403a87430e821cf439f839f082e30a42108a6714d20e9453186190b021fbc32f85a50caa30ec3b78f5d0b862f4462086df1ef5105e1cf8c4d009e213403a81c5084219a4531439f809e19fa197c443187506560e28075172a43640ca848d009e21340c2832f073e105c21083a11d4220cc62284238b5619a47fb441780ea4364197839f0e861cfc20b8acf053615d48828c37041a19bc7f488350fa2110c62390210cb1105e03a90d918920cbc2468423082e137c26d8beb186e1c64532845714e5108e5f58b0f186e1c6431d439f8b12164461f432f891a01d486c839f08460cbc2c88c488847061403a840f13190cbe0c28b0f009200741978fe2873f166c0c280750e861d0439f8421149e29a426f84d10b02299453085bd107506560ca81c5809e30d2011c023156906565ca819508420e7c0e2440d8886311a1cfc59b0e861d042218c47073b16ec2c041c5884201d40c281c5081a29441ce839f082e01d486c8beb186e31249b48b0e881b01d401c804f077a104420692bd01e510362118075007201ec02b8133088a2c7a0e2c07521b2013c1de81850e7a0a6c62486dd0d4a10420cac075009e21344c7411f8c6a18bc8038a6a809f2b243cc8195009e06140e2840b081a2c6c5f985870b5633f44198831106e3a8479f811e881b07142058195081a48ea08fcc1100921e3439a851b003a047a0e2cac9032a10345f9880f038a48ec31b8bde901f2b243cc819517e61c645758c110ad6161c2d58693009e061403a87350e7a1cfc19b85dd14b6297452a8833106220dc28b9393180e3a8479f878d14760dd41bd8ad10a36292451480391636042403e479995921e642c48c108f330654027818500ea1cd44098833106220dc75086551e7e1e343cc8bef15d230240eb851b162a2abc5d3882515962f6a28dc5ab003a3f8c2b6883d074a11ec2a184150a36203a3ccc04f030a01d42cf90d90f3221446068b8310d2102c581804910bd21a632a87430e821cfc52e85810b96170c5e48c050c7a3dfa428c07521b2167c0c287410e7a2144363848d074e2884013909b15e921463908c58902716ac0ca818500ea1d0439e8c570b3e43643cc85dd0e221b1c2468c1117e62e5401383a70fde1fdc32a878f10262c6c5578bad104a2b2c5ef4813809221423ccc07521b2167c2d58195009e06143a0873d03ae2fc45f18b7f0e42009c363848d074e1fbc79f87991db62b045cd84ab00a60f123ccc5ab077a061403a83310e7e0cdc9f88bc5078a071c2558aff0e122abc16b463780ea2b2a0cac08918ae013c62c8089081a061403a872910ae1e645e8819517122b3c2ba909b0ea606fc586419597fe164442b8bd100aa16e427d873d0e7e142406d849119f212a43f786551e7e204c41785c3095630ec38482af032a18f431b8ae1250a2b8a3ccc72910ae1e645ef48578e821cfc2e582cd0e0d1e660448729030a1cfc3cc8857105e12ac38482af10d2364242bc8570ff521a63e088579d422b42409c7410e7e1c1438384ab059a20bc5e847998e5210340c28075159e0a6c2ba8313059a426c3cc8b0d13d62f423cccb1b17be) (ReplayFast.packedGroup 6 0x1c9487745af871a16ba340cf1f0725199e22b85608ca30e3c8c0463f86a60c2492940bd839a02f231dc41109c518de40e8e4f213918a629784a88c4f0bec9344625a3ea0e5a30dc939233518661b18750892b4b2c40684948c2309f496e45df8a6245ba2d7c649048d16b672b91b48ae70dbc2b945a786ca04e22c6c2fb204d14d629a90ca8ae70d0497892f28ae3360c0df8c888adf115c40d451b8bf619fa279c30b02da0aa2265c36f180d12be40f8e511ef9123e1848396888302dc69b44238846112c2218d16884736dc2228d18884339f45ea441786fe3d22130cf4d04c110362c793d687ef237c43743eb8aaa14420b5c02902d50f261f39246874f09c41ad914687433a0c757439f86aa4c3a1cec35327a50cd61b78392865f1a4c06d91e8858f1cb4364426989220ea2133c58f1ead098e163905484971cec2b786288457016c80f41b1808a06c20e2c58b0bb506c600d86808047011c7b187f1004506561a7861f0a2e1d2a011c58d0045061610a89cc81b31c6477940bd8392376203ac029074d013e5118ad315b62b6429f8fde8003013c61a83c90001013e0008075009e0226202808280df0d447378af8809f00042d0807500de02f456780d9009e132c000934f0b4a061460c8b850b76170400c8c1d01122f2a027c0d900ea00042d080bd159e44f414e806f08a64d3c2d28f0d041a06143a18741009e307c5c2858700320764337811f10122f2c41a88371eba1f443c68c1d04ca2ecc1fa822916ba2e7c165916c809f00042d08acd01b202f40ec87fd00024d3c3378075227a03642d081d90a0613ec3a1850d067a4c9c05e829d00de013c22985a5030a011c0ca80710f1a20dc55040d980ea000489e80bd053a01bc786820d269e16840c28b07162a16bc56685c5161a2bf43378b1301b207043528f52817b01bc000934f0b4201d43a1850d067a140c19884fb066e02f45838aff0b5e2b3499385c5161a2bf416c8b1705661d7205ec06f00024d3c2d081850e861d0405e85c10b9a3d742e5923b066902f6037807500023c34106934f017a132c60c8be5179616ec0ea80472782307205ec06f009e174491d807500023c34106934f18362fac5e985c507d6011c5448c4680df1d0c00087410b4201bc7ae841680df01bc027866f0cce311c00081b1269d01be000934f00de013c05e81b18b7630da037c06f017b013c206406f809e01bc5e9800103b201249a785c3009e06540c280bd2775065600085a1030a01d400c8e3f171621d45678bea817b00049a785c300ea3c3410681850f0a1e243c686551e7e1f4441b8f7b1efe20bc13485df04520bb436d8c5517e101be000934f0b8618ac02785a500ea44f413f8f0d041a16840c2873515ce2bf458b81c100aa21d457f829d159e2c5457a86830e262d8c2c38651106620c4115884f10563cfc35386a9105e147424784af08821844279404f809e2c6c0378001269e06141fb80bd0b8e0e7c042865b032a2d7460c8bcb0b0a4f520cac0bd00ea00041cf934f0b86171c0378185088a2d445b78423105a3f545a540bd832a0e7c05e419587ee307400081b107e201d401e8447032906c603a935d049501be03a8001009e4d3c2d785bb00de06362038082817b11142218b6a80df2c1c2218b12809f013c334807503b2063446b404f800206349a7806f0b8e013c2018bd10cda06fc05e418d8002013c201817d88a619fa037c001009e0fb422984030cf219b405e81d900dd02f603a88d680df0cbc60c404f8002114c9a78185009e16ec33f93bc809f114c33d93bc800318640c680751d3e0abc03485cd0b5e00040c28331066e013c76183d3098e13142688ba105b601bc5c48039053634240be404f809e000405e818503622cc43fb878f0f6906c605e804f0cd218640c68acd0b3e16bc000818503b22ac405e800103b2013c3348619031a2b342c1807515da08a474f818520720b3460687e10b523d4c59a820d0c75063602786190b5e000405e8185036219a42c281c51792011c11388630452063460241c5817a013c0c280010c3216bc0d8866916623a844198b0103b227cc5c041b197fe2f4400e858d0842146c1d2404f8c3216bc00080bd030a300461b801d0b12013c5e9811f838e16b43378b3e809f1d043a18619023e311c2e285810b3e31240008c01003a16bc61b80bd030a01d45768eb50452013c5b3866f008601c43c4878d0fa220dc1338b63072238fc8238b2c823f300430c85af186e162405e8453030a01d439e873f0c56198c2d381b117a62b342cf8c49009e19e47fb8a5714f229dc4198eb109a2047a0d8cc010c3216bc61b8589000206145a0408984620e72027c6190b5e00040ec8c368003013c00085af184900060278001160e02f40278bf7183200bc03a80891796342c0cad27116b9022602d8194800300041fb8b0e800301d40d88089017a114c426818500ea1d0c3a08b0d16262c0c2c286690b8a10842c0859f162a03640e28d0f106620c475088531e660e8400086270ae2098c57e81c11ea208a40c642638b8a3a7c03482af07a612ac26286e3162d071658685ad0b522bf458b80691fca48ec33f8a6281b31c4c38c8b1715362bfa044c0bd07ee2c0c2108b0d0b4e161432f862b08a621340c2807506760cc439e83370a121a94131867915562bbc5318add038a))) (q (q (ReplayFast.packedGroup 6 0x1e343fa83f5172a15ac4ee848d0752107c2138b49026602c20bfc5bf1822017c0008bc1065213ec19b850900ba07bc80f8fad172a0aac62b84a91485043e0188f3a81b31d0c3a08a5680ef2a6c02f40699d862f7a02fc777163601a403b805f188a03640bf800117722f0206cc0011782017c622806900ee1ddc58d80d91d862ee461240d980be316406c8733188a2fcc0008bc10eee2c6c0e78bdf03ee070c52a87c107ce3b7c60881d10fd62e5206cc05f188a01a403b8777163600045e08bb9184a03640fd8e9e81b301dc5f9800117822c6c0e78bdf03ee268202fc06900be31643928a3e80bf01a402f8bf300022f043bb8b1b039e006c3a183370a1203643958c5721561ecc32a81c317be170479081ae81b32fcc51e806900ee1ddc00087430e820ca419b87d1054a2ae455b82b3056a2f7c5d685c1271616046128599031501de5f9871100ee28fc62c87150fa2315a03bc71117e600043a083290e7a1cfc19b8c450e323f1462b870724fe15d425240698eee2c6c0878c4500d201dc6128acd00022f045f9801b039e0abc06c8c570b3a30441f38c4d0b9a4e2c5d6804504cd043e0348077184a173402f8331066e3c0c9c582da80ef01a43bb8bf300022f043a1833b0e820ca419b8077188a17042c085970b324dbc62b818b189a087c1418213150101de5f9800117821ddc58d81cf00360cc419b83e10b1601dc5d682db03621e1c76f8a5f02d101de0008bc10eee2c6c03482d51f8a2ee2034c2af17e600045e087771636073c00d83310e7e0cdc5ef82d905ae40ac6128f7b0f823b7c8558c5714be13240b48ee10b16311202fcbf300022f043bb8b1b039e006c198873f066e017c157807700d22f7c16b810f00ce30947bd87c11dbe42ac62b8ee114be4ad4622406980be2fcc0008bc10eee2c6c0e787430e82140c198873f00c206740348065034e068c0a78c250b02068462283e114ba28ec4f68a2883432fcc0008bc10eee2c6c0e78329066e165c2cc936f18ae062c1418a4080ef0cc419b82d900ca0b6a02fcbf300022f043bb8b1b039e1d0c3a085030a12017c0348065184a2eb403b8c59099a0ad42588a4b158e06840c583e10b021664622407780d2309458d800117821d0439f85cb0e0e1c943888bb91889017e03b8c5900be05fe0bf8c2480bf01dc62c8bdf17e600045e087771636073c3a1873f0b72212c3e28f7f1ffa08a45d6805f16ee08d49f18c5290972f7c2dc807718b22fcc0008bc10eee2c6c0e7801b0e821cfc3fa884b18ae42ac3d986551efe3ff45d6805f09922ddc38782350b86314a425c73d0e7e1c8493f8fd3147e12346088a21188901de5f9800117821ddc58d81cf00362f7c020902f00ed1dde5f9800117820cec2818331066e14240e4877700ae016c02e805916ee09045ef8c25175a0b5c11782b11472316426684b1153d1dde0008bc117e607241948331066e216451e884b0eee1c9439582d9054a079c4c3477797e6216451e884b00022f040e4832909f61cf419b85090fa2315c1528777176e079c80f8a47148a12a47a347778e820cc439f833705b20b5c2de87768fa300043a083290e7a0cdc3e84a3d80022f043a0873d04fe0a0c62b872b2581212e42c800117822fcc0e4832906620e5c3a0873d066e212c51e87d18b2e1f449604a3d947e31645f9800106520cdc62b82a5147a079c5ef871505662ada51fc7410e7e453a51eca3d147e0bb4522484b90b200045e08bf303920ca427d83370a121cac62b82a514c6407c4258b95182212a480b4a638e860cdc2848f2090b32fcc5318a5f10b112967c184a50545297e0008bc10e7a09fc141828118ae2e54390910690b331145318ef1184a16ac0008bc10b162fcc0e48a5f1f76304401483d902d23b7c41988591899297e6228a631de230942d58bf318ae1c6452f4a63988a31642d48fc517e6297e0008bc10b16072452f8edf10661764530c66b1899297e0008bc103a2404c5ca4a578b32160251cc0010e821cfc51c8f770e4a453a52ac331066e1b4c16c8f3c845706cc0008bc1039606d458d822b17bd29466088c4d00022f0419d850d065213ec5a48225087a085c54848c9870a08041388e5d23d604a49c892b70026232496d4a4f87064a5a524c333064a0a8a01ec03d1e1a42248394843839a08444214a2393162654179898680072e3c00143a3803a0e8c03849f380163e924f6d1231c9a1f6a3cec341273d09be137879c93d71b5c8a849cd8aae057246fc519184e3c7c43448758aa21d92434c3450669218e1c4876a907b0df441e485f85f63bda429c53f16e518c61bc863090a30e0c74b484f86fe3a32426d2150ff207646d0484590fa443a41ec2fb214d20d66bd81c9039a06d46d148259e224572409c72b0821203e1ed8e12901b084c626480987ba0fa465447fda6f236723fcc1cb036a073464a47f7800208723f8c23d1ff11fbe18692748fc303dc09c47d18ff20a8a2c6c3530b191ed66d081c11b091e7e31593668f330dd439c475d996a1d746614785a68e45a238bc7170f0a38ec38a8de08f0b1c4c38c8de68e2f379472187171c711d761ec8cd08e974d0c8ab473596ae1ecc5a946e3a6860cfa36fd113072d1b768c591888db7000419d8329043d123e1a9848e8dab0dcc364c0ff010d1aa69db846327651a9e1f08caa8d4b) (ReplayFast.packedGroup 6 0x15ec20e409b89463bd2040c5170a7e301c2af8319191901de28e880a80eb00c41da406985ca4b1a02fc66b27a9015634b8b9080a701dc622805f0e620154029822b036601a40008bc109f614240da8bdf0b8203647d584a909cd015602981b300ee311402f8001178214142e081b517bd014e03b8c4500be1cc403a805f00d2309403b8c4500a607945ef85b90101014e03b8c4500be01a4612805301361664281873f0a12141474785c118b22f7c02a8bad099a12c4538409b80022f0419d83290e7e062c0f7821f189a084c51b407580a601dc6228069184a017c03a85bd10ae2f7c2dc8081013501d60298077188a01a4612805f0a06142462c85b500ea03642668bdf0102043c02ac0550a0a3f542dd8b1b18a60f7c61a8401189a06145a4408180d2309402a805300ee311402f800117821cfc0f78b1b0316006c1ef85990fbe30d48308b951692084404087b30caa06447e0822918a619cc062408180022f043a0873d16be058c62b827f058d01d662c805300ee31140348c2500be02045d6807503ca07bc5ef8b1b03163e7c40b8b9480eb017c0348c2500ee3114029807518b20204198833714de1b6452582e10b82026e282810e810301d40298077188a01a4612805f1e162f7c04d8a6f0db23dec3e08edf00a601dc6228069184a017c040810f9f36062a040c05f000202045e0409b80ee31140348c2500be00045e0833b06520cdc0f78b1b03160f7c2cc8c35203a205c8308c57172a0aac5a4821d050e08445424081a03a205c62b8b5f172901d60348c25077e014e03b8c4500be1cfc02984ab0e6201d45ef81e51582297441d8a5880eb01a46128077188a1d0c3a0808118a616ec03a85810b7600045e087430b3217cc6088735189901d603b8c450102314c2dd8053095601a4612805f00022f043a187410e7a1cfc52d8a5d1f56160462b85830b32304403a87c11ef60abc370870f18b10206040862b030e0cec1988243087d0206315818700ee31143a1833b0e820cc439f824304622aa4317923f154d014e03b8c4500d2309402f809b0102314c2d880530ffe1f1c06c908317bd0366281850901b1014e41783c517be014c7858bac8103026c03b8c4500d2309402f800117821d0c3a085030e7a14242dd808114b63eac2c08c570b06166460880750ff620bc5ef80d99e161334392885680eb00a47508edf00ea1a8c0b44081800202045e0409b80ee31140348c2500be00045e08a53010307940f78bdf163620bc00d87ff0f1e4eea03bc069184a16ac0008bc10b16174402f833b0e820ca439e873f00ee0204394885717be026c58d80d907b230447dd8c57189a087c3358213021e39fc1578f7b0f82195476f8831035e05942ec8b950d3e1a842518a98821f00045e08c4d04260cec194821f17be0cc462982430cee08c453f40d980be0204394885717be01dc0008bc10b1601a461287530b86287c629408181022c6c04dc07700d230941f085ab00022f0404d8a610389026e1f080011782012400d8fb08103316403b805f0102026c0f18082813701a46128bdf00b2017c03b809b01b2218452840d980b200045e0858b0ba23eec62b8a4d16c61efc41980cf1dbe06bc5ca409b80d230941ec810f1821020662c8069184a00045e0833b0652140c19883370a122eb426684b101022f7c17082b7043e31341098a8e810301a4612805f03c6016c529808107b200c46084077800207345e0406980022f0404d8077188a06ec0344077813608ac5ca81b300ee316402f800117820ca419884fb0e7e0cdc28485bf1f56315c155828701b230442548491157e3e9c3988abd0db20784559409b8e861d040bf809b188a16fc52b409b82fe01dc62c805f00022f042e8858b0b52067404d8b95035e3b7c41981a1186a0fa458d8fbb149a19bc2ec41a180be05fc0008bc10b16026c5ca81af1dbe20cc3db884100ee31640eb8c53036210c40d08b48836316a42e88a31149a1a6c62641a180022f042c5841f189a085c552409b80022f040bf8839094615d43b98c4d083e06845a48021042e3ca47cb87b716ee1e4404d41a182fe128c3b9819d086230d41f48b1b00ba21820cec0011782162c0bf807718b2017c28684fb033a06845d681b1035e2e54251877308763f444308133163603d400d90e483631ecc76f865510663edc5b18bdf18ae167456641af80022f0401287410e7a05a45af827f18ae1cbc7c041a182fe01dc62c805f00022f049c584c70aea407441c8c57172a2d8c7728b5e833b114c03b8c590b5200045e081a116363b5c5d680450ad6006c39e873f00e627d44fb89ef0f0e1e3429f8edf106e3c1c9e681c482ff01dc62c8c11033a05fc58d81af036231140e18ed71759070e2b685a900022f042ca80290e7a1e1c3c68ea11dbe20dc03a816916c61774246827f18ae1c4436541b1800206c45e041af82fe2c6c0ce8001178230440d78c4503633e9c5d68045101a2c8a0d7c17f163630d40ce8001178230442ca802900ee31642d4811f0cde3fdc5ef88371cbe1e342638071008a2eb20bfc19d02fe31140d0c05d00022f0482c886118a63ed45a4419d982200045e0819d188a0f9c58d805d20b2314c4308b4920ba17345ef86650462210a0cec001178230442ca802900be0cec1948fa7175a05fc58d83e5186a313410f8b530f76)) (q (ReplayFast.packedGroup 6 0x29a61a391110f4a4f223cdc6db1cb91dc6183928e81bb1a7c0258e7123d221bc06580dd0f0204045e787710f350f4e2e483d294cf0a0c5294a658be219fa1e9c3d31d6e018c15f4a638e6617bc13c85808d5b1ab439985ef25a21602373c6f10dcd2986103928c85d312148ea428984d60ba41444a5f8c8213e239ad0fb08fe156439a82be8a3b1c0428e4a5d8aae46840a7409f813e0296052801294b74e9c0ae4a59833e160252bc64503c1294e2aa847f071e468487d814f0e6b133426890ea8adf14f42b744a7890e0414071901a86cb145c39a87ec82ff0d9429c817f0b4e129c77742bd83120af2528d23d0c050ed61e5912714a10ece1da83b3000e423a528c64510e923ee018805d00f91a8635081c491cb09c437a48d585da1ea23a0c5650b010b2e1a391b484370d4c7b04193856e064a10cc133265603da0d3c2190529022e1c3827106ba048c29980ed1a0a054452888d50596294c35d848123e6028c04e8013043601840d3814f0a06022a10dc38704e21aec8f982d705c2086c46787410117427c04586c50d66160210dc6bb119e09c42de87410f22086c3da42cb94a20d7413880ed1a0a14cc1c381231eaa23943a0909f01160a8c36286b3053a16040d282cb005623ec1708145048a16ec42648fb8b7a2132165c35d0a6603b46828a5104e2048c1c38f5511ca1d0484f808b0d661b142c081a50596120417091d7255d239646a815114a2262a46aca5511aa145c0a88a5106ba34140768533070e09c409188e50d7647cc8e4888504a61d0447b909f0a7a199c045881f0d26394438c48e594a22214091835d070e09c47aa80ed04b21d0472e88868e831d040008831055606d40e686c517be31142e0858091ab29440a98d05070e048c46a825904a6239447d80a31cba0b2c28184811497475c0a742cb85964a32151cd0501da0d7493d82190545022e045838704e20aac01a82191e1a4a3452584a9090215dc27f8013041602ec0a74a558d86227a529cd0505964a340518a5102a21aea165ca53059605145288d0502a20e1c04e808b04821aea529ca511a0a09c41ae927b256e02749464a519a0a03b4138835d05fa48141518001213e022c528928d0901294613882fd240a450c0094a4b84e2124c15582fd21c5291e8e4841c948b08041918277043e2d0c73b4a43948637fc1ed8e1894870f9c1f08df09047208c51147b79c9e21cc3db4a41a482482251fc35525cd28f617682e9138127164e282e513c928ee28b9121221d16560148594947318f439c4a3786121adc07a4a3180724b4a514c32b1cf11de60e68ee9039a05a22cacbb50b2a1de2028c0511fb928860e58c9a943f06fc6454a11972e06fc0e58d0291cf009447341bb8a2e14f422d8eb30fd906e66c081bb1b7606e466741bb83a606ec64b44418c66110236ed1890dba389c1f38ccc836f06dc6d28d8d0372329a4fbc5171d663df24fad11727391d9689d90430ec927be0bb91cc93d702ec05c8013251a4c7a4eec5fd134307e401781f2835b004c1038f69211606b249fc27722e116862d08ace91cf032c3ca48678b763e4a42fc3b7077210be2178429092e144242cc29d2125215e0058007022d086e10d8219059102f605e8d9c8fff1ffc739484b8a8a4e52417c2ff105d172e29785ca830f1d040c348438a7e27aa134c1252439009e013826887930f8c1e442d186560b42420c00120e906c602381b090770d5492a451d871a1472143c00b050d20ce1be885e906300045e042c1870a0b0209bc123026d02be47080ae905f0e14948481785fe482a14ac001052920362aa880c84f309e4348480d85061da2405ce73015247243ffd0d904411fee28b89968fd70e0c8c046818d02157a0ebc1d7103918963128d37045e36fa3e8c73d26351f1e31287388f7f0e3419f47b79d222c42291c5231cd91e460da81cd1b791e3e1b18ff48ef70e141704777870e49ca3b9c47b038910fe17e843e8ea70b943a1c347218e1d222d6c34705e616b43f647359d364e6238cc51724211c5693583928d9f2c4494f91688d3711b433f4697899213a22d3c5390b4d050e31e80b70285189611982311a3507fe0ff88668c2f125c21945cb88d644c22b8c5cb0ae117766c5821119cd172e0e581b5193116e69a492c88a8f39443d0834b0a8e39622d8c46f237516762a8917a86430c8416b44f989f21dac27a85011d460c9430b44f986420cb475184f90c2d15b68678f0483c31bf40f0451f870a08040918361067e09dc73b8459813a028c009445188b2114228ec6490ed912962df9036892b116c22f8932887f065c77b4401927e238c473861d11d50f1622f889a866f156c22f8a1113f50cc628b87388633475c12340ad801a001c05642d5841242a2163cff906250ace29d818a850f0044007936c85071bf437b858084cf0254732422ba45e002c79d41f78a7e144c3bd8f7c83c715449e341e18aaa1d920ebce4f0fb507469cd87da839f1a7c17993a8838b147c06f84948327006c0dc80471656064a0e1c5bd0d1a16020d8c1bf1f8106be5998727236d06862bd82ff04e215f42ba9028833b1bbc633419180c60f320c5c5130abd00169268005179d061e19b873d0652000415186ce80e701cc8198b62830b1c2c7e1870482ff00dc1dd859d0ead05960f59352821f0d4c31240d9879e) (ReplayFast.packedGroup 6 0xe42688939016a05740a58145094e475c00980d100c21b4c10c88a1028e11e41b7849ba27218ac33d84090ced11e654e891885c300e4268893906c2156c170813902ba13dc27a814511422b54447443792a2243c0fb894485c30d8473b82e109a22b5a1b3ca3d13890b8601c84d112720d842ad82e10272057427b84f5028a129c2668af70da60342170c0e301d200e4268893906c2048c2ad815d15fe155c0a591d701a21b4c2668509090a0b847b48ae885c324e406886d301d2015c03082191142051c17085750bca0eec2e784110c56114c89c936715390b861b0812324120c5480491f323624dbc4e4421984e20b820a3c93901a2228442986d906ea3ef489c40d19142132c9c988f280734c742ad803902b9033e5718012807302a406880390aae131c5e3814e80ef156c275403981a201dc0a391c90152134c07b88a10432033c5728039154108662ab814f06ce301c3698ae10999051e03b80d124ca155c8e480a906c246540718ae505a6053c19690251602479a03bc0d100ee014c2ab91c90152156c24d800d000e2f1c52e407781a2499410c89352392036c26880f71142242c1b79139184e18ac41387830c7a01dc0a38eb9054323bc98088fe80ef155c0a78ad5071611e447780771201086606891c90152155c071919515ca053c19690be81ef145c289894681a34c742ad815d0542034407b84d9029647242698ad915ad03de068855b05420574031855b2392155c07b8053093503de0a591c9015214dc1b0812309a20fcc1f68ad7086e080410c850d1d9d03462ad815d1332014c2ad91c915fe0a84054853706c2048c2ab814b154200e448484d3218203dc3f080d115ce133419f86f10e4a463c10089c98cb219da484c0a90542156c8e48aff1542155c4cc80530a6e048c24d855b0aae467c3698057159e11fc57384a30872114c2b1881d104e21cc3c1890913921d742cd8afc93930c44521893526f6272249ac92f125a24ac48a8a3b120d24264918909126e4c0449a4afd8e061bec2c0449b824613ac24d841b1d7526662ad815d23920a841b0812302962bf44cc800101a20cfc100931495ff05140ae4afd854202a44cc931506c23b9a4ccd1c9133203ac10c92e09333134407b42a18ab605740a58999263a0a824ccd1c901c62bfa150d1c901c6156c0ae91950aae0514169814b20ee02a429b836102462a8400082a102da05e4148829b15de2bf47f08f6900ae13ac581899923612c1e661844319b126668e78507099a1b4c2de81bd13312c0e17486d3133206f42018b0293331fec46784cb13312c0e204843896030874150816d05361364041806b208606ac2e0873295ff46548e480a915e92bf683b91c901520d840918179052247cc37384cd09b247f257cc06b2216104257bd11f05a52bd61b0812300c62bd202ac0c500aa38ba01dc36118ca00ea57acf6915e30874577c00124692bae20583ff007d1e3e3c785a68d4f37cc1e486a71bd12ba68ef833e953b0de454e4adf813a2b7a4e4c9db05ca27223f0c4f7090e1f82525c5e90bea1602169c38b1495024e1b08123020a042c0a3814523420b4c7b4809d0125290e6e68ca707b6375a3aeca430eb9086610091c906c20862570c48715c12b5e567931515ad020634f808095cf468c8664ae5821605148d08ae39ed24092570cef523f50306299847f06c2048c03180c1012214440008f7295bf028c8d04add890e155c56dc4cd09b22b6676190eb1d192b5656a84cc95af414407b4ad58da6132a540c011090e4422034c34100d11c1e2bf857b0e0d293e17782b8917344ec8218a4e916f22dc45c8a3b118524f649e84631295242e4a28949128e242c51d891a904b115c4129122923323cc4978a811249214e29f893911e2247448c885308c621f2510ca211b092b4e183927495a30e5418390de959f003c00380f693a7443c4e94acd8246080410c80d10fa11e3e09191e723be080c3e8477b9e2619ea0d2c1a50ef51d3e12889a681a7034c12044f98c9213e48bd84f50e9e1d9a344c6b51775167e739878f0b3e0d8c73b80350402049418c838b21261f4461186891e2643342c0476797761d9a565c6b5016643bc564c6e521ad2b1e15f92a525192b0609282fd02da09c47e18a49228648c410180e300252afe743827c957b0d240984abb815a3daa55cce87266d2ade2a4929a844b048c1b080a923920cfc8798224956b05b47254ab384064a32089d05b02252ac61aa883b040228fc33d867f043e191c0f5859b0c112abe9be8860955b0c0497283231c892aae6258aa98cd6310a51fc39d06fe0d5410087d5147e4b5c33f4aa788de146a18cc38b024a0d6c1009003211246e436d80a71e2647ac18c4aa586b6425c0b680ef1edd2a8e10083610716049480191b924363c4c123831901c647ac139850920290a1e8ca835d04e20bfc2498109050e479c8eb92a4954302a41104a9f84d60ae254dd2a915330eac2744185a3720612548c381091d2a3e205928295130d2c59c4a859d02207a540c63d08ae449253fc53922dd11462a58633016e1f6c763845094f314fc22b84150fb602dc31e912a94eb08049848bfd0c5602d422840d381a629d253bd11b1d36062a53ac065022d29ce22b863d26cd29c622f862f26cd29be22f93cc94db0ddc22f80b7279529ae13882fd2401))))) (q (q (q (q (ReplayFast.packedGroup 6 0x403483782a8917f1554907460d8af2183245dd265242e2972170c2e10ca509e62428278820f49940ad84590266041c49f42798df609e2429c1e91edd19d60b881f485271f54149821e80170d54100839d06fe049428485570fd6214c3de8adb0de246f47428675043e002c0c147ef86aa1fba008c01100164c5452e48a9a5ae088a429d2650de90876837821c908349940ad47c7828a056a330c6611c46199471446618cc219ac71247bf824e3b3a3c7c16d23b23992383c3790f8d1bd61bf83551eea105c37a8e871d0a3d547ae46f586fe08048ab8f75001e2afa373d25720011a3e6dc81bf19991426284868f067d19e68f985808ceb1b9c99891f28cbb105405b8bbc88c7118c31845f58aaa45ea2d3c35b1cc500ee1a3803a8b4713dc842457784a6240a286c35b02da0bf4904925d0a190d9e1b380928a730da41b588f08a3b22244f688828a1b0d6c5fa418b89de062a27dc1790d7a17d42d144cb8a7a105422b844e87ef0fdc88c446188b622a220ec5550a390d9e1d880a708710ad6860822085430d8c27b8ea2852700d47b640a39eb2028a09ac135129104e6713865d1c59028e0518944826b22cc48992fd12a9033e4a489430c6223e2060c8f5126e18c4499402380464d52049c0cf0142004a048cb47112902061708b2e80731cfc10087be8047156c0ae855b00720204091873f0aaa11fc299851101d60d841c7802320ee40ec682809d09a20a4c20e4023807202042ad84d3012602443808555071e048c39f847f0a66144407582b5044a0c4426884c52506030405491c92142128c7628da51bc637346538ce91486008a060c0eb06c2048c060836708e2080405d82430cf2210410f40918aaa048c39f847f0a6614440758a5301220ad2049c55b02ba00e4040809305423412049c47f0a6603ac04940818ab602040ae40d180d62be40d5857507750206265808109f600e42aa873f0246156c15f80d1027243bc27584bd08c202cc150864106ce48241418511062a05e48c28135149111862aa81230a6e02a42358ae708720eb414140d1899600e48ad86cb113a3d648778701044a0342040c55b02ba00e4150808087374d2c44742a18aaa1cfc87780b302ff12f409b408188c2156c01c84fb057e0204275838f06c2048c286853902fe169c1cd8577054243ea2bbc0390b4e14e42ad8473071e1cfc1b0812306ce42f43c79149082216ec80493c48a1b156c01c8461010211cc79590ef016614342538311044a1b2c6f28ddf1eb224f2286c6fd071e1cfc1b0812308f24f141998e5488f31bdc39f847904fa47cc141439b87362b5a27dc0390ab6057426490ee8997156c230815c88f315d42bc857704fa3cc20a0c54102811186328803887370e3c1b08acc86cf184c98b42a18dfa28d480491f2844b089415042b5871e0d8415f8a5d15be080c11140c186c211fc09180c1262a02440a284cd266247cc20e42a186ce272a049c5550e7e048c04080b321de468c0498a81266a0afa149c57723e60edc14984a884ef2cbc3b5422586ce275c17989be810343bc37b8f2b071e1cfc04082010449052e29e8a7682730e3c2aa8361241e1c049328ac1021a3ad410c40d186223792040c38f0e7e02cc8778f2b0dee2cbc10282248073456c450855b0072057201dc36f103a30e441340398102134c44f80d10076020401c849d068e0dbc29f836109961a0436982e301b204e4932810d0dea0b74030833304ee11641114139923607dc48240d985ca222a068c03b0a7e00e424e89250272248c2308561103e394406884d3010100ee4508bc3007600e404081cf093a227c61388270f06207c728836f068e48441c9869317b2036201dc081027200e4269803b0ab6249c4918925073611840a541cf85fe23920a5c4711bf9051e22b8892827b0ad4446413989b2020208fc88505e2222a06cc88d05d62212068c927125a3df44834081810200e42ad849d01a249940ae40d1914222748cd89152756247a051c9510d46243a040c0a300c600e4091855b010211fc299815d0aae1344029851101220362040c55b09d6028c1ea8039093a0d8409184c507da0fec1fc83f301a21b2c45080810a7e157c40e882710e61e0c09c8201027a10dc7ac8a4d0e2e38c47028e3919b6098c2c4801d023e370209ec8a10d96242c188871712a207dc48741398a1a448c15040d1814600e424e80b501a2018c25384590296028c1fd83ed027205dc074803e827300e424e80b501a2129c05183f307f2131c2ab806306c20b4c7b4813d027213ec84f88a1028e14349c486750c5644e209ec039093a02d406884a715ea028a068d37f0abe207440f8e4f1ca203448c98b11125d034645f88bb11862f5446240a38146014c05a855b00721274275847f01a211e4040813d0da627342664081839e132c496892b0102241a0e7c92f12aa254c0e7891288f314cc23f805300720d84091855b02ba155c2888091083a0b86102822281a314cc23f8123207634140ae809d15be155c04584cd0a221c1c52340a3816a156c01c84d112720b84051813d08f204cc0ae8939114214fc2af88270f06155c06884cd090e475c286836f05421f8631e91388a1b14fc4938925104a23ca068c8a10da612f406884cb23ae362449a413d81f62b7c09e88bb118623149d588c688f3156c170809d0146) (ReplayFast.packedGroup 6 0xbec365889d05c23d640a88e41018625041198d38872b008c04081d7110a03dc0679043117206ac35493510b820e5438b88ff08f2254a1cac0cf0102008c45c916d072a199412a894083af008c1aa92f900461fac067808122da06a426c800d000e075c1c08a5c819f156c541808100460d5406783c7263a11cc19b84fb08c615c43618625088217a497d4625a0a64b8499e87fc8bd3499422044fb870613ea2b8c46300ee0cdc2ad84730c6236e420781c11c4d0f1e0118355078e0e5c1c18381018a030c47b43c7878e033c2ad8a830102008c1ca84fb08c6134437144fb8aaa3cac484876a878f008c1aa80f7078e0e5c1c18381018a030c3128940878f03dc067855b1506020401183c720a613ec2c6890922ce189447888ff2336240a27dc081078e414c067802305c20c4c99681511e56472422043c78ab62a0c06780230102221437180f70c620f1c204868f09f61634484916708be1aa227dc6cb113a0b847ac91c9146215c21e3c0230102033c44280f70ab62a0c92283c70b1a24248b386a911120f1446043c78d9622747ac81d91c71033e040802306aa156c3f580cf0d6e4c742f48473066e0e040a88397091e28dc198c0911a99033e01187eb018a0d5497c8081019e414c31288fd11e2240c480837508be18bc19840cf80461fac062808108c61b8c1e38631219a1344067924b09f61602318c55b08e60cdc34740cf81ee228429f86fd08a6033c2b08e9b0c611bf61e2868e8dc7156c041849508ea1a3a318c89f1efa222a231c631263a235c46588d111ba14542314665a4ca494445d45e98ab6056c405833712721bc22e7c90d0fda25321e3c3c70bd2173a318c8d7119623743fd847988be18c20ebc0f7128212542b181d7116909f61bc88f08103008c1aa855b25ca02049709315018604942ab838102a2203c42393a50fde11e407880c50dc613440118355072e0b8c972855b092a11d413e86a91c5e158c8cf8fbd0cca2084369871c8dc7156c37146a9923a253c8cd894a85c303d404888c68103156c01182e1101e1aa404084d10ab603d4371c091118e4c7423983371a9911e6407835525ca15541c187690ed6056c541801108f10b862ad8023101e1aa4040835525ca05441708441263a13442434441818a0cdc220448781ee1eda170c12306aa1cfc2aa83830ed21dac37e86e3090e0b8247bc6251111231e365889d117b3d646a847b7a6fe228444e855f2336220c40e87b711e11aa626c80808407231c19b86f08103008c2ad849508ea34c4040838121f9020635480810ab6008c24a84751a6243f46988557029e080c2638e2f0896384a407c35521011aa60118355061a0e5c1c0855b092a11d423bd0fd1a61020604086a900460d5448c916708820e041cb8023128e02040f78077091a156c23b86a903d236741ca81b3041a155c0a7805900fa00c4263892281031aa4011835501020e5c1c18381117902062ad8a83128e1aa40118355072a203c0ad807708fe14cc04088bd818a11063788515127623dc22088bc810315543b4876b07d6434c040480f80460e54183855b15061aa41aa92e50aae05440a793a5020a1b8c0608961101e3b8c1104961901e3b8c01b8f6e901f1aa42ad8477199a37f4263880e928f1aa401183550fd60c341cb83810de2231e49c86b709391bc645a89410de218c453c893a918318c445048b5918222d431888c6914b229445889f7115524469cb8910928323f445a8e4912051bc64a788c708a225022e7c6f10b9d0b8609b82e0832716dc0c949458db61f54050837f04020d54092831901760cfc52292fa928707640df8dbc820f0dfc1008107062624fe36d9112927b07640e58da0926f07747fa493584021b6c1314933824a20ec1bf82010dbe0c4a163c83b06fe0d547ba84170b8e436c36d926d04022a0c0ad82c1058e472247ac961109e45d493148e5860e0d54100816f1d120dfc7ba841711ca171c0ee9305121e160210ec20124ae0872124c83b060e0d54972837f2662092447a46e7860e08041aa93312606088a10ec2010dce0872496c641101921662e1835525f6130c0bc86f70c821602049c3550aae0e04932814f00224bec0858093014e447a214c52f085210ac1108859217212a2495c66b1c591b8e3b484790ed509f60318ec31f2e16fc371807d000207d2101c35502a22b4c1c080110aae0494972891509864c8413e86db25ee47cc19f8659040617148d0919e922b0d541c080110aae049497287691d8a4cc423c91f325ee203494185f30ce91c0e0de891510991bee1aa92e10cee4b4c7b746e386aa018c7cb8f690afa1b8a162c6fb0e060b12493ce2f19de4d5c71342a185421332492c151024a0d54795890925f619047b78179101920b66dc8e131ada389c71981c11059248e6fe8e271f0e384a36fc6db06aa1b7a484c355018a1cfc1c1839712120c4c1029112901b0e0c406490b870619040ad890b101924661aa80c507060e5c48481e9121d130e73f85c3098524561ca81a6921f081410f490b9d8a19d2429c02b10a5195e0128657081924260628b2f0491241e75187510a62466247cc1a3148a000c19f410786aa105c73b81a3020d23d61bf820106aa0c4c13e8e87109e2d3c988429384020d5414948e5882e458c04942c5858a19e21f5c73f07d5231627a8fc89187)) (q (ReplayFast.packedGroup 6 0x2b148ac8a8c8047041c4d98107111e008c09a41078046041c0b7817f933601544dd416f804605ae4478137849e221a09ac24f11c504b64cd8eaf12b9041e8ad9354819b0d7c36040978e6e046c20a853d0a2a0fdc333881d103e1f4c3d08e51179e49343f68829012e033407086950f2e11f2068c3791471020629f884480ab14f440d401183e641ec0fc400b804600441aa837f072e08042ad8a8301024c740058f2b25ca4be42c6893521660b1c427815b0f8e155c4a282e11d0a11fc16280d08017020498e80230022156c541837f04020d5400585f521421f540ad80a701421b6c36f821f0aae468452e82d300aa06a40bf88a080ab0d541bf83970e522b72005c081004600441aa82010ab6002c02a880f216624cc0ad40558ab60044040820100aa42fc0ad40558ab6008c008835506fe0e5c040800b062623943de8e89040205bc5418509263a155c02a91d7260a23d4068c4cd09a22b62005c35504024ba4859800b02b5020601180110ab62a0c1aa837f072e02042fa80d1265e4b94083812d02d5034600880230ab62a0c1bf82010dbe034400880810bea008c1aa837f072e156c09b80b503ae056c53f813483af008c008835506fe0e5c068812d026f0c4c1aa8937082d034600880230ab62a0c1aa839d25d203440968eff26760dfc10083550db6087c868833e825b054414940d180220204011839d06aa4ba42ad8a8306fe0e5c1008f75082e455c323800703ae140c19f812d043d020601180110ab62a0c1aa837f072e08041148391041a0204972821d08e60cdc61a833f04c60b241618db90d1e38cc6b6826100a1020601180110ab62a0c1aa837f072e080423983370102203c14a821d1b3a33340e588848103008c00881370f7a02d42ad8a8301a20d541bf839704020c4c0408eff049200e43e881348103008c1aa801104020dfc28483370ab611cc1cb855702a2080c61a833f0dce133456c84d10101080e1aa837f072e1da43738038826f008c008855b15060dfc10086df082e3dd42e380d106aa0dfc1cb82010a120c4c0ee8ee7121e193c39f85550ed200e409b86e681a30d541bf83970fd60c2497486f500163bfc06841d786fe0c24974850921b63a7c39484cc8357080447c41a988fe04942ab91d7067e09ec3df9345085905fe9d2889d0122466c7ac891f23d2229a0b5c37f1142220c91081a31ed61f5209ac49d113e228445b837b028e0502096d33922ad03461bf820106aa1f5436d8ab9169d030608687010e69024e593939081034e9435480d10a7e157c40e881f10e61e84961890512364b2c453405586aa03dc44e853d0abe207c72885cf08be054407b855f103e1e8404888a51d022442008c0230102156c0088055026a11fc39f85551e36056c09b8d0480ab00440118055010211fc2ad8093026a0d5439f85551e36494c795892d02b60c4c0b881370441024e26980808023020426880230702004402a80c10ab6155c0408151024a024c096805325c20d542c68847072e0c24407847f0dbe3da4031919f098619ec23884291dd504b604992e1004601541aa8381072e0304184855b101e00442c6827f0aae02040a8812508fe1234106873f1e361da4496892510b20ebc362841f0a5e3bac11084a90852025406d93a502d6118409687a1103e14f42af416b9b3a05ac6fe4093804601541aa8381072e030418480110b1a156c407817f0aae02040a893a5029e042c04981a908a60d9c48b409386aa0e041cb83090aae3c6c4968093242611c433f41a9914206ac3838c0311fe1b6447840c1804602040a893a50bbe134c0608f2b114214fc2af881d103e21cc7289123035103062ad802300aa02042698151274a0d541c083970bbe0c4c06088a10a7e06ac2af9139103e394431e81a991fe24048b988ee81a3254c4a4891311660a2449040818102008c2ad80d10b1a06a40eb815b14fe121a0ebc02300aa05449d2855b01a216340d48081114213ac24d81ab86ea09f20d4c023091e0e040d440d181a206a604081358a3a2282068c55b0102008c02a835502a203d404880d1026a4c7430c8907219213ac1aa8381072e05440d483131082196437d41a98cb24bfa09ac1350d9622f421b40d180460d541c0839702a20c3497c817f00460d541cb80d10e5e1862068c08101a105fe8b6866481a302449d281351a7e222411682312271033e017802d149248b2040c0550046155478d892d07061da4795835524a61fac39f855b01a20c4c0bc8221019e008c02a80d10ab60e0c2aa8f1b125a0d5492987eb1e560c4c0bc822101022a0c3b4888509d613242f882bf20a61c0a068c02300aa155478d892d07061da439f855b02e2088406080cf82fe056a060c5551e3624b40b882210be6203c795835524a60544485885325da2452040c5551e561d9202ac02306aa015404085311d45020602a931d066e156c2398081019e2bb449c80c101a23cac2f486f11dba48e42ab82a081a32bb48b69145035213ac003806501a1030602a931d12720cdc2ad84730102033c57680230fd61ad410183810cca414c97091ab0776136435380c080ab02040678aed03ae134c0d58f2b09a2156c305808300a906ae011808115da156c8a288b9035613442e08055892a11d402a8e13199a0f8471341d780460d540eb83951e560df41cb80c501ee) (ReplayFast.packedGroup 6 0x220c26c819d06363b140b88667044207d4056886088ab2224197813b114215440ce90fd111a1154270889088ab105422a861881b30d1c3a492c70d262f6406c432f865e1ad62d688888a1b27b4444432f8a1a452c35a86b102db0d1c1b7889d1106054c440820311160d6c0b6934910ee1f9c89a93c910d2225c44682e324ca09c47dc832e8d6b222444f8521068e3aac44e87ed17aa1d2444588950d26469c552450d911214342d646ad85d6275a2d6c2531109143644485ad2296227c1b5850d09b2220444e888d04060bb4116816d111514361b584d90a1916b609d81590d621484356889d111a16b4176888b0e861a4c52046b1a296227a356c88902761ab40ac450d91022274101850d11151ab68a586ad0d6214841a387db0f56394444e8bd50fda1d2444a91ad11151ac62298a1d0aa20e2420a854b0ed618ac0e846ad8276030c87e86671a621aa622a88908d2b265c17589d8865f05b4732878f065e2922344d0cf18cd127e44c80c10526224c24f888e8ccf11bc975466589ae1b8444b449f910e127c12c88850ad6497a329d33b0f71127e443849f0b3a228444e86530cbb22041d0889e8ca70d0c12c88850c62136224fc887093e1884329889d01320dbc0ac82591102221429182e305da0bcc446888b032e1dda329c153110618841a1889d0c4a18c631887e526024f244458a6b111918c672788730ebe1b3c36c81971119127e44388970c42456c1b7889d093e2202312c259110918862ce88a08b9f173c1e546198cba3b24376889685831b244d24293911e04dc444426384020dfc1aa873d14fe45bc131861924aa13f414986df26064aec1608ad0884b10943a6449f9d5e498489a40c191320304295849f0c3b226c44785e984ba221a1cac317072a0c522e7c1910a6116e6447889d114215cc4454571906a22122b6c6330c5e26f2298c5c51d86091217aca2305121b4417a89e48a13499444b449fa2960302228c88904ae223a060c89911260304228889f093e26a41d0815712d1127e30e8157016233d404cc8810132221a228c893113613ec24f84511111127e24f84fb82aa220a24fc89f093e4b3c0ab8880893f04ec45081571076024c100837f06aa1cfc0f1803905921a3411180ad26062aec3a540c1913e226444780c1093d0d86065800484071a7c179820281830304449426782460d8401c40c19136095c27d82670a1203044444509868e41c443787811106221c757850382a62202060c4fb068e41c4437878110ca2004290873f110604940a9825f1cba2204442812f012229d40608543112d099e12b88830546221c444834720e221c43c1861d0402054c1a3825f111a220444292c701b2099c8fb44fb868e41c4438878304ae1cfc12e82cb110e0b8c44484fb111a06740eb889d05e6222a27dc8710f062194727909d2792225c8c1889c89b3054c441449f9142226c44f888f11260d1c838886510e6489a24dca0d143a48dc4ec420ba1de082c385448798163b148f6447d8a2e4ca222bca5f146a15d422b40cd819a433a22bc6450ad90e06877855906b21cf41c08125243e2fe43448acb040a47cc9d690dd26810af63ec82bc841702cc3208c0b21de0e3c092873f0d0a1a3430c833f041644bc22b43678dde3e448e582ff0c82191435684e2854b3d7c154429f86b604941c382ff04e2124c95882a523e647c414f86f306cd11e61c780d3057d118e0c28461811e082c22bc8e1057d110659786530b8e20ca20ec023112d0f1e1ad82010fee09a21b3cab3093d0c1613882fd240a4a3472241ab860a065c4ee89eb17fa298496f409d84020e1c1b081231cee087c36d809d03560cfc12080bb14890cf640b833d06cd037631791fe80ab39c44328e4f2556037458840239126051c011805508820a8e12e889a8047008c2fa83c70882015429e82a31036207c41387a10f063abc44088a106860cd444f888d05da0b9444e920d11150f1e1e3851500461074086844100aa14f415188270f0622841a193b9066a1b4c12c82e322fa2212220c88f078e002c0a8853d0546207c3d088871d5e220221fc25d12e50f1e1e38882886f206c4cb442d93563abc4b5442993523abc4b443c78ab60f1c0058541110e051c40d889e87e3191c94943c7a2b6056a1ddc7eb02b90e561c28f60800300040d5437585fe42421b3c2ff03ad0d8e76a81f482ff14fc43e875a8047008c449412d869e29da068c63d08b61ce2011c1470045025e0a8888080ab002c4434023825a008c005817e804704b404b80230fd6002c068895500aa23b204bc023012e054429e82a3103a393c3ed8882812f002c09684ab012e23a44a883a1115d025e44f809711010d164c1915912e50b1e30e86211359037e4ac899101be261a096c45722b6002c1638515114214fc2b0881f0f4204b4068c51501a10b1e22b80230aaa0e0c3b486d30fd60d642b188210efa4eb4929869305c61c6c44e42c586b62b02161c51514e50a8e28a8666853f0a7c57742a18a7a29ba144c391104509f619982a284370df410d426386c639da130c00b112d09261f888fa8467015c8004231870a10fa0d0c3850341009e2c88026845b0d142dc4203868a1c52012c0250f29075e1ad88c88353145c0d4416f94be05ba0d4c3470d0105be1af86b10ea1008e4498457004504d68ac899e820f))) (q (q (ReplayFast.packedGroup 6 0x7f60fe8237000a115c31f855b06be056a1e1c5790aea1c3a1afc3c306a64be41af82b3103a393c43983f712ee35544c2447d878a158222bc1fd0b1a115a231c9831cce255a230c517113d0d7e1af897c88af08dc2558005067a220c1fb8e4f103a227c28b939888ab12749cc4441878a158a210c2b30a76157c28b8a0487ef427444643c386120d4c93e832b072d0dae4e5923713d10d9e28a836a86c3273c91b89fe86bf274491b8a0686a31d3c5044237846e225a137c8b11156228c09688ae846f0be40fe8889000a08dc002888906be008c9d383770ab6155478d892d04de03dc1a84237846e0d7e4f688a0846f008c2ad815b046e14dc54185550fd60e0c08f4351816e2a2a17cc0051105052e4b9898312fa052c4c2426f8a5e1b141d78ead01da056a136c35304d9012e1a88541151644042af8e9d0095083e28b851912d904be32084550b0103f61b683470a82047428b8737056606a4880881d103e096407f80fd1ca20be438c847d0fba1a64107826e8097012c1b0812e857b3cac1b3426d860e494a11bc1230e7e110445f41fd800a2f0a0c4c35f01f10016002888882970d3c2104005800a222a06cd1cd2529033628383f6812f05d49b14005812e03640a582610a76002c0a88a9106a60e3c092855b016643bc56984570c56170c36983d3019a4ebc0c282fb208a07f444e889f11022234442873706a2046c6098371031229dc40e881f057a36c43e487a104da0f0c002823687ef14bc54c84a88297052c0118a9106a60e3c09280b321de170c0c286150b1a11820a5c559274e0544548873f024a02cc877814b08822cbc1e28613253a3bac44e889f11020fdc44a414ba1de02cc9d3815115220d4c320858d08c6121c44e889f112a07440a54487a1de02cc320828306a615641c7873f024a0e5c2978eeb08fe1b141d791c71ff212a2237c46b14c9118e2e1838f024a118a220c4410c2a086a214c42913f5117e0588cef0ac24ed404c881f12c6268c7c789fc81b303644474457871e049405990ef165e170c1028184820f207440f88731ca235540838ac2884314fc53b40978842036404b444f828a1202213c6d71139025e04b888e832b22b44588195114510966aa89ca884322841bc863d0a3244e2176c3b1075e299a162c45f144904de75789a6819b2fe406641038206120206cc88911160b1406c81370016225c29d93a305da105612b889a85db033436182ed11262284412889486d71b5c603433d8ab61b0c27242ed8152472490487fe85d700ac7c242c581b24e8c09b800b112e14ec1b5889d113e4eac0d488a105ee221417682c51119036606c829f872211420e7c6bf01da13ca06cc0d9113e2fe4445417d8ab6496a06cc0d91112222c0e7881f1ca21c64349817c839f073c44b82b3112a1afc0bec29f026d036644d888d1116036418d865102fa0bac4448137090e22120bec8970a7617bc1a38517258e1fa43f1817d0ac10366444833d05d6228409b851704c2355443b887f1ca21e0c06c8884867b0da41a38517258e1f943f488730fc6228429f87610ac218ac229867a865f1bfc37c832188723bec1d793c284170c8c83641198b861602066c0cd06be02cc08c864504150c7629883ce85ab0c8c19042bd863e1f5c52742b9887210ec1d8841b00250abe1c692ef02de03e419182af21ae0b542c042af8d563c520b7c57b0c9a1d9a08cca5702dd033652f8457019a04620b8c5f702e207ea144c47b0d41093634f834b13e908b637089d683a30d441a7895a83470dbc21091348263150c8bf411f8ed61da480c85c3165e1c2c25e91a2818346f42f18676807b030444c803d023e05540988883229616740ab88a1113e05b696788808263224c0aa8131265e05b44418889111a19943d8416d89f64cbc0aa8889114222343ed81e3275e1fac1cf87ad0da60b8c79b82bd110904c60aa81570a3a13ec8a5889f110205b444e813b1112228444690fd02620ddc78e81e3275e1f6c183862b0da60b8c3d787ad110a1f2c3ec818905720c7411b416d8b1a2274098c3510a422224450888b1e3a1a7c20a854b0fb618ac3d581d10f4239442128130823f224c443803d1132055c295865c80df2224443824d110900f644c80c1093e0cbc4478893229605b4310836f03460a2444f811f1106054c446888511020bac0378523045a0254213803d21120c3c6e6411fa296227c10082af070a0cf408f8549082a0d1c290836f0e220e4c94d87e50fce18ac31a863910e6200472885b1048e45449949211016a1a0c311867b08a6113c448882b077e2152144c62104021ac41448549111a11bc1728ab5111511be1a3929b0c5647e2144c1ab1105068e0b686210346223491b84d7112d068e310813b070a48840d181590db6147a101c20305d63b62101c98905e226fa0b6c0930d6218841b7828902da2274441888502a60bdc440852304060254844888a82db024c358862102da0a262a6846f05122234534889c851308041c28ecb0fca0a24165446f913a0d1c31842898f360a22197c32f112511562f7867e865f0cbc44741c58d460712197c8990182127c44485ad1112136422a832f06de452c44f88830a42497c229846f112210542a4863d2246200c43b887b10fe02d4728877f0f06113406c83bf0a12223226cc50d08ab0cbc22a85fd1142) (ReplayFast.packedGroup 6 0x3dc44b853b0abe2074439888f0546045a137c27f03fa09bc0c2c27f03fa0e2c092818506ba0c1410080a915e24722182c305030903661ae80b90176479c06c430582a2035606a888e82930ccc192814884d30ccc19292b0845b279c50e869511bd061613f81fd0716156c0b9d26702bd05269b791d2827b41bc9114117933a35544d74109884a27a206ac5e924ed033644d88a1112a2234448851308ca1e62058c173244502be4408e67113d00fe7b8822d143500d601f84ab0ab602c406a8035015e02c40a8827f03fa302c01f853b02121b0c24e8147019a158202fc3f106ba017c12082470c863d74362902282132234450861b113902be058803f0956156c05780d581161392027c30504e20d74084804e815f02c401a818904fe07f40a88c0b007e12ac2ad8709015e302c21080cd903a21cc44788a110862272058c27f03fa00d4605803f071604942ad815f0b1a03340a380d5016212ac38488930ac6026440f8cf70f423dc421640d584021b7a066c03f04fe07f401a8c0b0ab6057c2c684ab0e1209fc0fe855b069a02be13a809709d1027e1df8890812f11ac237877a80bf0ccc04b8d12809f479c94a4035807e12ac13f81fd0ab600d43b8804f016a02e405d805f066e11cc19e845502be051440e835d060a35b440081850e1238cc2588e1309961294686866113f5017e13f81fd006a1dc4027803f0956156c02f815f232a475c24084e480bf0514027c27f03fa00d401f84ab024a156c1d2835d07d60fdc2998d0501da013c39f8559016643bc15f82c50072192c32691b7015e1c2c8a686b30199013e1d283f71a0a09fc0fe803507d600fc255838b0ab61c240278481067609a402f809f066e11cc7198d6d0962384a02fc19900f201aa027c3f7007e12ac13f81fd006a0e941f58d0506ba013c73480ae809f09fc01a81b307ee123401f84ab0ab613a41ea83ab00be07f41c583a507d6010c38482750676013a02fc8310b2a3042027c27f03fa04941c5835d1eaa00fc255855b09d2013c1d583d5029203b4299848d0366045c208922f01aa12a436285810b4a066c21483c51c5a37f4713805f1b71045e255855b09d20eac1ea841f1a0a14cc24681b3081610ac2888483022e010444d813d0cd637fc1d18cd08853349c6998d3519f619ac766405f8b12017a1fbc34d007d0fae8268304874b09fc0fe803504df1dc49aa42698956156c274413d99ae0e8c700404f8bda17e42c04035809e054409e814504fe07f405d803f0956156c0d78d050116120418a91d708b2027c01a833708e636744478ddf039217a44c94185871604940c280b2827b013c0a8803f095609fc0fe838b0ab609bc15f814f069a40ec04583150e1209a419b84731c6635b409e8dde84d309fc0fe831504fa455c00382471d0a1b0c83b82690302114c15486930ac6207440f88731ca2223c38c8a1d244e285a1a6c4ab035d0cee7588457048909be01f84ab0ab609fc0fe804f02a213941ae838b024a40ec0458315008609f493c8f550482129c12342698a0212ac2ad91e509d1065624e83370ac2207c3d08269085207440ca4269893a0cdc2b0881f0f423944214819520e20a844d14195893a287453889e6809f013c9aa4185a1de08f43268184809f0d4c13f81fd07160e5c092804f040224fa027c26906a609fc0fe838b032a051405d8397007e14ec2ad826f0902475c1078441078a207c0278095067612ac274852f01de0d3457582b8869b03bc14e8a9a84d300fc255833c835f156c272419586a609fc0fe838b072e163401f84ab032a1cfc87782bf058a3b040d791b72452215c1348181109a221219dc47308bd06562c6833b007d013e72887a1274a013c0ca426f89b209ba19dc53b274a157c40e887311420bb66aa888c858b0ccc1388478851f0264449428da32a057a137c2b318260b142b140d3919a355446e407786a628bc10d885680870ccc069403f912e0fdc13f81fd00860d4c1c581250ab6155c01180770a5e49543b8858d04de02ec0a284d10902020c8eb80ef07623ab436286b3051e0a747898f55007e1604146867d1da63a3c8cf428d8716049421584990cee0cec915426f8a5e155c1c5812524da1344085808322ae0cec1038eeb14ba03bc1d88ead0d8a1acc14e8f13007e09142158f0b0cf901de2ad84eb00860fdc0a88023274e01dc005867f144e14f42af881f0f42100c137407780ee008a137c439012a09ba03bc46b00ed09be137804f979e0d344754043883a225c13083f706a609fc0fe838b024a156c0a884870a12010c05c850d0a5e134424a87710106013c39f916721de0bb4325823d05060cfc93a86c5051a3ab2027c27f03fa1344305852f0ab6389c0a2848123ae03bc1d88ead0dba1a4c027898d0baa27c2176c47f024a14bc1f5841905d9010e2848557083e0fdc13f81fd071604942ad926d09e613443b880530106182c24a8eeb199a389c698841b0086297400a83b10d2e131c3ae8dfd1c66384c2c483a50b6a1fca279c3f7090e054413084f28a1b0544279c3c509e5142624383f702a2156c28484d108e91426130845309e7158c26cc81f1ca2227c44e889503a2446a253d1b91eb9127e443825b1135121e9d383f688af09047438e850b8a344a1fbc27f03fa156c44b802306bf057c11bc38b094e46548eb92a514b9)) (q (ReplayFast.packedGroup 6 0x9fc0fe86930d7a1ae4357849d0ac22074439807900e6435c059407986162ff40cb823113d61c7c4d04077805e034c29e855b08e60cdc01a802d061609fc0fe8333064a081c03b91d9054e07b4042807922921dc48f3815e810b023c330889a80f309fc0fe820901a600b401a830b066e008c29e807723b200bc0ef832506660a9c103838b0ab6091432781a1175e053c27184f50ac601e4865881f23ce02ba03bc27f03fa082406980350d261af435c86af105e12746898561103a21cc0b7807381a6008c44b8073022d013e1ed8890805f034c13f81fd006a008c016855b08e60c2c0278077005e40dc1828084817b00b413f877103f90216011855b017901de13f81fd024a0e2c01a80d3004600b42ad824704822ff40cc808501820afc470807710ae4d340af40c184fe07f401191a90c56156c239830b017a180406640bd83f6435431d404f84fe07f40168771030d00be0cd85eb03f100b6017827f03fa00d40168c0b01a60e2c0a3804f05fe398405e404f805a05d4017827f03fa0e2c461804f24ad00be069803504fe07f4016839d1816156c01782ff028e02f4551815e817b008c13f81fd073a225c442807b093a0424443407b84fe07f41ce817c805f034c011803504fe07f4016838b0ab600bc0a3817501d203040a4807b110a02f42fd84e2817b008c05e937302e505260a4817e818309fc0fe80e9006a156c23880c10bf605fa074c0bb01720d6c55190f71dce27bc1e340c184fe07f401a839d071604949aa835d01b203a48dc849302f63c4c06041098a76158440e887304b204220bfc201011e19da0bac0d3004600d413f81fd073a225c29d8c0b024a1a4c35c849d0ac2207440f88731ca201cc44388171546042438c822d12d901ce01188970a7612742b0881f1ca24e1444f402f81a6051c0178174809f09a4027402f81a6008c01a827f03fa00b444b838b08a600bc039804f048e18ac5fc849d08a600d413f81fd1816156c23885fb0e661b4c0bf88a0809f034c011803504fe07f41ce88970a76302c2ad8201040e057c777804f093a06562b0881d10e6045c0848259086e263a039c023006a09fc0fe839d112e114c0178c0b071609a4123862b17f212744479367114100be29d803504fe07f41ce8c0b07161a4c35e86b90d5e12747898561048e207440f8827040208244398e510f0620bc08b81090e320d0c50e8695066900b606980230ab6138c0698023006a00b418482ff066e09fc0fe855b07aa00bc2398073017649c483780151b3a065438887290e6238cc7138e310b52161c3bc4195806a1cbc0164073a45211cc1ea838b244a0afc0a7832504120cec27a815f2502016c1228e871df2292c416402f81a6008c01a802d06120cdc13f81fd071604942ad802f017202ec239872f00e6065414a938d02bd06562ad833708e608e4347888480e70bfc42b8195052a01ec398801507aa104401b8073047e249a0cac01507aa08e439880738e5233347198e271c621a3c6b6804500e500be01a802d05fe0c24069802304fe07f41c581250ab600bc0678187048e090414a91572516171c00682bf029e057c327808509ea0d747fc890f2545061e100861c827b0a8c44340cf8716001c42b9157029e0ccc19284f502be03a499182aa805f0a7439683a3110900b6069802302e6034c19b8023006a09fc0fe838b0ab600b405c80bb08e6033c93891cd005e4db47b683c7110a224c04c8ce503aa317a017c6af270200bc03d8812819f034c13f81fd005a14f42ad847301760cdc01a81cd046641bc067813d1b3a1a4c35c849d0ac233b440f89a3135a26a472882c70e8d01ee75e9036805f08041048239011e292c0de8661132500b61ea80d3066e008c13f81fd0716156c0e6802d232e01ec19d925700b2016c239833304124554122864f1df216ec416402d81a600d413f81fd0716049400380cf005e00b409e8a490d7a1ae4357853d048e48940c390d71fde086c1ae8194839b034c19b855b030b11cc0bacccd1e72377a069c55b02ea00d40698f2709c505d613f81fd006a0e742ad835e82e7156c27140e389ee44fa069c03501a643bc13f81fd0716474405990d70e4a19442ac855b02e60c2c3b88175240e057c07480e309c60b4c8ed933e82e7034c13f81fd01661cfc0b9835d232a073401a90ef0e4a061444241cd8716049405c80bb047a28ba0c2d0ef057e465c760833c82e700d413f81fd0716156c247815e81a700d42ad827f03fa0e2c069817304e20e2c092835d050e3d54417417385fe05ca0c0c72b0551034e01a81850e6200d429a8185061609bc13f81fd046e225c85080d3232a0e2c092818124e20e8c19e8239052906060c2826f074a09fc0fe92a5046e225c8ca8035061614d40c0938d03b2034c1d18d8f00ba0b7c39481cd0755034e29d87fb01a6157a0ecc4530ac6034c84d83a2830300d40c2827f03fa09bc11b8897232a0d74185838b024a156c1458f0d03023d542bc85750786138c0ec88c5029e0cec914937483b3114c20583f30ac6193c12290db01a60eac0ec8cdd198612c463f43ab9c7638642588d7081a7207443980d2874b1cbc01a43a3927a492219ec943248909be2ad8035030a0c240af418584fe07f42ad81850ee209bc10091331cc90c1630084e284df0614137827f03fa08dc01a85350ee2) (ReplayFast.packedGroup 6 0x227c446873704d60dc454f87d70f420c7c9628abc82bb17cc33f414d942a0a24500414b86464e0a0a4c96b0ee6280a0a1c96f12ae257c0a1895c828f42743ed89b0825f04bc33d414188f6071209bc4f10899034e28b87370a76034a09ad10305c60342096c3511369045e29782b882130c344724107866e00f207ec545096903de0a3803c81df4e9c1314055a2820152074cced1b39034629f80d081cf03ec17192de81b312bc15940d186de1a02060c3e5197d02f61bc80d0816f116c3ce40b186ee02dc22d8140815f18f431788fc81174b2c3d0881f03161a82034cd550f4a01a2040c26b03fd01e680c861080ef21749c24073935a096c4cb404ba6de182201dd36b118a412201acdd70962379a016c02d0ab6057401a827f03fa0804947837f0076024c49f403b806a09fc0fe802d0ab642840ad4035810200d403b803b0d86127413f81fd0a7a1924016855f00f2207440f882704e2189c7278e510f06022c52a804b05961c64723919305c61a4c07d80b50b5e4b7c94c93650902476413481ac809704d44ef403b805a020403b80730d8602bc53d80b1093a09fc0fe839d091a00ec02540b192f6260c4b983a112ad02be040807700e61b0c24e8023005a28ac01d855f130a283c31b89da80e70204011802d145601dc2ad8073015e12742af881f1ca2022c06c815c815f1b0c03b40738102008c0168a2b00ee1b0c24e855f103a207c7278e51011602bc039909d01ce283a03bc035010200b413f81fd0ab624e403b80c109f20af403cc53d0abe207440f8e4f1ca2022c057909d004627e4506856f134d01de0408023005a09fc0fe80c10e220e7403b898513d2283c4d78a0701fa2fe450e40778182020449c803b84fe07f41ce8081004600b4515855f103a207c4398e5100ee4834045837b22021d7c07d86d306ea02c4057803b093501de0408023005a28ac2af881f0f422074439827f03fa01e403b923706f644043af80fb0da60dd44af80bd1d5e045a073c023017a14542af8c07103a00fc43989d314150306040834d0839020613f81fd01020e7406040d3823a157c40e8e4f06f644e46038b11255612b42248774819f45a458880cd888e1582040c55b005a057401a827f03fa020406980cc8103156c016808102b9012e1078a1d13d225bc1b6804a8103033c04080cc81b309fc0fe827105f6036428b820f143a45e493d40d985f609c413f81fd06a615042af881d103e440c7288a1d135e4e1473386931ef225ba040c6c308c2020445040cf8ab600d406686c3005a09fc0fe8981019e26140ae80d38c920d4c2fa826d1e36189c9298501177e19dc2e591b71d1d033e016897313060d3c28b853f233603042af897706a6207c13882fb1ca2118c8f08748819b06bc01a827f03fa17d4016855b02ba033401680cf0a82034c07b808081a7286c50e89af025a281a040c5410abe20744398e4f25562c443af916901f61b4c41e8447111a020444e40cf82962602066c02d0ab6296a060c55b005a0572039c37b00e502f6011836113f102c61b589e2815f273c4ce915913b1022e1a2897a80f70db41b989ca80f3008c4fc813712c901de4bd89571d5e25ca039c37313b5017e2b2864e806b156c13f81fd005a05743b8849f110900be3c887b4805b00d4017827f03fa00b402f839d024a080435f838b0ab601cc05c80bb00ee0a540af80eb271901de05d80b902be03ac9b64073824a08041c5893f073a049440b82010716156c0af8aa3039e0cdc912818480bf09fc0fe8035005e0e74016855b20ee057a017c035005e0c2c17f802d00e61b0c02f827f03fa0e746058076805f00b401a827f03fa0e742ad808b006a09fc0fe8073073a017c01188970a7600b4361849d1816156c0a3815f005e158403c810680ef008c44b853b093a051c0ca405f806a017c016852f04fe07f4039839d0d7e04942ad8077051a475c240848301ce137c0a684a90e62014c1d7885f0cfd01de01a805f005a14bc13f81fd00e60e7435f838b0ab601dc0a7815f207613fc68284a90e6210c433f407784fe07f401a802d0ab61afc039839d00be0bfc185807709a6363c26f85cf07164a2c398815f01da4d6478686770eba08ec19e898c80ef14bc1d880ef1d5a033a02fc27f03fa00d401686bf00f60ab403b807b006a09fc0fe8073073a00b41c581250ab6057c1ae927d00be0ccc8dc407b84fe07f401680350ab60e7403d808b8116057a03dc52f0d7e0e2c0af80ed232a09f406c82a925163c3403d40858a3214544b1407ba54e12a203cc02d1a0a4ab401188970a76127401a86bf04fe07f41c5927d0e1a4a249b682c5233a1e7c0174077889e475a039c03504fe07f401684df09a6173c24a855b08ea225c04f8e12805f01cc4d7402d84fe07f40168e6b01a6008c01a827f03fa00bc44b853b005a06ac605814700f612742b0881d10e6045c176807393fe206c50e402f805a09fc0fe8e6b005e034c011853d0ab60cdc01a802d061609fc0fe838b00ee495c03980b100f21dc404280b926da057a042c38b04822ff415f81df175e0aa203cc035005a0c2c01780d3066e14f403b8073016209fc0fe838b24ae156c03c80b926da02f40af4079805a00d413f81fd071600bc03b92570616034c19b80230a7a01cc058807d0c02091c5fe8ef90e6501ce01680d3006a)))) (q (q (q (ReplayFast.packedGroup 6 0xd8a049c37f00062cf409381230252004c9be8339064e087c05683971896048c092815b03d61a6c554889a80070c9c1bf83970672049c193837f017e024c9c8821f014e08cc95c800317c2018403180df073a05e414d92b901e210c4083867f18960cf4096caa91325041e2dd850481e3143c27e843501e210240c740f19896041c28784fd086a142c3148a8308da13f41938757132e26444ca89930d3a19ac61e40dfa722029c19c8327043e049c091850b04524b6489e818301e2046c314858301be312c5bd8b8715e619ac5198226817f04a409280bf000e018402b8b19110a2c148d9411ba366046c003800282570ce4193821f1641046e8d992d3020f2a5458581c115f503be9d3803c81d70d5410f40e58b3219fa06cc4390079034e1418641016503461fa878b14f9033e1f283db1b590336292824c817b35fc0df8c84816f101c7a1400587ca00142f040b1800a119a04ec00512cd02660028a128117001444c406780ce0164208408589b64352040c5430ec621e443d8e990efe04dc259407984aa094c494403d800a00f2034c06900df0e348764069959245da016c59b0c09002e2ee8213042a3382002c02d02e60204045800500de14fc00585190abe207440f88731ca2227c3f682ed112e134c44e400b80de0204045800b112e134c29f809d0a2e02c2005c08b000a01bc04e85170a7e157c40e887300160212002c08b010201a403c8519016e0c0c037853f0abe207c44f80051ca220a434987a10a322af40058099272e036c04a889325523b542a34005800a09841aa8a85182502de28c889f00de14fc2af881f1ca21fb444e40b18abe207c72887ed001625aa04ec00b12d9022e037853f00d201e428c855f103e1e8455e800b000a4e9c077828e810b35544af408180de14fc03c800b0a32157c40f87a101224e5a03cc00b110101a60059354804739d41d4400b80f201a4040889702a2220c011889f09a6145c00588a106f614fc0b988951efa21944378e4f10e61f8c58880cd0ec1008e0348023010301a40428151110501a603c915b113e01a444b84d3001622840b981f7112901a603c915b113e002c450888f06de14fc0b9800500d22234040888704ba226c04288830356221417881a8810b456c44f800b01a62282040c88f001622840b98069111a456c44f8005010202744414081801622840b98069111a145c1a080052616221417881350fca0cd203cc0790016228444e8173113e14fc8b9851727562194437888f02a2393c43987e3019e220a03cc173010201bc03c8022810302140378081112e223c44e84d1016e2242042c06f111e225444e834105e6144c0684081810201ba03cc151274e220c1bd8078810302c44474005911200140378379274a1f82039c96d25962812011c897274e008a002c081010a145c0378073000a022c0b580e501b203ac054889523c602f444840eb80de223c161889281cb09840b540b18ae62272045c415111d02060a8807280f322741b3889280e7220c44489ed00df2284005c02d111601e403780810016194444b808b22b6302c90f889f0a7601ca005c00b027a022a005c08100de456c04582610a76002c605921f113e01ce29c888d05ca06a2005c0850162098429d800b0102022c44d8a891126095c03988888163098404280d9112902168ad889e80e70e3c2ac91c904ce03ac07291d705a62b1c021406f80f2456c042889f010202c44d5806f13720a846058a1480df01bc03940b1913e145c1b2869f112e022c3a98f2b1119022e037888e810301bc5e1407980de4d52039c24f13c901be016888b04fe01bc2ad8073274e456c2ef833708e603d4198407380e6156413f807907061cfc0458355040202041cf93c7107622143939341043a470419e4081810a022a039c07322b63e8a039cfa306ae01bc2ad808100e6002c08380b125f211cc08a80f79e6e35b2058c08500e502067d1807900e602a43ea40739f4601bc058853d078a020403993cd110d01ce03c835725d201ca058c06f0162227c15088868163285c4bf8a150a2e15048b9886f0fc611f203cc079000a03da03cc0b122b601e444040f780de156c07b810708e6030c23b40f7a74e02c203cc27f01620d64037838301ee04ac90f838100f103de05893a70bbe01bc1a6802304c204b2058c081016200140458889010a0e7c12a8884810b002c04240b19112227c037889b14da220a045c887113e0a84040c89b00df01bc040835701162efc32492550e4e19da045c02d111601bc0a880810fd6225c8ad889f1106222428b80d90162225426f8890810301bc8ad802d0102002c44b8175111502060b980810bea0212040c02d111601bc0a880851e56030c87e8b7516e2227c44e88831112221c446834b22e60ddc040408582ea225a037c55b010a01bc428815b21de1c8c9d6406f810a3e8c6058005243e43bc369816f00de4ebc171888106aa146408d8888810b022c9d38023010a03dc29e8fa3027643bc60582f90bbe1b4c2ae882110a24eb43be82e30d261c6c0a48a0a81173e8c4408c0b000a05d444b889d000a022c44f889509a206ec4484175913a0d9444f4173805a222a03cc0b321de1564092873f225218549a0931500f105be605921f1d8a0c6c2f785591e4602cc87785c3061a07e44d08a8f025d046e1a4811b110a) (ReplayFast.packedGroup 6 0x218a036c06d1eb601420fbc05d2001077e235803c83b3014415b900e839f04cc95941cd800e0ee20a8c7590c5e0542089c9f326fa044a0e2c2730549070636b87b0837717141e841198d0a04620d7c46d257d0206317808080f3233c03c88f281271514049407187aa01c20d6c3d50bad06ae1ea85da81630f5405841a987ce22420d1c45d112106861f2889083370f8c448419987c222420cbc3df112106561ee8890831f0f64448418b87ae22420b5c3c11121058e1f4889082a7174c44840438656010a09cc105017d046e0d9811a800b0074002406386de018a026c04d027100b62e0802c816f166405b4001870a0002021c2d1008504a610181291315042e1ae80a901be088a082c4d70ca20eea067c2130b1e08bc13287cf0f9a20fc32a824a818308041aa837f067d02be44d80af0c66240a053d199079d00fe0b58890802b490c0784013807e225a008c5530115002e00980c1014e002c448846b0cb60e2c045859d0aa605540a98709112e0c5407892870022053c7c2926f002a00fc71f8ddd194a00146e540a784024774384808b0402033c053859f0632002c448855305a6136c04b86cb260d033e1c587bd251503060058891011f1354045401380164bb4448401191c2215c055400b87aa002c05d801101161674294846d02aa0c541888e6b00260f3438484e702a609d4047832110c23e1401b81270aca48fa047c6470bce4692009c08b002211b40aa831103120c5473585530b3a002c05d83d5083e133c11b8105002607ac047926f0182033644380cd19c6084c67540cd842208546cb40c18116154c008846d02aa0c5400985f3083e002c2ce83110312133c11b83d50176041404783b9002a39ac93781eb04fe06cc32d8229018236740748a8702c50306008808b08da055418a80130be60f54267841f001616742a98311031208dc05d8105011e1f7c0f581e51f3606cc06683df0452326c7bf87c11dbe31cc6458b5f19b5023e18a85e70be607ac0f28f9b062209fc73581b3017208a406680c1011e042c06783df1902323c2c98f7f0f823b7c0b490b5002a02ac62e40cf995636749c78da90b26033a085c59107ae0f6c6ce8c930052033e8b28f7e811f3e6c06093bf04fe0e2c0928df10b22023c06783e5003a36740b487b30f7619543fa81b1004e38343f88d46811f16449df827f071604946488c83005205a43d987bb0caa1fd40138c6f1ff2023c6898cbd05d23f042648c74819b49fc36386870f7a1332060c0c1019a32cc1ef8df88183383c0608dec819b0f5c1ed8cca80270e2c1ea800b0176022c236801102aa0c4411b8125062a39ac066823f047a0a540fa82eb002601f2066c08b08da19f2008c011011605541cd40118216002c05d83d5019a3b4c76180110105033607c810b001602ec1ea807d00620332085c0f90016042c6538ddf07be375a085c0bb07aa04168758ed30cf9019646e88d311b6233c0d188d88017002c032815507aa13a2032c39b00160f542e788970716022c2ce855308da1c2401f814f0086215c032807d020a042c18a8311031e0654120832503150656785867e80cb002c1c5808b0aa6053c02188970b3a00fc384846d07aa173c02c8065020a090418a8311064a042c0c7818b83161114660418f877e38420c5c3d507be0fa41f28e171bde07ac80e87df0555042e6948d2f07be31aa082c00b07aa0e2c045859d0aa611b4384803f029e37746528c7907be3752078d35b01e21ab44f240f185ee0bbc4e5409d82a6022a005c18b01e20e2c936810b07aa022c0aa846d0736002c03e8861002700c421c400b88da14a41f8838b24da042c1ea831d020a155c092869b0be602749df84850a22106c00992f702d610cc005416b831e05aa005c3b12182002c443418fa31a32741ef8dc48317062c0c2831083170b8c0788e6b060e022c2ce8189111e2274450888d230e4a82078c0f1062a06160aa808a81e303c407cc46d011503c61c5926d25160804192833307aa020c085831d011605540a980f901e208940c240f181f2061c093804b099e03c20c3cf0d270d0616267816e81cb03941dc41278822049c4484183897213bc25b417f883e00f204cc745013205fc3958d7c82ff19fc3a2809908da00f20afd15b275a35f40af417d99fe35742228d5e82f719bc71a413188f621944358413026103366eb8dcd07ae377a04ec38b07e2401202ac0cd00a9026604c817b22b602720bdc03d274e3afa0bcc38705ba0b640a28a2882eb28840da8a1e827316cc81f4107820e04e432f86631c6905ce430907882df1b2c07a8091014635020b5cdc71b9e0f6c650415b85fa0e9a0a8ca19136e27b44bf4149999a1114636413b9b3a36cc6628c92826f0fec8274135855609c418a412984060b9c4e04127824e1a9c1e48808810b021477141278d4e049c1f283d71971049e65683df1bd5041e71e8e370cd238ba07ec5250f0903c62ba937081bf15441968201040a09dc87640bf8796449c2e2887480c7018c89a40ad9022212a049c6d706de480a031c81101f901863468fcc80af36c46ac84b11b85000e094812700062cf4009806100c6015c0498b1927220dfc19c824318960c9c09184fd024a1dc4974916f02b602b42008667017e17cc33983b7166e2d3449840bf8ad619fa056d3910a1e13f48e2843d10ce)) (q (ReplayFast.packedGroup 6 0x36a46b281931bf5050e26781ce828313041e5413f8922239a09cc139196e324c8418cc88273013c08d81b11b5904d6705804f198d04c643a806f201504b62f9812d113504be0d08cd6825b17e40d14077a22a13b403b412b826a0c5a08fcdfd199a06a4713411d823e04740d0819b1945047e6e38ca10352376208ecc9d02c6372208dc04f03423832089c7310301042e7178cd91c6e065c9d08e1c8213449c8318c791cf50416082818b032e32d2082ccc3034237c2060c0c11c1e332c0278df881ff418c893876c81fb46647d640f79b3a4e3c0148caa818303046f68197196503060d081fc8173377465281971ba90256705938b1ad501ee04584db011601ec267889680f7068c045809f095601ec11140879bfa33340278e1280f70f4c83190fa805b022c0aa8883007a4e9c44f803d011600b4060859d0eb205540ab888111121f6c3d587a1010e1a6c03d8403035d021e01e808b005a03040ab88810b3a22243ed87ab0f422f3c04a87ad1d32078c36980b9112e0554236808709ce027c1978f370305021e01e852908da47140f186d31e3a1914320859d070615449d3815502ae0e4423784db03f616047a08087238e0d4c8dc40c1807a4e9c44f88a101ee225c36b87110116055407e858d022a030207ec89701ee228407e808b02ae222c1bd92cd110103f627d808a81ef022c0aa8883020a2274045815701ee037c450837b007a00b42a480ff06fa0c0c97c832302120b6c07d80fc82131c9434d40ff81ee037c450837b011615240aa81571e6e03f64408091027d03de06f88a106f600f4016808b112e15240aa846d02ae0e74184858d1e6e051c0a1813f0f56036c3d0810f179e2a9c86087a281bf1374045402d805a037c44d82511111037e44d808b005a225c0aa8157007a14a4082873701fa01a44418881113a047440a852510de1e0406f84530346136c5e78895012a03fa06fc105005a226c045815701be055407e88a11e3a18ac440881510da2124034889d0c3e00f4338825b02a622142348aad01ed03f630f820d03a218bc44180fd11010416045852b113d030638480c0805b022c0aa8157005a221a06fc8970116037c01e846902ae14a444d818501f600b408988831102221c08e80dd114201a43aa889d113e205426d87370a4a225407fc69d0261037e04f8c791136068c8528e1281af1a143664061a63a187201cc66d02f500b605d803d02b20e0c78e81e306aa170c016803909b6135444b8061263211a42a8873f0a52144468391610d160eb406b867880c300f426a84db08d2078c369835507061d64034850f072e341c2018aab12d204bc0a682fb138500e605d875900f500b605d875900f6056441d80bb0eb201a401e846909aa00e40018417272204ac0168aab113500e6100835503c61cfc01c82c900c1030679b8d788177226c441803d263a228405d889f018202a40ab888f0402083c1048e65111503060b68158817722840a880c5018643f469b407b914200f4034807b18ce02ec0ac80c10b3a4ebc97a80c321fa0b3434d808302ca03fa060c03d00d222842a8807b1e56030405d815906aa218c1c4906301be0e5c2c692e5043e43fc89e8083024d030601e88a100d201ec05d815906aa319c1c4873f08da037c1cb858d25ca43fc16482cd0106312c08d812c8177319c37c86ff1e5602a42b5832109cd01ee01e807b017605648e480a9018643f4060843909460ad2060c03d114201a4236810b044a0c4469240bb91420e0c1aa8397114201ec01e855100d2030418380830eca02ec06190fd01ff284444240bb83c614a42a88ffb060e1d94041838302ee059405d40c180f601a418982e31142078c36983550706154401e85290182087c4878339023e1a6c91f86f701fe225a060c8a103c600f429485511ff601a418992f7070605940f481dd01771a6c061811f1f2a01ac8d7407b914200f4034873f071a167403782012142056441d83550faa087c0b2889b155603040d3933106263bfc0844069914201a4045803d017601ec0ce90a1020a225c03786d302b220ec1ce82e301fd01ee03d81570176167430e40ff9106223415d888a80f715ac05d806f0da61c9401e84e102721674157819d020a13743948721025e01ec1c88897010e1dc41a98083024e3c340e28186810f05c4043881912fa260c0a08974810f0dcc07f808682e3257c4e889d9028226fa043c087112901ee03d89e3139625e436a89e0825f27544bf8a090daa280203dc43f00f609744d382c1133902ee0828897033a045427080c321fa04e479b809f1a0102e60f186eb0aa23c8c09740699142086c1c78125020a1cfc01e82110402022c0ce84e1016601a403790630e4a05c483480bb017208b41138173250508b61ad85a7145d089e10d8675033a089c89e856b024d089e10f8355061e15c20b8c21100de01a410d84e1033a041415f88572506089c3948170844f08440ce82bf043608041c7928a844715ac7094211811600f41088155043b114444d421b811600f410881550c3908461c790ed0dd61b94097c46d025d083e447825f1109082601e825f0682022c44288a106de18bc9138ab705ca223498e930b113e220c8618502840f110c2228d20800b19b40024205870a080492b4203a39200f20ffc38b0aa63f6a0feccbf0316332a0fdc6890c82) (ReplayFast.packedGroup 6 0x1744012817302f64434303810b0b8205e42b64037824205ec0b08897013a05cc06f924f006e1f7c8608113016e1c943958165004a063c04c85fd00d2066409481710dc202e20ccc5e30876038c20c8a6282c305cc06f924f006e1f7c860811302420664283841902c23c841918fca82c30884443888f111605844424199804a05cc06f924f006e059421d418f82f6037c0b981cc825f083c6b4412182f600b2001c3550006048496c820106fe24fc9474121840220ec0f580ea821304bc0848dcf02c63742084c199032e3762031c8d9119e237403188d2819b0334084818b03363862066cdfd019a389a076c14d005a03b40a6817f274205fc01281210106021a076c025024205fc041814d024e397c07681bd110904761388e5f22d6490a076c17f004a037c0418121023a049c18a80ed070e063a076c17f004a020c09081271f2a05fc01280df0106048408e815901da0c54138814d024e0f2c63c81a504061aea0cac427114105de24b81770a22185c8334121804a00f4090814d02fe020c0ee81691cbe0cf401c899282d3065410a8169032e33420cace271c260664666418f829a05fc72f8f9518f208620b4c195042904be6508c9f032a328a090c17f01be166430485bb0cf6182a084cdfd1be206546ff40cd831e384a060c6cb018103260ea81c91901005e00b80250259029e11080cc8043009400b80211976331c0ca8cce804300840b181971c29008671181991c15005e00b8025025e38b200bc03d004203240538ec31c0204246dd81bf1d8636ec6258b291f2a35bc71f82b700a21f043e18edf1f3a048425581810976053453e84332182353c6788d9f1072005c2c1857502d20f3c13f8ace82433e5471f8ec31b762ca46b780510f8a1e340e684a307ea353a084c09b1c01032661b8c010b320482053c021195e333c04dc59927423b4c003814d0771008604d8caf019205341d980c9029a4304643858b098e31f42628e3f097605ec0c084ab161e1744625843318c23b0c0108c97037201443e08edf02d209fc0138cd51fa6029a013c713004d03260128cc7032231a4831844719a5026e10d8163004a0424255814d098a131c8608e3f1ad636749c78ec3008a162c0e98db5056e01443e087c31dbe3e740b48a7d020209fc6a580c9013504260128e5f1b6a073406f84a11c5606445948f9520c634b46b58e3f1c5208d415b8713137204244eb41cd879a0f2c2ba81cc8437058c0128df480df01bc32742159c32058c66140278d06009a0ced069047e067406242118b7604e2037c1d100de4062107cd67031635b208ec2f5062e04720d1c1a3113508366d581bf1969022e9a88ffe805300a404542099d4a022a023c047011507fe0ff808a83f707ec04541fd9d4e022a0f2cd070115078e344808a810b021404540bf817e022a0eec69b011501be037808a83b3199c04541d190ea022a0e2c3b5011506c6876808a835f1674045419d833a022a0d6c1e30115061e8a5808a83073e2c04541818a9e022a0bfc4db011505ee26b808a82ef149c045417389c2022a0b6c5510115059e234808a82cb15a404541578a5a022a0aac529011500e601c892b1c4d05462b3808a80e701cc4e3414d899e022a02fc08b0a5216ec02f4147910e189444740bb8176022a0a1c0a31bc904fe0ab808a8273182c0118602826b1ba49864131a02206b2096ccd71c5a065c70d411b83be146a07bc60b00463a2a043c105010d02ae959901281530da446a409594a2008c305404780b2011a03cc21518b5013e2bb892e809b01e412f889a808f01f42678856805316ec3058607221a1c940984023825a00942cc85f90116008c0f38ec3010d008e0128023025a17cc2fc85f70366166c6ce85990b2e160c6fe8db9276200a40b487b30caa011c098804d201608a47bf8f951c2501368bb80b31c5e030c0268d30808f19542cb8e311c5a15d42c18f351c5e16cc307804d0ede34c43418f971c66384c919860c806727cc79d40278b6e0762012c56b0115006e00d8134804717e401185f32149008e0f281ef025a166c2cc85f30bf206cc6ce80f7004a00cc20687b30caa02ac0d985f90be6166409681ef03ca166c6ce8023004a165c06080f7006610343d98655008e1eec3fa804f1a8e05fc0134047995636a46f481b11efe02a46fb40258046166c0968d9d03ca07bc2cc85970bf217dc2c181b31f4e011c6fa8cab1b5237e46a18d650426032c0c980251bf6123426284e6808f0ef4011859b025a36742cb85f90aea06cc0238e2b012a04fc6a54047825a07947d3811b008e166c0f7859901ee36740d98135a15a1032023c047008a355a08dc0230b3604b40f78d9d0b2e06cc6658c71027e31ea011c023007900ce09a8df48047050c2cd812d03de166407b8d9d03ca17cc2fc81b30066107c2c1848d004604e40a387c10362046c80582291efe382c6f48e950819051e7508edf075210346fa40238b0632ac01180aa827336a40278dac8237046c6fb40ab995632dc64981391efe02a6114900a8067166421c85f70bf213ac683808d006617cc05580a901ea0c1c14b8e89043902ae0a680aa82873e9c2cd812d03de166407b8d9d03ca17e42fb8575036600f420f843927420f3c7ca8143028d05360ab861c828f160c275848d028e084c716414782ce1eec3fa83a91956))) (q (q (ReplayFast.packedGroup 6 0x1e1c86081eb0f2612342508dd701c20a1470f4021807a068402c8169000a00840c890631a66111c0854021988605a40298181029a131425d8433218238ec6798da11d8600846de858f042e064a002c005004a35b2002c0051ace0124037859900e235a40cb8c7f1e8a053405e407180de0124002809b1acd012600280491acd0016002806f0732114c0d0812f07fa31fa002c07118fe00146b94071881e01be037866f1ae101be01e81dd1135012601e83ed080a100c63f81511ad235c45d58bad009210cc66f8a931ae501262018d7107da35a401e841f07fe35b42028c7f0092021469d801900de122400480710f12201433780b080df141c2018d7107da35a42d5803d083e0ffc6b684431aea05440b2817f011e2eac8b0848b1af215f42bf8f2f00de35dc32d85870e2604c4058408587fe35b41f68d69080635c4042841f07da35a42018d710b560ffc6b68d730b0a19a451680b11aa6201c41b81ab0366076c2d08d62810b02146a98a2d0cd235ca019c0f3029a02fc01940d381a643ba019c897004a00a427380c90946128407e8169006600c406a81a31c2503560b4807d00b61ee40d9816b034635b47138e311a9a34c46dc8e2d10b6377c0f4873b0cae3672064c0250199031e05280cc817b027c44b4079802e03a40cb821300f102be285869081174ddc0714089814a19ea026c0dd110500260128009011a00ba004c00903ba02f2017c009009a00bc0b4406781e20c540844009836603b4014804d005e02bc08380a5011200240c28067249e3f9c99d85c10b7603543fe4067809a00bc08380a50112021a004c1b3020e02240528029009a00bc00485bb1fce021a004c1b3020e022401480671fce16f42e080ed249e00243ef937701fa022c05280af009a00bc0db87fd062a0c5c095935926be082c121810d018e284422280a680cf06cc083808901fa060405280af0052013401780c9002e168c0338315059a3c2c26640c98ffa03240cb81a1037e369a064c0c9190606d464840c98886062c6584067807e019c06481c91b3a062c6414107817a06cc014808d0c1502be0d98029015e182c047802d017902be0d980ed009a00bc05280892182021a044c0a50806044a033c1cb03aa36740028d86809b019c0448185015e0132044c089015f06cc04181dd020e063408940898112019c08a80ae81fb00a407e4115827e0132089c5e50be2045206acd99036a108c68a84471b5d02260d9808f0105019e03381b30111019e83f808f005a41fc01781b3020e3e640478029087208cc80081ff00ce025c089820501a9044e18a80f11e6e05f2083c167010502f644d825f111d00be01781130232049c083816702520fec05e4129811e3ac2093c3ef0305046601783f91e4a00ba089c1b303ee00bc0898f25020e059c0478eb1017904560aa874082270fe40174107805e041c1fd808f1d620cf2083c16702aa16fc1f7859b0e8103e6052867c805f06cc017935d01f23b0c19e402f81f23b0c01740fd81da139a07cc1b30b7e03f42cd80f881fb00a430440f987fa3b0c0ba40bd817a226a026c1b3009902f609d87f90cde02f206bc15f0412035a079c0f70422074206fc5bf027102ce0a6802c815f00b40ac40a581f200f2006c00d1e2d02662238d1c80d7110c2258d1e806f06bc04c816d0be207ec2ff817f023601ac04e80b321de0e3c320811903860a0c0af8185062a03c401b814f262a4b8407980a4806f215c01b80a5a6c205ba035c16d013217c40fd85ff0236023c035802d01e101ae0b680990be207ec04781150bfe046c0ef806b011a0c546b08d5f0806103c6ad800518ed0236047802c80d7023c04c80fd005a100c06f80fb035e02640b685f103f617fc88585e503be00f40aa81e50aca103c1fc8ff302b202342c0806b015e029207ec1af0185037e04c81df08060362057c579091209ec0f191908133077c33f408b805203f40c4808a80e71c242e187050d1a0b5a034ce211c66065c66e40578b5217647a780508053009401487310cfe015a008c011029d017e0d0819b19a1016665a81631bfd015e01280290e6200e601c889a80530094090888f024205ec44b80690eb205cc05793a10e4a00a406f836f00be1d141a38087010601640f681e70bfa04bc16e8057113644dc43f878300c20274055811307260ac40b840618176187202fc17b00d21d640b980af27421cac01e80290132226c02f80870106079c12b8061013a3bbc3298245137501860bd80af02420264034836f113605cc01493a1010e020c89b88770f4207b401e80df0156044c03080728133026444f40c59c0a387c0c58e3081734c4c2c04059815e00f4014817302f6016479d822b010621844f9838703ce008c2f581fd026a4f0a057c17302f600a405781271cbe07e4442817302f600a405781271cbe06f2057c17b026e05cc01480cc806f215c08a809d1e5900a601e8037005200940c7817301be03940188168806f00a406f80371e8a0094034889b0eb23a140834037805200940c7817302d100a60a8802502e6037c860817b0ba202dc0b086a5006e02e4057838b029e00a40348129113500a6014819d03e102be06285d1015e042a05cc03702c205140bd817301be493c42b86a50b3202dc39285d1004a01a444d80b920be0314094c62f021502e644d86a50e4a) (ReplayFast.packedGroup 6 0x7b4557802b20fa447400f8a5d02b100c605281e4800b12340024019891a00c2003c01d091a493c0038ed3091a0074787924f26ee006405b90c1014a221c03c80a6803b123400e803303ba01d2019c01d018e41742e280f88063005c2638004803b00c47618001091a007486081f4803b029400e4031814a05a2017c0a501c9009e052815c801700a4005402583b20002011c5f3000100862f38000803748fc0004019a5ee000200ac151006e3cac00081fb0be60e2407f80c9000a0ebc01e40119e76021a007c011027e0274014915b001e22844418895113a223c44f837b0f520d1c88d82e30736219475591031111003e01e915b0052004409f809d000206bc87e80c3001e3cac00a9219027e0a4a00ac6cb044a0c440518d2280230534007d15b027e027444b80bd1106223c44f8347001e22840d781c521fa030c695400f80522274000923703823f5c0078093111a222405a80e6801f02b48a9400d80522272004c89b017617a2002c02909cd000e0128e33002e215c79d8cdd00d2058c7d38e3a8003029400681af000a0dfc01e800906aa07743ea8201107628fc55880030142090407588a9012e023c000829d0516008438480ae8013001401e93a7030a003c00681af001200a44508887113a220c44f8895110a22341b9869d05de1b6403b4009800a0484002858d0012001401e93a7030a003409f81af114225c44c38995132e01544ac4009800a1634007803d274e1b2c00482790059003e0598005800a029433f4005801e0fe40118159001e17c400680891e26004411e823f071604942f293bf0236001418a8317052a0e54104829904f2225c007817f023600340d78f9902ea0192002c00d0022022411f800f0716023c0a28897001e046c00681af000a00540398034802b0b8c00a82f48023003c0478897001a3e64076838b002203ec09285f10bca4efc08d81af014a010c00c806303aa072c00d80271cb6051a013c00f02360c5c3658142803703b401180a5030e082401e8f8d01ea024469e400f8046056401380fd0052020c00680a5005e003c0a2810d062a03c400d803f0c8e3f9a007c083014a003a017c027014a020c0b4402781fa020c05284c7001d008e01e800d2142051a00dc0a5062a03c400d400d801a061435a888e801b008c006851d009e2372006c023152e3bf4061873f006e00a407e8f2b004e3e5485e81d120ae00340118037018600a407e8f2b004e3e540d8832d02b242fc35d402781e20c5401b8083014a019c00d803f0c8a3f9a011c02d011e020c05280c321fa005c6368d31098e065c6954021a5aa069c843401d823e017c02c401b8036373c0358dda8037081c04c8dd2803305246614017804a006400d80cd002e006c02e904f20ba415c0f088a10cfa226c0d1862f1c5d006e00b83fd002e020c0f7802303da00f400c802902a2006c00e802d029a02ac0878021274e3aa405180c4804300b401e85a30999007600d8029002e020c0f781e7007a001401080170032007483e8438803b00a407b815900220afc1c3838b098619ea00dc029007a005c04181ef004607b400c801b029a007443081cf22b600ec75480c50552028a010c2dd073622346d282b71bcd007600c80d8803700f421c802909ce014c041803d0246027432981ed05be04fc0a881ef0266008424c841900361acc91f803300c1006e04181ef0039006600b80250032020c0f7867f0071006600b803100fa016c04180190036053405b81f28037006c00b80310f72092400c802505be3eec010c2a9003b02f46a48dd70502222a00dc017006200643ef801700fa016c0f980828033005c86093db0946005c771808303da077400b808303da01fc01280051f76068c9998dde802f0094007c005001e17440b48017003633340cd8cb50ba205a4014801909ce430425584c519ba3b0c1e7884d19363f4c0138cda803700140d481631bfa3e54719801b16b638c200dc163035237f400c90c11b3a074c01484e709563b0c0138db8803305341e54017801e17440b480050b4a17142e685c903a200640d481631bfa38bc6dc8e33002e071c71880511142161c34187130f82015c316882a803317440b485c90b9a17142be8ccd19b2326c66e819b0cc632d400b8cdb0b0e1c4c02b802f1dc6213200bc5750afa00a4250919904121b1a007c00f19a200a4002803d002e006400d8cc301363b0c76993a11f2a326c02084ab029a337415b80510f863e7408084390196073c639401b801e3344014803d002e33341de80bd020a05342cc8fe7003a493c8609377025a035c97b8c8b18c6085c75489ab135a269434e8cda802f33342dd85bf160d003e0078e27002e00f404d8e130036007604d80bd0302053404584cc8037014c619803d0136384c2cc8029176202f40c0814d097a10cc92790c11c5a035c67792f71b3a085c75489ab135a269434e8e30802f00a40028dfd010e00742df8ec31f2a36e4719803d002e00660d980090af2182200bc04500d9003e0028021003200a404380df0cb616fc0a081a1181e1aa47618ed327423e547cb8dab001e12ac0a684bb1c0e349c15b84471c06005c10680d1019e35146c992b3159e42c4729815706ba0a44174804b234648fa00cc0050346065c04d867b0fbe352400c80cb008a00a42dd8fe7025a06cc00d83f51b36)) (q (ReplayFast.packedGroup 4 0x1e000889b000a17a40008009000a003498e800b071a1cfc014889b1106227c1b6800f112a05340038896801f00a41c887a905c60e6c17981d71115002e000829f1135002600080090009001e00081510e7e05fc0a9809501fe027c0d180c9182e10bc7044005800a223c450808d005a06b42648016800b223c000889b030a001407d804c800b00b40478016800704f4000c02502a200a400080a50006001401e8155004e001c0a6800b25ea4b94180837d0b1a471419183290d9609e400782d50296067c25e80b8801f055426484bf05b2106452c400b814a000c003814d030a005c2638111005e0042003c02d00050016077800382a2000400182e300520e6c0078159000e2a5c0298005029a225c2dc827122860e1c08e8103014a00f408b861710c2021a001c007000a000c0a680bd112e005c0058fa7037603e2005c0291bae0b3c0ca8e208007001c0028029029a1c240098002800f05440028053001e056454b8029000202948778015002e053475b8047073602f442b8169010e375c0bb81eb014d001644a80050032001c00e80210046003c24680290002029401e80310a0e106400d84390112007c0058159274e203432c877101460302005c15101a61964005810d2649007e003803d014a10e400e80050062106c007800103de) (ReplayFast.packedGroup 2 0x3d000a000498e8002800300040038029000a226c004814d02fe225c03d81a3013e22840ca836f0101002644f8001000a001c0048887013a002c006889b110222543d380a901b6097c446815b1109002e01482e08013000444d825d0009))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29708 : (runProg 6 (evenMask 217) (s29708,get4 s29708 0) p29708).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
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
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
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
  have Z6165 := (m.poolC false [6, 63] [12] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h64 h72 h76 h80 h88 h103 h108 h118 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z3973 u8 8) u12 12) u72 72) u76 76)
  have u81 := (R (R (R (R Z3974 u8 8) u12 12) u72 72) u76 76)
  have u33 := (R (R (R (R Z3975 u8 8) u12 12) u72 72) u76 76)
  have u97 := (R (R (R (R Z3976 u8 8) u12 12) u72 72) u76 76)
  have u39 := (R (R (R (R (R Z4743 u8 8) u12 12) u72 72) u76 76) u103 103)
  have good : Claims4 f s29708 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3680,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1070 93),(R (R Z5038 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1856,(R Z6552 u118 118),Z1856,Z1856⟩,⟨Z2674,(R (R (R Z7762 u64 64) u118 118) u128 128),Z2674,Z2674⟩⟩,⟨⟨(R Z191 u76 76),(R (R (R (R Z4733 u8 8) u12 12) u72 72) u76 76),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1321,Z5433,Z1321,Z1321⟩,⟨(R u109 Z2115 109),Z6796,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2893⟩,⟨⟨(R Z536 u12 12),(R (R Z4824 u8 8) u72 72),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1444,Z5990,Z1444,Z1444⟩,⟨(R u109 Z2319 109),Z7059,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3044⟩,⟨⟨(R Z932 u81 81),(R (R Z4934 u12 12) u76 76),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u93 Z1582 93),Z6194,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z7496 u118 118),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3760,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1144 u88 88) u118 118),Z5111,(R (R Z1144 u88 88) u118 118),(R (R Z1144 u88 88) u118 118)⟩,⟨Z1936,Z6596,Z1936,Z1936⟩,⟨Z2750,(R (R Z7796 u64 64) u128 128),Z2750,Z2750⟩⟩,⟨⟨Z283,(R (R (R (R Z4750 u8 8) u12 12) u72 72) u76 76),Z283,Z283⟩,⟨Z1353,Z5528,Z1353,Z1353⟩,⟨(R u108 Z2176 108),Z6831,(R u108 Z2176 108),(R u108 Z2176 108)⟩,Z2962⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4848 u8 8) u72 72),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1484 93),Z6034,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2337 45),Z7124,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u108 Z3081 108)⟩,⟨⟨Z972,(R (R Z4956 u12 12) u76 76),Z972,Z972⟩,⟨(R Z1733 u33 33),Z6272,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u113 Z2558 113),(R (R Z7556 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3452⟩⟩,⟨⟨⟨Z88,Z3813,Z88,Z88⟩,⟨(R Z1195 u88 88),Z5342,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u39 Z1978 39),Z6668,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z2815,(R (R Z7850 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4780 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1388,Z5652,Z1388,Z1388⟩,⟨(R u108 Z2220 108),Z6854,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z2990⟩,⟨⟨(R Z748 u16 16),(R (R Z4875 u8 8) u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1501 29),Z6090,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2386 45),Z7245,(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u24 Z996 24),(R (R Z4980 u12 12) u76 76),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1773,(R (R Z6400 u64 64) u128 128),Z1773,Z1773⟩,⟨(R u113 Z2605 113),(R (R Z7631 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3866,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 (R Z1222 u8 8) 24),Z5384,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z2041,(R Z6726 u118 118),Z2041,Z2041⟩,(R u24 Z2844 24)⟩,⟨⟨(R Z483 u12 12),(R (R Z4802 u8 8) u72 72),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1412,Z5851,Z1412,Z1412⟩,⟨(R u108 Z2285 108),Z6948,(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3018⟩,⟨⟨Z894,(R (R Z4910 u12 12) u76 76),Z894,Z894⟩,⟨(R u93 Z1534 93),Z6140,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7348 u118 118),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R Z3235 u64 64)⟩,⟨⟨Z1019,(R (R Z5005 u12 12) u76 76),Z1019,Z1019⟩,⟨Z1828,Z6494,Z1828,Z1828⟩,⟨Z2654,(R (R Z7722 u64 64) u128 128),Z2654,Z2654⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3706,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1083 93),(R (R Z5043 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u108 Z1861 108),Z6560,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2678,Z7770,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R (R Z4737 u8 8) u12 12) u72 72) u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1330,Z5441,Z1330,Z1330⟩,⟨(R u109 Z2128 109),Z6803,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u113 Z2928 113)⟩,⟨⟨Z555,(R (R Z4828 u8 8) u72 72),Z555,Z555⟩,⟨Z1452,Z6000,Z1452,Z1452⟩,⟨(R u109 Z2323 109),Z7086,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3048⟩,⟨⟨Z941,(R (R Z4940 u12 12) u76 76),Z941,Z941⟩,⟨(R u93 Z1592 93),Z6212,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2525 49),Z7516,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3765,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1148,Z5198,Z1148,Z1148⟩,⟨Z1951,Z6608,Z1951,Z1951⟩,⟨Z2757,(R Z7808 u118 118),Z2757,Z2757⟩⟩,⟨⟨Z293,(R (R Z4758 u8 8) u72 72),Z293,Z293⟩,⟨Z1357,Z5550,Z1357,Z1357⟩,⟨Z2187,Z6839,Z2187,Z2187⟩,Z2970⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4855 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1488 93),Z6052,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2357 109),Z7143,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u108 Z3088 108)⟩,⟨⟨(R Z983 u81 81),(R (R Z4962 u12 12) u76 76),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R Z1737 u33 33),Z6288,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u49 Z2577 49),Z7589,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3829,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1199 u88 88),Z5353,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u39 Z1993 39),(R Z6680 u118 118),(R u39 Z1993 39),(R u39 Z1993 39)⟩,Z2822⟩,⟨⟨Z406,(R (R Z4784 u8 8) u72 72),Z406,Z406⟩,⟨Z1393,Z5696,Z1393,Z1393⟩,⟨(R u108 Z2225 108),Z6859,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z2994⟩,⟨⟨(R u80 Z757 80),(R (R Z4888 u8 8) u72 72),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1506 29),(R (R Z6100 u64 64) u128 128),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z7264 u64 64) u128 128),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u24 Z1000 24),(R (R Z4990 u12 12) u76 76),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1811,Z6412,Z1811,Z1811⟩,⟨(R u113 Z2615 113),Z7691,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3875,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 (R Z1227 u8 8) 24),Z5389,(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨Z2067,(R Z6743 u118 118),Z2067,Z2067⟩,Z2852⟩,⟨⟨Z502,(R (R Z4810 u8 8) u72 72),Z502,Z502⟩,⟨Z1417,Z5942,Z1417,Z1417⟩,⟨(R u108 (R Z2293 u76 76) 108),(R (R Z6991 u64 64) u128 128),(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,Z3029⟩,⟨⟨(R Z907 u17 17),(R (R Z4917 u12 12) u76 76),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u29 Z1554 29),Z6154,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u108 (R u80 Z2474 80) 108),(R (R Z7369 u64 64) u128 128),(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,(R Z3260 u128 128)⟩,⟨⟨Z1029,(R (R Z5011 u12 12) u76 76),Z1029,Z1029⟩,⟨Z1837,Z6512,Z1837,Z1837⟩,⟨Z2662,Z7733,Z2662,Z2662⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3722,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1107 24),(R (R Z5047 u12 12) u76 76),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1867,(R (R Z6568 u64 64) u128 128),Z1867,Z1867⟩,⟨Z2705,Z7774,Z2705,Z2705⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R (R Z4741 u8 8) u12 12) u72 72) u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1341,Z5464,Z1341,Z1341⟩,⟨Z2156,Z6809,Z2156,Z2156⟩,Z2942⟩,⟨⟨(R Z559 u76 76),(R (R Z4836 u8 8) u72 72),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R Z1462 u76 76),Z6014,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2328 109),Z7093,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3052⟩,⟨⟨(R Z959 u17 17),(R (R Z4945 u12 12) u76 76),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1606,Z6224,Z1606,Z1606⟩,⟨(R u49 Z2530 49),Z7525,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3793,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1155 24),Z5318,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1963,Z6624,Z1963,Z1963⟩,⟨Z2796,(R (R Z7816 u64 64) u128 128),Z2796,Z2796⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4766 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1368,Z5583,Z1368,Z1368⟩,⟨Z2209,Z6844,Z2209,Z2209⟩,Z2979⟩,⟨⟨(R Z695 u16 16),(R (R Z4859 u8 8) u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1492 93),Z6064,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2361 109),(R (R Z7151 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u108 Z3098 108)⟩,⟨⟨(R Z988 u81 81),(R (R Z4967 u12 12) u76 76),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1756,Z6358,Z1756,Z1756⟩,⟨(R u49 Z2587 49),(R (R Z7604 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3849,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1205 24),Z5375,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u39 Z2001 39),Z6696,(R u39 Z2001 39),(R u39 Z2001 39)⟩,Z2835⟩,⟨⟨(R u65 Z440 65),(R (R Z4790 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1400,Z5775,Z1400,Z1400⟩,⟨(R u108 Z2270 108),(R (R Z6873 u64 64) u128 128),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z2998⟩,⟨⟨(R u80 Z806 80),(R (R Z4901 u8 8) u72 72),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1510 29),Z6120,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2411 109),(R (R Z7291 u64 64) u128 128),(R u109 Z2411 109),(R u109 Z2411 109)⟩,(R (R Z3206 u118 118) u128 128)⟩,⟨⟨Z1004,(R (R Z4995 u12 12) u76 76),Z1004,Z1004⟩,⟨(R Z1815 u97 97),Z6428,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2628,Z7699,Z2628,Z2628⟩,Z3547⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3879,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u93 Z1281 93),Z5407,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2078 u72 72) u103 103),Z6756,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,(R Z2861 u64 64)⟩,⟨⟨(R Z506 u76 76),(R (R Z4814 u8 8) u72 72),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1424,Z5960,Z1424,Z1424⟩,⟨(R u45 Z2306 45),(R Z7022 u118 118),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3033⟩,⟨⟨Z922,(R (R Z4921 u12 12) u76 76),Z922,Z922⟩,⟨(R u29 Z1564 29),(R (R Z6165 u64 64) u128 128),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2499 49),(R (R Z7387 u64 64) u128 128),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3319⟩,⟨⟨(R Z1036 u88 88),(R (R Z5017 u12 12) u76 76),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1848,Z6528,Z1848,Z1848⟩,⟨Z2666,(R (R Z7740 u64 64) u128 128),Z2666,Z2666⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3738,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1127,(R (R Z5053 u12 12) u76 76),Z1127,Z1127⟩,⟨(R u109 Z1905 109),Z6580,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2736,(R (R Z7786 u64 64) u128 128),Z2736,Z2736⟩⟩,⟨⟨Z267,(R (R (R (R Z4746 u8 8) u12 12) u72 72) u76 76),Z267,Z267⟩,⟨Z1346,Z5492,Z1346,Z1346⟩,⟨(R u108 Z2165 108),Z6815,(R u108 Z2165 108),(R u108 Z2165 108)⟩,Z2952⟩,⟨⟨(R Z563 u76 76),(R (R Z4840 u8 8) u72 72),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1468 29),(R (R Z6026 u64 64) u128 128),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2333 45),Z7103,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3067⟩,⟨⟨Z968,(R (R Z4951 u12 12) u76 76),Z968,Z968⟩,⟨Z1712,Z6244,Z1712,Z1712⟩,⟨(R u113 Z2551 113),Z7535,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3800,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1186,Z5328,Z1186,Z1186⟩,⟨(R Z1973 u118 118),Z6658,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u39 Z2804 39),(R (R Z7841 u64 64) u128 128),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z340,(R (R Z4772 u8 8) u72 72),Z340,Z340⟩,⟨Z1382,Z5614,Z1382,Z1382⟩,⟨(R Z2214 u44 44),Z6850,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z2985⟩,⟨⟨Z722,(R (R Z4869 u8 8) u72 72),Z722,Z722⟩,⟨(R u93 Z1496 93),Z6078,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2365 109),(R (R Z7171 u64 64) u128 128),(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z992,(R (R Z4976 u12 12) u76 76),Z992,Z992⟩,⟨(R Z1762 u97 97),Z6378,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u49 Z2591 49),(R (R Z7611 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3855,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1212 24),Z5379,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u39 Z2033 39),(R (R Z6712 u64 64) u128 128),(R u39 Z2033 39),(R u39 Z2033 39)⟩,(R Z2839 u103 103)⟩,⟨⟨Z455,(R (R Z4796 u8 8) u72 72),Z455,Z455⟩,⟨Z1408,Z5786,Z1408,Z1408⟩,⟨(R u108 Z2276 108),(R (R Z6880 u64 64) u128 128),(R u108 Z2276 108),(R u108 Z2276 108)⟩,Z3006⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R Z4905 u12 12) u76 76),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1530 93),Z6132,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2424 109),(R (R Z7331 u64 64) u128 128),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3211⟩,⟨⟨(R u24 Z1008 24),(R (R Z5000 u12 12) u76 76),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1821,Z6438,Z1821,Z1821⟩,⟨Z2650,Z7706,Z2650,Z2650⟩,Z3575⟩⟩,⟨⟨⟨Z177,Z3883,Z177,Z177⟩,⟨(R u93 Z1293 93),Z5414,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2083,Z6770,Z2083,Z2083⟩,(R (R Z2889 u88 88) u118 118)⟩,⟨⟨(R Z511 u76 76),(R (R Z4819 u8 8) u72 72),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R Z1437 u12 12),Z5974,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u109 Z2315 109),Z7039,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3038⟩,⟨⟨Z927,(R (R Z4926 u12 12) u76 76),Z927,Z927⟩,⟨(R u29 Z1568 29),Z6172,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2508 113),(R (R Z7397 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3328⟩,⟨⟨(R Z1040 u88 88),(R (R Z5023 u12 12) u76 76),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u108 Z1852 108),Z6538,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2670,Z7745,Z2670,Z2670⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3684,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u93 Z1076 93),(R (R Z5039 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u108 Z1858 108),Z6554,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2675,(R (R Z7765 u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),(R (R (R (R Z4734 u8 8) u12 12) u72 72) u76 76),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1322,Z5434,Z1322,Z1322⟩,⟨(R u109 Z2116 109),Z6797,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u49 Z2895 49)⟩,⟨⟨Z550,(R (R Z4825 u8 8) u72 72),Z550,Z550⟩,⟨Z1446,Z5992,Z1446,Z1446⟩,⟨(R u109 Z2320 109),Z7082,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3045⟩,⟨⟨(R Z933 u81 81),(R (R Z4935 u12 12) u76 76),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u93 Z1583 93),Z6196,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2522,Z7498,Z2522,Z2522⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3762,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1145 u88 88) u118 118),Z5154,(R (R Z1145 u88 88) u118 118),(R (R Z1145 u88 88) u118 118)⟩,⟨Z1937,(R (R Z6598 u64 64) u128 128),Z1937,Z1937⟩,⟨Z2751,(R Z7803 u118 118),Z2751,Z2751⟩⟩,⟨⟨Z290,(R (R Z4753 u8 8) u72 72),Z290,Z290⟩,⟨Z1354,Z5529,Z1354,Z1354⟩,⟨(R u108 Z2177 108),Z6833,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z2965⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4849 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1485 93),Z6038,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2338 45),Z7125,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3082⟩,⟨⟨Z979,(R (R Z4957 u12 12) u76 76),Z979,Z979⟩,⟨(R Z1734 u33 33),(R Z6276 u118 118),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R Z2574 u118 118),Z7582,(R Z2574 u118 118),(R Z2574 u118 118)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3816,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1196 u88 88),Z5345,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u39 Z1983 39),(R (R Z6670 u64 64) u128 128),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2817,(R (R Z7852 u64 64) u128 128),Z2817,Z2817⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4781 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1389,Z5654,Z1389,Z1389⟩,⟨(R u108 Z2222 108),(R (R Z6855 u64 64) u128 128),(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z2991⟩,⟨⟨Z750,(R (R Z4885 u8 8) u72 72),Z750,Z750⟩,⟨(R u29 Z1502 29),Z6094,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z7249,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z997,(R (R Z4987 u12 12) u76 76),Z997,Z997⟩,⟨(R u39 Z1783 39),Z6406,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2612 113),(R (R Z7632 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3868,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1223 24),Z5386,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z2044,(R (R Z6730 u64 64) u128 128),Z2044,Z2044⟩,Z2846⟩,⟨⟨Z491,(R (R Z4804 u8 8) u72 72),Z491,Z491⟩,⟨Z1413,Z5852,Z1413,Z1413⟩,⟨(R u108 (R Z2290 u76 76) 108),Z6950,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,Z3023⟩,⟨⟨(R Z904 u17 17),(R (R Z4912 u12 12) u76 76),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u93 Z1535 93),Z6146,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z7352 u64 64) u128 128),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3237⟩,⟨⟨Z1023,(R (R Z5006 u12 12) u76 76),Z1023,Z1023⟩,⟨Z1830,Z6496,Z1830,Z1830⟩,⟨Z2659,(R (R (R Z7726 u64 64) u118 118) u128 128),Z2659,Z2659⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3710,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1091 u81 81),(R (R Z5044 u12 12) u76 76),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u108 Z1862 108),Z6562,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2679,(R Z7771 u118 118),Z2679,Z2679⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R (R Z4738 u8 8) u12 12) u72 72) u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1335,Z5442,Z1335,Z1335⟩,⟨(R Z2133 u97 97),(R (R Z6805 u64 64) u128 128),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u113 Z2933 113)⟩,⟨⟨Z556,(R (R Z4831 u8 8) u72 72),Z556,Z556⟩,⟨Z1454,Z6006,Z1454,Z1454⟩,⟨(R u109 Z2324 109),Z7089,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3049⟩,⟨⟨Z953,(R (R Z4941 u12 12) u76 76),Z953,Z953⟩,⟨(R u93 Z1593 93),(R Z6216 u118 118),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2526 49),(R Z7517 u118 118),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3767,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1149 24),Z5302,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1954,(R Z6612 u118 118),Z1954,Z1954⟩,⟨Z2787,(R Z7809 u118 118),Z2787,Z2787⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4761 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1358,Z5555,Z1358,Z1358⟩,⟨Z2189,Z6840,Z2189,Z2189⟩,Z2973⟩,⟨⟨Z671,(R (R Z4856 u8 8) u72 72),Z671,Z671⟩,⟨(R u93 Z1489 93),Z6058,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2358 109),(R (R Z7144 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u108 Z3092 108)⟩,⟨⟨(R Z984 u81 81),(R (R Z4963 u12 12) u76 76),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1749,(R (R Z6290 u64 64) u128 128),Z1749,Z1749⟩,⟨(R u49 Z2578 49),(R (R Z7596 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3830,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1200,Z5357,Z1200,Z1200⟩,⟨(R u39 Z1996 39),(R (R (R Z6686 u64 64) u118 118) u128 128),(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z2828⟩,⟨⟨(R u1 Z408 1),(R (R Z4785 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1394,Z5747,Z1394,Z1394⟩,⟨Z2235,Z6860,Z2235,Z2235⟩,Z2995⟩,⟨⟨(R u80 Z758 80),(R (R Z4898 u8 8) u72 72),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1507 29),Z6108,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z7267 u118 118),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u24 Z1001 24),(R (R Z4991 u12 12) u76 76),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6416,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 Z2616 113),Z7695,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3540⟩⟩,⟨⟨⟨Z139,Z3876,Z139,Z139⟩,⟨(R u29 Z1255 29),Z5399,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2068,Z6746,Z2068,Z2068⟩,(R u24 Z2853 24)⟩,⟨⟨Z503,(R (R Z4811 u8 8) u72 72),Z503,Z503⟩,⟨Z1418,(R (R Z5950 u64 64) u128 128),Z1418,Z1418⟩,⟨(R u108 (R Z2294 u76 76) 108),(R Z7004 u118 118),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,Z3030⟩,⟨⟨(R Z908 u17 17),(R (R Z4918 u12 12) u76 76),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u29 Z1555 29),Z6156,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u108 (R u80 Z2479 80) 108),(R Z7372 u118 118),(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,(R Z3261 u128 128)⟩,⟨⟨Z1030,(R (R Z5012 u12 12) u76 76),Z1030,Z1030⟩,⟨Z1845,(R Z6516 u118 118),Z1845,Z1845⟩,⟨Z2663,Z7735,Z2663,Z2663⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3733,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u24 Z1108 24),(R (R Z5049 u12 12) u76 76),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1871,Z6570,Z1871,Z1871⟩,⟨(R u113 Z2719 113),(R (R Z7775 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z244,(R (R (R (R Z4742 u8 8) u12 12) u72 72) u76 76),Z244,Z244⟩,⟨Z1342,Z5474,Z1342,Z1342⟩,⟨(R Z2157 u44 44),Z6810,(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z2946⟩,⟨⟨(R Z560 u76 76),(R (R Z4837 u8 8) u72 72),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R Z1463 u76 76),Z6016,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u45 Z2330 45),(R (R Z7094 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3054⟩,⟨⟨(R Z960 u17 17),(R (R Z4948 u12 12) u76 76),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6228,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2531 49),(R (R Z7530 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3794,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1158 24),Z5323,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1968,(R (R Z6626 u64 64) u128 128),Z1968,Z1968⟩,⟨(R u39 Z2797 39),(R (R Z7817 u64 64) u128 128),(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z4767 u8 8) u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1369,Z5591,Z1369,Z1369⟩,⟨(R Z2210 u44 44),Z6845,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z2982⟩,⟨⟨(R u80 Z708 80),(R (R Z4864 u8 8) u72 72),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1493 93),Z6066,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2362 109),(R (R Z7162 u64 64) u128 128),(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R Z3100 u128 128)⟩,⟨⟨Z989,(R (R Z4970 u12 12) u76 76),Z989,Z989⟩,⟨(R Z1759 u97 97),Z6362,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u49 Z2588 49),Z7606,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3850,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1206 24),Z5376,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2030,(R (R Z6700 u64 64) u128 128),Z2030,Z2030⟩,(R Z2836 u103 103)⟩,⟨⟨(R u65 Z446 65),(R (R Z4792 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1402,Z5780,Z1402,Z1402⟩,⟨(R u108 Z2271 108),(R Z6874 u118 118),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z2999⟩,⟨⟨(R u80 Z807 80),(R (R Z4902 u8 8) u72 72),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1527 93),Z6126,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2412 109),(R (R Z7319 u64 64) u128 128),(R u109 Z2412 109),(R u109 Z2412 109)⟩,(R Z3207 u128 128)⟩,⟨⟨Z1005,(R (R Z4996 u12 12) u76 76),Z1005,Z1005⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z6432 u118 118),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2645,Z7701,Z2645,Z2645⟩,Z3555⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3880,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u93 Z1286 93),Z5409,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R Z6763 u64 64) u128 128),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,Z2872⟩,⟨⟨(R Z507 u76 76),(R (R Z4815 u8 8) u72 72),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1426,Z5962,Z1426,Z1426⟩,⟨(R u45 Z2312 45),(R (R Z7026 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3034⟩,⟨⟨Z923,(R (R Z4922 u12 12) u76 76),Z923,Z923⟩,⟨(R u29 Z1565 29),(R (R Z6166 u64 64) u128 128),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R (R Z7391 u64 64) u118 118) u128 128),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3320⟩,⟨⟨(R Z1037 u88 88),(R (R Z5018 u12 12) u76 76),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u108 Z1849 108),(R (R Z6532 u64 64) u128 128),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2667,Z7742,Z2667,Z2667⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3756,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1138,(R (R Z5055 u12 12) u76 76),Z1138,Z1138⟩,⟨(R u109 Z1906 109),(R Z6584 u118 118),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2742,(R (R (R Z7790 u64 64) u118 118) u128 128),Z2742,Z2742⟩⟩,⟨⟨(R Z270 u8 8),(R (R (R (R Z4747 u8 8) u12 12) u72 72) u76 76),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1347,Z5503,Z1347,Z1347⟩,⟨(R u108 Z2166 108),(R (R Z6817 u64 64) u128 128),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z2953⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4842 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1473 29),(R (R Z6028 u64 64) u128 128),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2334 45),(R (R Z7106 u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R (R Z3075 u44 44) u64 64)⟩,⟨⟨Z969,(R (R Z4952 u12 12) u76 76),Z969,Z969⟩,⟨Z1723,Z6252,Z1723,Z1723⟩,⟨(R u113 Z2552 113),(R (R Z7538 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3803,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1187,Z5330,Z1187,Z1187⟩,⟨(R Z1974 u118 118),Z6660,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2805,(R (R Z7842 u64 64) u128 128),Z2805,Z2805⟩⟩,⟨⟨Z343,(R (R Z4773 u8 8) u72 72),Z343,Z343⟩,⟨Z1383,Z5621,Z1383,Z1383⟩,⟨(R u108 Z2217 108),(R Z6851 u118 118),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z2986⟩,⟨⟨Z724,(R (R Z4872 u8 8) u72 72),Z724,Z724⟩,⟨(R u93 Z1497 93),(R Z6082 u118 118),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2383 45),(R (R Z7187 u64 64) u128 128),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z993,(R (R Z4977 u12 12) u76 76),Z993,Z993⟩,⟨(R Z1763 u97 97),(R Z6382 u118 118),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2602 113),(R Z7618 u118 118),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3857,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1214 24),Z5380,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u39 Z2035 39),Z6717,(R u39 Z2035 39),(R u39 Z2035 39)⟩,Z2840⟩,⟨⟨Z459,(R (R Z4797 u8 8) u72 72),Z459,Z459⟩,⟨Z1409,Z5787,Z1409,Z1409⟩,⟨(R u108 Z2279 108),(R (R Z6882 u64 64) u128 128),(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3009⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z4906 u12 12) u76 76),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1531 93),Z6134,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2435,Z7343,Z2435,Z2435⟩,(R Z3232 u64 64)⟩,⟨⟨Z1009,(R (R Z5001 u12 12) u76 76),Z1009,Z1009⟩,⟨Z1822,Z6440,Z1822,Z1822⟩,⟨Z2651,Z7708,Z2651,Z2651⟩,Z3581⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3884,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u93 Z1299 93),Z5418,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2084 45),Z6771,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R (R (R Z2890 u88 88) u118 118) u128 128)⟩,⟨⟨Z512,(R (R Z4821 u8 8) u72 72),Z512,Z512⟩,⟨Z1440,Z5978,Z1440,Z1440⟩,⟨(R u109 Z2316 109),(R (R Z7052 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3041⟩,⟨⟨Z929,(R (R Z4928 u12 12) u76 76),Z929,Z929⟩,⟨(R u29 Z1569 29),Z6182,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2511 113),Z7490,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3331⟩,⟨⟨(R Z1041 u88 88),(R (R Z5025 u12 12) u76 76),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u108 Z1853 108),Z6540,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2671,Z7746,Z2671,Z2671⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3691,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u93 Z1077 93),(R (R Z5040 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u108 Z1859 108),Z6556,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2676,(R (R Z7767 u64 64) u128 128),Z2676,Z2676⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R (R (R (R Z4735 u8 8) u12 12) u72 72) u76 76),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1323,Z5437,Z1323,Z1323⟩,⟨(R u109 Z2121 109),Z6800,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u113 Z2921 113)⟩,⟨⟨Z551,(R (R Z4826 u8 8) u72 72),Z551,Z551⟩,⟨Z1448,Z5994,Z1448,Z1448⟩,⟨(R u109 Z2321 109),Z7084,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3046⟩,⟨⟨(R Z934 u81 81),(R (R Z4936 u12 12) u76 76),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u93 Z1590 93),Z6200,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2523 49),(R (R Z7500 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1146 u118 118),Z5174,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1940,(R (R Z6600 u64 64) u128 128),Z1940,Z1940⟩,⟨Z2754,Z7804,Z2754,Z2754⟩⟩,⟨⟨Z291,(R (R Z4755 u8 8) u72 72),Z291,Z291⟩,⟨Z1355,Z5531,Z1355,Z1355⟩,⟨(R u108 Z2178 108),Z6837,(R u108 Z2178 108),(R u108 Z2178 108)⟩,Z2967⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4850 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1486 93),Z6046,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2339 45),(R (R Z7127 u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u108 Z3086 108)⟩,⟨⟨Z980,(R (R Z4959 u12 12) u76 76),Z980,Z980⟩,⟨(R Z1735 u33 33),Z6280,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨Z2575,(R (R Z7587 u64 64) u128 128),Z2575,Z2575⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3818,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1197 u88 88),Z5349,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u39 Z1984 39),(R (R Z6672 u64 64) u128 128),(R u39 Z1984 39),(R u39 Z1984 39)⟩,Z2818⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4782 u8 8) u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1390,Z5661,Z1390,Z1390⟩,⟨(R u108 Z2223 108),Z6857,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z2992⟩,⟨⟨(R u80 Z755 80),(R (R Z4886 u8 8) u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1503 29),Z6096,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2394 45),(R (R Z7256 u64 64) u128 128),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3158⟩,⟨⟨Z998,(R (R Z4988 u12 12) u76 76),Z998,Z998⟩,⟨(R Z1789 u33 33),Z6408,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2613 113),Z7688,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3873,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 (R Z1224 u8 8) 24),Z5387,(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨Z2047,Z6734,Z2047,Z2047⟩,(R u24 Z2847 24)⟩,⟨⟨Z492,(R (R Z4808 u8 8) u72 72),Z492,Z492⟩,⟨Z1414,Z5869,Z1414,Z1414⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6984,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,Z3026⟩,⟨⟨(R Z905 u17 17),(R (R Z4915 u12 12) u76 76),(R Z905 u17 17),(R Z905 u17 17)⟩,⟨(R u93 Z1536 93),Z6148,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z7354,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,(R Z3258 u128 128)⟩,⟨⟨Z1024,(R (R Z5009 u12 12) u76 76),Z1024,Z1024⟩,⟨Z1831,Z6500,Z1831,Z1831⟩,⟨Z2660,(R (R Z7731 u64 64) u128 128),Z2660,Z2660⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3715,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1095,(R (R Z5045 u12 12) u76 76),Z1095,Z1095⟩,⟨Z1863,Z6564,Z1863,Z1863⟩,⟨Z2680,Z7772,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R (R Z4739 u8 8) u12 12) u72 72) u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1336,Z5443,Z1336,Z1336⟩,⟨Z2136,Z6807,Z2136,Z2136⟩,(R u113 Z2934 113)⟩,⟨⟨Z557,(R (R Z4834 u8 8) u72 72),Z557,Z557⟩,⟨Z1457,Z6008,Z1457,Z1457⟩,⟨(R u109 Z2325 109),Z7091,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3050⟩,⟨⟨(R Z957 u17 17),(R (R Z4942 u12 12) u76 76),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u93 Z1594 93),Z6220,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2528 49),(R (R Z7521 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3773,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1153 24),Z5313,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1957,Z6616,Z1957,Z1957⟩,⟨Z2789,(R (R (R Z7811 u64 64) u118 118) u128 128),Z2789,Z2789⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4764 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1359,Z5581,Z1359,Z1359⟩,⟨Z2205,Z6842,Z2205,Z2205⟩,Z2975⟩,⟨⟨(R Z693 u16 16),(R (R Z4857 u8 8) u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1490 93),Z6060,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2359 109),(R Z7147 u118 118),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3093⟩,⟨⟨(R Z985 u81 81),(R (R Z4964 u12 12) u76 76),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1750,(R (R Z6292 u64 64) u128 128),Z1750,Z1750⟩,⟨(R u49 Z2579 49),Z7597,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3842,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1202 24),Z5360,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u39 Z1998 39),(R (R (R Z6688 u64 64) u118 118) u128 128),(R u39 Z1998 39),(R u39 Z1998 39)⟩,Z2831⟩,⟨⟨(R u1 Z415 1),(R (R Z4787 u8 8) u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1395,Z5752,Z1395,Z1395⟩,⟨Z2241,(R (R Z6862 u64 64) u128 128),Z2241,Z2241⟩,Z2996⟩,⟨⟨Z768,(R (R Z4899 u8 8) u72 72),Z768,Z768⟩,⟨(R u29 Z1508 29),Z6114,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2398 45),(R (R Z7271 u64 64) u128 128),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3183⟩,⟨⟨(R u24 Z1002 24),(R (R Z4992 u12 12) u76 76),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6420,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u113 Z2617 113),(R (R Z7696 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3545⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3877,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R u29 Z1266 29),Z5401,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2070,(R (R Z6747 u64 64) u128 128),Z2070,Z2070⟩,(R u24 Z2856 24)⟩,⟨⟨Z504,(R (R Z4812 u8 8) u72 72),Z504,Z504⟩,⟨Z1420,Z5954,Z1420,Z1420⟩,⟨(R u45 Z2297 45),(R Z7011 u118 118),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3031⟩,⟨⟨Z920,(R (R Z4919 u12 12) u76 76),Z920,Z920⟩,⟨(R u29 Z1556 29),Z6160,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2490 49),(R (R Z7376 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3263⟩,⟨⟨Z1031,(R (R Z5014 u12 12) u76 76),Z1031,Z1031⟩,⟨(R u108 Z1846 108),Z6520,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2664,Z7738,Z2664,Z2664⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨Z35,Z3735,Z35,Z35⟩,⟨(R u24 Z1111 24),(R (R Z5051 u12 12) u76 76),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6572,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2720 113),(R Z7782 u118 118),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z247,(R (R (R (R Z4744 u8 8) u12 12) u72 72) u76 76),Z247,Z247⟩,⟨Z1344,Z5479,Z1344,Z1344⟩,⟨(R Z2159 u44 44),Z6812,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z2947⟩,⟨⟨(R Z561 u76 76),(R (R Z4838 u8 8) u72 72),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R Z1464 u76 76),Z6020,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u45 Z2331 45),Z7098,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3056⟩,⟨⟨(R Z962 u17 17),(R (R Z4949 u12 12) u76 76),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u80 Z1638 80),(R (R Z6232 u64 64) u128 128),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2532 49),Z7533,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3795,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1167,Z5325,Z1167,Z1167⟩,⟨(R Z1971 u118 118),(R (R Z6628 u64 64) u128 128),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u39 Z2801 39),(R (R (R Z7836 u64 64) u118 118) u128 128),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z300,(R (R Z4770 u8 8) u72 72),Z300,Z300⟩,⟨Z1370,Z5592,Z1370,Z1370⟩,⟨(R Z2212 u44 44),(R (R Z6847 u64 64) u128 128),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z2983⟩,⟨⟨(R u80 Z710 80),(R (R Z4865 u8 8) u72 72),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1494 93),Z6068,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2363 109),(R (R (R Z7166 u64 64) u118 118) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3105⟩,⟨⟨(R u24 Z990 24),(R (R Z4973 u12 12) u76 76),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z1760 u97 97),Z6366,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u49 Z2589 49),(R Z7607 u118 118),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3852,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1208 24),Z5377,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u39 Z2031 39),Z6704,(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R Z2837 u103 103)⟩,⟨⟨(R u65 Z447 65),(R (R Z4794 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1406,Z5783,Z1406,Z1406⟩,⟨(R u108 Z2273 108),(R Z6875 u118 118),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3000⟩,⟨⟨(R u80 Z813 80),(R (R Z4903 u8 8) u72 72),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1528 93),Z6128,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2420 109),Z7323,(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R (R Z3208 u118 118) u128 128)⟩,⟨⟨(R u24 Z1006 24),(R (R Z4998 u12 12) u76 76),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1818,Z6434,Z1818,Z1818⟩,⟨Z2646,Z7703,Z2646,Z2646⟩,Z3566⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z3881,(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨(R u93 Z1287 93),Z5412,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2081 u72 72) u103 103),Z6766,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,(R (R Z2887 u118 118) u128 128)⟩,⟨⟨(R Z508 u76 76),(R (R Z4816 u8 8) u72 72),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1428,Z5964,Z1428,Z1428⟩,⟨(R u109 Z2313 109),(R (R (R Z7030 u64 64) u118 118) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3035⟩,⟨⟨Z924,(R (R Z4924 u12 12) u76 76),Z924,Z924⟩,⟨(R u29 Z1566 29),(R (R Z6167 u64 64) u128 128),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2506 113),(R (R Z7394 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3323⟩,⟨⟨(R Z1038 u88 88),(R (R Z5019 u12 12) u76 76),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1850,Z6534,Z1850,Z1850⟩,⟨Z2668,(R Z7743 u118 118),Z2668,Z2668⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3758,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1142 u88 88),(R (R Z5056 u12 12) u76 76),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R Z1920 u97 97) u103 103),Z6588,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2748,(R (R Z7793 u64 64) u128 128),Z2748,Z2748⟩⟩,⟨⟨Z281,(R (R (R (R Z4748 u8 8) u12 12) u72 72) u76 76),Z281,Z281⟩,⟨Z1348,Z5521,Z1348,Z1348⟩,⟨(R u108 Z2174 108),Z6829,(R u108 Z2174 108),(R u108 Z2174 108)⟩,Z2958⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4845 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1477 29),Z6030,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2335 45),Z7119,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R (R Z3077 u44 44) u64 64)⟩,⟨⟨Z970,(R (R Z4954 u12 12) u76 76),Z970,Z970⟩,⟨Z1729,Z6256,Z1729,Z1729⟩,⟨(R u113 Z2556 113),(R (R Z7545 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3806,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1190,Z5340,Z1190,Z1190⟩,⟨(R Z1975 u118 118),Z6662,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u39 Z2807 39),(R (R (R Z7845 u64 64) u118 118) u128 128),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4775 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1384,Z5635,Z1384,Z1384⟩,⟨(R u108 Z2218 108),Z6852,(R u108 Z2218 108),(R u108 Z2218 108)⟩,Z2987⟩,⟨⟨(R Z746 u16 16),(R (R Z4873 u8 8) u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1498 93),Z6086,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z7214 u64 64) u128 128),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u24 Z994 24),(R (R Z4978 u12 12) u76 76),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1765,Z6386,Z1765,Z1765⟩,⟨(R u113 Z2603 113),(R (R Z7622 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3860,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1216 24),Z5381,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u39 Z2036 39),Z6721,(R u39 Z2036 39),(R u39 Z2036 39)⟩,Z2841⟩,⟨⟨Z476,(R (R Z4798 u8 8) u72 72),Z476,Z476⟩,⟨Z1410,Z5812,Z1410,Z1410⟩,⟨(R u108 Z2280 108),(R (R Z6883 u64 64) u128 128),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3011⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4907 u12 12) u76 76),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1532 93),Z6136,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z7344,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,(R Z3233 u64 64)⟩,⟨⟨Z1017,(R (R Z5002 u12 12) u76 76),Z1017,Z1017⟩,⟨Z1824,Z6444,Z1824,Z1824⟩,⟨Z2652,Z7710,Z2652,Z2652⟩,Z3582⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3885,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R Z1304 u81 81),Z5422,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R Z2107 u33 33),(R Z6774 u118 118),(R Z2107 u33 33),(R Z2107 u33 33)⟩,(R (R Z2891 u88 88) u128 128)⟩,⟨⟨Z525,(R (R Z4822 u8 8) u72 72),Z525,Z525⟩,⟨Z1441,Z5980,Z1441,Z1441⟩,⟨(R u109 Z2317 109),Z7054,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3042⟩,⟨⟨(R Z930 u81 81),(R (R Z4930 u12 12) u76 76),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u93 Z1580 93),Z6184,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2512 113),Z7492,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3333⟩,⟨⟨Z1042,(R (R Z5027 u12 12) u76 76),Z1042,Z1042⟩,⟨Z1854,Z6546,Z1854,Z1854⟩,⟨Z2672,(R (R Z7747 u64 64) u128 128),Z2672,Z2672⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3694,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1082 93),(R (R Z5041 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1860,Z6558,Z1860,Z1860⟩,⟨Z2677,(R (R Z7768 u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R (R Z4736 u8 8) u12 12) u72 72) u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1327,Z5439,Z1327,Z1327⟩,⟨(R u109 Z2122 109),(R Z6801 u118 118),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u113 Z2927 113)⟩,⟨⟨Z554,(R (R Z4827 u8 8) u72 72),Z554,Z554⟩,⟨Z1450,Z5996,Z1450,Z1450⟩,⟨(R u109 Z2322 109),Z7085,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3047⟩,⟨⟨Z936,(R (R Z4939 u12 12) u76 76),Z936,Z936⟩,⟨(R u93 Z1591 93),Z6210,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2524 49),Z7512,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3764,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1147 u88 88) u118 118),Z5176,(R (R Z1147 u88 88) u118 118),(R (R Z1147 u88 88) u118 118)⟩,⟨Z1943,Z6606,Z1943,Z1943⟩,⟨Z2755,(R (R Z7807 u64 64) u128 128),Z2755,Z2755⟩⟩,⟨⟨Z292,(R (R Z4756 u8 8) u72 72),Z292,Z292⟩,⟨Z1356,Z5547,Z1356,Z1356⟩,⟨Z2182,(R (R Z6838 u64 64) u128 128),Z2182,Z2182⟩,Z2968⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4852 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1487 93),Z6050,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2356 109),(R (R Z7136 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3087⟩,⟨⟨Z982,(R (R Z4960 u12 12) u76 76),Z982,Z982⟩,⟨(R Z1736 u33 33),Z6284,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u49 Z2576 49),Z7588,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1198 u88 88),Z5350,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u39 Z1987 39),(R Z6676 u118 118),(R u39 Z1987 39),(R u39 Z1987 39)⟩,Z2820⟩,⟨⟨(R Z352 u103 103),(R (R Z4783 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1391,Z5666,Z1391,Z1391⟩,⟨(R u108 Z2224 108),(R Z6858 u118 118),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z2993⟩,⟨⟨(R u80 Z756 80),(R (R Z4887 u8 8) u72 72),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1504 29),(R (R Z6098 u64 64) u128 128),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2395 45),Z7257,(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R Z3179 u64 64)⟩,⟨⟨Z999,(R (R Z4989 u12 12) u76 76),Z999,Z999⟩,⟨Z1799,Z6410,Z1799,Z1799⟩,⟨(R u113 Z2614 113),Z7689,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3874,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 (R Z1226 u8 8) 24),Z5388,(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R Z2056 u8 8),Z6735,(R Z2056 u8 8),(R Z2056 u8 8)⟩,(R u24 Z2850 24)⟩,⟨⟨Z495,(R (R Z4809 u8 8) u72 72),Z495,Z495⟩,⟨Z1415,Z5874,Z1415,Z1415⟩,⟨(R u108 (R Z2292 u76 76) 108),(R Z6987 u118 118),(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,Z3028⟩,⟨⟨(R Z906 u17 17),(R (R Z4916 u12 12) u76 76),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1553,(R Z6152 u118 118),Z1553,Z1553⟩,⟨(R u108 (R u80 Z2468 80) 108),(R (R Z7361 u64 64) u128 128),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,(R Z3259 u128 128)⟩,⟨⟨Z1025,(R (R Z5010 u12 12) u76 76),Z1025,Z1025⟩,⟨Z1834,Z6504,Z1834,Z1834⟩,⟨Z2661,(R (R Z7732 u64 64) u128 128),Z2661,Z2661⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3719,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1099 24),(R (R Z5046 u12 12) u76 76),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u108 Z1864 108),(R (R Z6566 u64 64) u128 128),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u49 Z2682 49),Z7773,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R (R Z4740 u8 8) u12 12) u72 72) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1337,Z5448,Z1337,Z1337⟩,⟨Z2146,Z6808,Z2146,Z2146⟩,(R u113 Z2939 113)⟩,⟨⟨Z558,(R (R Z4835 u8 8) u72 72),Z558,Z558⟩,⟨(R Z1460 u76 76),(R Z6012 u118 118),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u109 Z2326 109),Z7092,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3051⟩,⟨⟨(R Z958 u17 17),(R (R Z4943 u12 12) u76 76),(R Z958 u17 17),(R Z958 u17 17)⟩,⟨(R u93 Z1595 93),Z6222,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2529 49),Z7522,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3774,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1154 24),Z5316,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1961,Z6620,Z1961,Z1961⟩,⟨(R u39 Z2795 39),(R (R Z7814 u64 64) u128 128),(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4765 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1360,Z5582,Z1360,Z1360⟩,⟨Z2206,(R Z6843 u118 118),Z2206,Z2206⟩,Z2976⟩,⟨⟨(R Z694 u16 16),(R (R Z4858 u8 8) u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1491 93),Z6062,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2360 109),Z7150,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u108 Z3094 108)⟩,⟨⟨(R Z986 u81 81),(R (R Z4965 u12 12) u76 76),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1755,Z6350,Z1755,Z1755⟩,⟨(R u49 Z2586 49),Z7601,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3843,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1203 24),Z5373,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u39 Z1999 39),Z6692,(R u39 Z1999 39),(R u39 Z1999 39)⟩,(R Z2834 u103 103)⟩,⟨⟨(R u65 Z434 65),(R (R Z4788 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1396,Z5757,Z1396,Z1396⟩,⟨(R u108 Z2269 108),(R Z6869 u118 118),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z2997⟩,⟨⟨Z776,(R (R Z4900 u8 8) u72 72),Z776,Z776⟩,⟨(R u29 Z1509 29),Z6118,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2409 109),(R Z7278 u118 118),(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R (R Z3205 u118 118) u128 128)⟩,⟨⟨Z1003,(R (R Z4993 u12 12) u76 76),Z1003,Z1003⟩,⟨(R (R Z1814 u97 97) u103 103),Z6426,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2626,Z7697,Z2626,Z2626⟩,Z3546⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3878,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R Z1278 u17 17),Z5405,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2073,Z6755,Z2073,Z2073⟩,(R u24 Z2859 24)⟩,⟨⟨Z505,(R (R Z4813 u8 8) u72 72),Z505,Z505⟩,⟨Z1422,Z5956,Z1422,Z1422⟩,⟨(R u45 Z2302 45),(R (R Z7015 u64 64) u128 128),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3032⟩,⟨⟨Z921,(R (R Z4920 u12 12) u76 76),Z921,Z921⟩,⟨(R u29 Z1557 29),Z6164,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2495 49),(R Z7383 u118 118),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3318⟩,⟨⟨Z1035,(R (R Z5016 u12 12) u76 76),Z1035,Z1035⟩,⟨Z1847,Z6524,Z1847,Z1847⟩,⟨Z2665,Z7739,Z2665,Z2665⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3737,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1114,(R (R Z5052 u12 12) u76 76),Z1114,Z1114⟩,⟨(R u45 Z1879 45),Z6578,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2731 u118 118),Z7785,(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z265,(R (R (R (R Z4745 u8 8) u12 12) u72 72) u76 76),Z265,Z265⟩,⟨Z1345,Z5480,Z1345,Z1345⟩,⟨(R u108 Z2164 108),(R Z6813 u118 118),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z2949⟩,⟨⟨(R Z562 u76 76),(R (R Z4839 u8 8) u72 72),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1465 u76 76),Z6024,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u45 Z2332 45),Z7099,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3061⟩,⟨⟨Z967,(R (R Z4950 u12 12) u76 76),Z967,Z967⟩,⟨(R (R Z1654 u88 88) u128 128),Z6238,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2550 113),(R Z7534 u118 118),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3799,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1174,Z5326,Z1174,Z1174⟩,⟨Z1972,(R Z6656 u118 118),Z1972,Z1972⟩,⟨(R u39 Z2803 39),(R (R Z7839 u64 64) u128 128),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z4771 u8 8) u72 72),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1380,Z5595,Z1380,Z1380⟩,⟨(R Z2213 u44 44),Z6848,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z2984⟩,⟨⟨(R u80 Z712 80),(R (R Z4867 u8 8) u72 72),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1495 93),Z6070,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2364 109),(R (R Z7169 u64 64) u128 128),(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z991,(R (R Z4975 u12 12) u76 76),Z991,Z991⟩,⟨(R Z1761 u97 97),Z6368,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2590 49),Z7608,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3854,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1210 24),Z5378,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u39 Z2032 39),(R (R Z6708 u64 64) u128 128),(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R Z2838 u103 103)⟩,⟨⟨(R u65 Z452 65),(R (R Z4795 u8 8) u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1407,Z5785,Z1407,Z1407⟩,⟨(R u108 Z2274 108),(R (R (R Z6877 u64 64) u118 118) u128 128),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3005⟩,⟨⟨(R u80 Z819 80),(R (R Z4904 u12 12) u76 76),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1529 93),Z6130,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2421 109),Z7324,(R u109 Z2421 109),(R u109 Z2421 109)⟩,(R Z3209 u118 118)⟩,⟨⟨(R u24 Z1007 24),(R (R Z4999 u12 12) u76 76),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1819,Z6436,Z1819,Z1819⟩,⟨Z2649,(R (R Z7704 u64 64) u128 128),Z2649,Z2649⟩,Z3574⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z3882,(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨(R u93 Z1292 93),Z5413,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2082 u72 72),Z6768,(R Z2082 u72 72),(R Z2082 u72 72)⟩,(R (R (R Z2888 u88 88) u118 118) u128 128)⟩,⟨⟨(R Z509 u76 76),(R (R Z4817 u8 8) u72 72),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1431,Z5968,Z1431,Z1431⟩,⟨(R u109 Z2314 109),(R (R Z7036 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3037⟩,⟨⟨Z926,(R (R Z4925 u12 12) u76 76),Z926,Z926⟩,⟨(R u29 Z1567 29),(R (R Z6168 u64 64) u128 128),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2507 113),(R (R Z7396 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3325⟩,⟨⟨Z1039,(R (R Z5020 u12 12) u76 76),Z1039,Z1039⟩,⟨Z1851,Z6536,Z1851,Z1851⟩,⟨Z2669,Z7744,Z2669,Z2669⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3759,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1143 u88 88) u118 118),Z5093,(R (R Z1143 u88 88) u118 118),(R (R Z1143 u88 88) u118 118)⟩,⟨Z1924,Z6592,Z1924,Z1924⟩,⟨Z2749,(R (R Z7795 u64 64) u128 128),Z2749,Z2749⟩⟩,⟨⟨Z282,(R (R (R (R Z4749 u8 8) u12 12) u72 72) u76 76),Z282,Z282⟩,⟨Z1350,Z5526,Z1350,Z1350⟩,⟨(R u108 Z2175 108),Z6830,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z2959⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4847 u8 8) u72 72),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1483 29),Z6032,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2336 45),Z7120,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3080⟩,⟨⟨Z971,(R (R Z4955 u12 12) u76 76),Z971,Z971⟩,⟨Z1730,Z6260,Z1730,Z1730⟩,⟨(R u113 Z2557 113),(R Z7552 u118 118),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3430⟩⟩,⟨⟨⟨Z87,Z3811,Z87,Z87⟩,⟨Z1193,Z5341,Z1193,Z1193⟩,⟨(R Z1976 u118 118),Z6664,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2809,(R (R (R Z7848 u64 64) u118 118) u128 128),Z2809,Z2809⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4777 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1385,Z5637,Z1385,Z1385⟩,⟨(R u108 Z2219 108),Z6853,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z2988⟩,⟨⟨(R Z747 u16 16),(R (R Z4874 u8 8) u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1499 93),Z6088,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2385 45),(R (R Z7226 u64 64) u128 128),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u24 Z995 24),(R (R Z4979 u12 12) u76 76),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u39 Z1770 39),(R (R Z6398 u64 64) u128 128),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2604 113),(R (R Z7629 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3861,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1219 24),Z5383,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u39 Z2038 39),Z6723,(R u39 Z2038 39),(R u39 Z2038 39)⟩,Z2843⟩,⟨⟨Z478,(R (R Z4799 u8 8) u72 72),Z478,Z478⟩,⟨Z1411,Z5847,Z1411,Z1411⟩,⟨(R u108 Z2282 108),(R (R Z6931 u64 64) u128 128),(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z3012⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4909 u12 12) u76 76),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1533 93),Z6138,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z7345,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,(R Z3234 u64 64)⟩,⟨⟨Z1018,(R (R Z5003 u12 12) u76 76),Z1018,Z1018⟩,⟨Z1825,(R (R Z6448 u64 64) u128 128),Z1825,Z1825⟩,⟨Z2653,(R (R Z7711 u64 64) u128 128),Z2653,Z2653⟩,Z3589⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3886,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1307,Z5427,Z1307,Z1307⟩,⟨(R u109 Z2110 109),(R (R Z6778 u64 64) u128 128),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R (R (R Z2892 u88 88) u118 118) u128 128)⟩,⟨⟨Z531,(R (R Z4823 u8 8) u72 72),Z531,Z531⟩,⟨Z1443,Z5988,Z1443,Z1443⟩,⟨(R u109 Z2318 109),Z7057,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3043⟩,⟨⟨(R Z931 u81 81),(R (R Z4933 u12 12) u76 76),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u93 Z1581 93),Z6192,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2515 113),Z7495,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3335⟩,⟨⟨(R u29 Z1044 29),(R (R Z5028 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u108 Z1855 108),Z6548,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2673,(R (R Z7758 u64 64) u128 128),Z2673,Z2673⟩,Z3651⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29708 ok29708)
