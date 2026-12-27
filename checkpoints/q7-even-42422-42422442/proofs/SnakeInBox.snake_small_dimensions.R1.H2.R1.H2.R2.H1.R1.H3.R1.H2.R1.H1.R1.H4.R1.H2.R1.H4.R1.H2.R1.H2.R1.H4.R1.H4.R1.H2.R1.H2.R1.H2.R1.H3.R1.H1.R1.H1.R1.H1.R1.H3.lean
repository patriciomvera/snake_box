import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s21977 : Store4 := (node (node (node (node (node (node (lf 1161938600137375748) (lf 8855220860888101011472) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1315106069726666756) (lf 13154607172) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 114912724082885) (lf 8560181044298291658772) (lf 114912724082885) (lf 114912724082885)) (lf 62129454063665)) (node (node (lf 11476787339) (lf 8855401012569777553438) (lf 11476787339) (lf 11476787339)) (node (lf 8781442908838841073806) (lf 1130517868833275972) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 972894631594852500) (lf 135252279214136) (lf 972894631594852500) (lf 972894631594852500)) (lf 17248985321)) (node (node (lf 10035389090457605750792) (lf 131953073193006) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 93696104730989123407855638) (lf 8707502788712033533960) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 141302345490641) (lf 1044953872617766960) (lf 141302345490641) (lf 141302345490641)) (lf 3162383)) (node (node (lf 87421443301523) (lf 698139315498287116) (lf 87421443301523) (lf 87421443301523)) (node (lf 8523341871) (lf 1098997065461956616) (lf 8523341871) (lf 8523341871)) (node (lf 16175145191) (lf 1153055659521998964) (lf 16175145191) (lf 16175145191)) (lf 3195235))) (node (node (node (lf 2483200005) (lf 95667712540696) (lf 2483200005) (lf 2483200005)) (node (lf 100067236438150) (lf 17181925504) (lf 100067236438150) (lf 100067236438150)) (node (lf 14966988999) (lf 7305739397988488773654) (lf 14966988999) (lf 14966988999)) (lf 132507057660081)) (node (node (lf 86321394720901) (lf 1425454) (lf 86321394720901) (lf 86321394720901)) (node (lf 106114751783085) (lf 138003206422598) (lf 106114751783085) (lf 106114751783085)) (node (lf 135804116066455) (lf 14497218640) (lf 135804116066455) (lf 135804116066455)) (lf 2056427)) (node (node (lf 936845489248256136) (lf 9371900852629469298742) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1405154423445291032) (lf 8559964864919107715080) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1925351) (lf 9445615772429915291704) (lf 1925351) (lf 1925351)) (lf 3408159)) (node (node (lf 7896026202252887867526) (lf 698140415144149006) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 96718788228421268288241712) (lf 129751768203276) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 132507057823949) (lf 3285391))) (node (node (node (lf 2617319431) (lf 123155772080156) (lf 2617319431) (lf 2617319431)) (node (lf 59926403915789) (lf 936839992360697894) (lf 59926403915789) (lf 59926403915789)) (node (lf 7583965261) (lf 1071975468637208598) (lf 7583965261) (lf 7583965261)) (lf 1675403390463148084)) (node (node (lf 1171471) (lf 1572928) (lf 1171471) (lf 1171471)) (node (lf 12148170899) (lf 1130537660848177232) (lf 12148170899) (lf 12148170899)) (node (lf 15101272217) (lf 135255903092846) (lf 15101272217) (lf 15101272217)) (lf 70926084087873)) (node (node (lf 46732801122309) (lf 139654083887216) (lf 46732801122309) (lf 46732801122309)) (node (lf 1548459) (lf 135249057988616) (lf 1548459) (lf 1548459)) (node (lf 16443580645) (lf 8560226106682844512324) (lf 16443580645) (lf 16443580645)) (lf 3391789)) (node (node (lf 101715094446217) (lf 10403086356) (lf 101715094446217) (lf 101715094446217)) (node (lf 117111747289221) (lf 135249460641806) (lf 117111747289221) (lf 117111747289221)) (lf 140203907735787) (lf 3416479))) (node (node (node (lf 1122313) (lf 131951999451166) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 1130531061630828592) (lf 1433647) (lf 1433647)) (node (lf 1080987069898653840) (lf 107763951239216) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 16577880247)) (node (node (lf 11745222791) (lf 100067101294636) (lf 11745222791) (lf 11745222791)) (node (lf 103916265447573) (lf 1153059509154873452) (lf 103916265447573) (lf 103916265447573)) (node (lf 630813) (lf 1071975469710950438) (lf 630813) (lf 630813)) (lf 3293443)) (node (node (lf 117110136348821) (lf 891797947497889800) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362575901) (lf 9445561702846107680776) (lf 4362575901) (lf 4362575901)) (node (lf 7449927751) (lf 1098997069622706246) (lf 7449927751) (lf 7449927751)) (lf 3473729)) (node (node (lf 86321998758028) (lf 1130511268676403222) (lf 86321998758028) (lf 86321998758028)) (node (lf 7047094343) (lf 108861583835156) (lf 7047094343) (lf 7047094343)) (lf 62129856946281) (lf 86871082516496)))) (node (node (node (node (lf 1138823) (lf 8855301925681393827856) (lf 1138823) (lf 1138823)) (node (lf 125906229436549) (lf 13959913552) (lf 125906229436549) (lf 125906229436549)) (node (lf 130306155323589) (lf 8707908119275567382548) (lf 130306155323589) (lf 130306155323589)) (lf 132507192107241)) (node (node (lf 24740957888523) (lf 98967589650476) (lf 24740957888523) (lf 24740957888523)) (node (lf 1450033) (lf 1130531062973005892) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 127556503011396) (lf 1761367) (lf 1761367)) (lf 16443449529)) (node (node (lf 114908697059469) (lf 105565196386356) (lf 114908697059469) (lf 114908697059469)) (node (lf 135801968320663) (lf 7674512142180183867400) (lf 135801968320663) (lf 135801968320663)) (node (lf 140752589668568) (lf 1153040263674855472) (lf 140752589668568) (lf 140752589668568)) (lf 3457297)) (node (node (lf 100615985504407) (lf 1130493675819008012) (lf 100615985504407) (lf 100615985504407)) (node (lf 12953575583) (lf 9003074032256896827400) (lf 12953575583) (lf 12953575583)) (node (lf 16040960235) (lf 9445804950002544263272) (lf 16040960235) (lf 16040960235)) (lf 3178857))) (node (node (node (lf 10000343173) (lf 131951596797976) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981531652230) (lf 891802896575283236) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040730767) (lf 9445561710542689075222) (lf 16040730767) (lf 16040730767)) (lf 9445818464107209818288)) (node (node (lf 112710479126669) (lf 112162266251316) (lf 112710479126669) (lf 112710479126669)) (node (lf 106114751766673) (lf 1071965573368102982) (lf 106114751766673) (lf 106114751766673)) (node (lf 9076770979996205891734) (lf 140751448047696) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1720445434923499582)) (node (node (lf 10134659219) (lf 112163071557696) (lf 10134659219) (lf 10134659219)) (node (lf 106115288719513) (lf 90169080578056) (lf 106115288719513) (lf 106115288719513)) (node (lf 1876069) (lf 972891881070002232) (lf 1876069) (lf 1876069)) (lf 3178789)) (node (node (lf 13745439023113) (lf 882790748645785614) (lf 13745439023113) (lf 13745439023113)) (node (lf 11806492703664571351088) (lf 7674638245168773726220) (lf 11806492703664571351088) (lf 11806492703664571351088)) (lf 1080994218402152620) (lf 3482023))) (node (node (node (lf 4765048839) (lf 8855220867485170778140) (lf 4765048839) (lf 4765048839)) (node (lf 103915728511141) (lf 1130531060959739942) (lf 103915728511141) (lf 103915728511141)) (node (lf 7583965201) (lf 9076843001849941131286) (lf 7583965201) (lf 7583965201)) (lf 16443662517)) (node (node (lf 87420906365067) (lf 123159530176596) (lf 87420906365067) (lf 87420906365067)) (node (lf 16308920467) (lf 127557845606504) (lf 16308920467) (lf 16308920467)) (node (lf 1826971) (lf 972874287541518372) (lf 1826971) (lf 1826971)) (lf 141304358904033)) (node (node (lf 117108257235091) (lf 1130481580922486792) (lf 117108257235091) (lf 117108257235091)) (node (lf 1564843) (lf 8707610875103090622472) (lf 1564843) (lf 1564843)) (node (lf 15906676933) (lf 1062968272469459012) (lf 15906676933) (lf 15906676933)) (lf 3211569)) (node (node (lf 828746454143238280) (lf 882790749048438804) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 125358554259588) (lf 8707800029585975410702) (lf 125358554259588) (lf 125358554259588)) (lf 16175194343) (lf 3441023))) (node (node (node (lf 84122371432581) (lf 94568603549726) (lf 84122371432581) (lf 84122371432581)) (node (lf 61026049777679) (lf 882806692436803640) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309182611) (lf 127555160834096) (lf 16309182611) (lf 16309182611)) (lf 16577781975)) (node (node (lf 9346855575561) (lf 116559775957036) (lf 9346855575561) (lf 9346855575561)) (node (lf 6936804533563976614036) (lf 1153059509289091182) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101321375) (lf 7674674293757002055728) (lf 15101321375) (lf 15101321375)) (lf 3482023)) (node (node (lf 7822230220957683957892) (lf 118757658787848) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953559197) (lf 8560172030501967134728) (lf 12953559197) (lf 12953559197)) (node (lf 16040927463) (lf 1098997070293794896) (lf 16040927463) (lf 16040927463)) (lf 3293509)) (node (node (lf 157234323775510) (lf 138003206029334) (lf 157234323775510) (lf 157234323775510)) (node (lf 5436383241) (lf 129752305074196) (lf 5436383241) (lf 5436383241)) (lf 70926084202601) (lf 105562780467216)))) (node (node (node (node (lf 1089541) (lf 116557896908816) (lf 1089541) (lf 1089541)) (node (lf 1026919682631049348) (lf 16846225512) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1062963875027697860) (lf 114359276273686) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 132507192074449)) (node (node (lf 42334217805837) (lf 131952938975276) (lf 42334217805837) (lf 42334217805837)) (node (lf 35737416622097) (lf 1130537660042870852) (lf 35737416622097) (lf 35737416622097)) (node (lf 135804250415315) (lf 140750642741316) (lf 135804250415315) (lf 135804250415315)) (lf 15638143161)) (node (node (lf 97316510998665) (lf 117659824472116) (lf 97316510998665) (lf 97316510998665)) (node (lf 9076626847213796245654) (lf 9076464691784659927048) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 942181) (lf 8781713125362212110384) (lf 942181) (lf 942181)) (lf 3277077)) (node (node (lf 118209782161559) (lf 936833944040112140) (lf 118209782161559) (lf 118209782161559)) (node (lf 17114325175) (lf 6493893502061884063756) (lf 17114325175) (lf 17114325175)) (lf 1941613) (lf 3342697))) (node (node (node (lf 11074117765) (lf 7822284261949826400280) (lf 11074117765) (lf 11074117765)) (node (lf 11611234443) (lf 1130533259848810532) (lf 11611234443) (lf 11611234443)) (node (lf 16040648847) (lf 972891878788300822) (lf 16040648847) (lf 16040648847)) (lf 7986913395)) (node (node (lf 112711552835717) (lf 105565330604086) (lf 112711552835717) (lf 112711552835717)) (node (lf 1080969475564880044) (lf 118761215713360) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14564384981) (lf 16376332404) (lf 14564384981) (lf 14564384981)) (lf 9445881521099734106302)) (node (node (lf 7748434236364146507923) (lf 131954281152576) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526453) (lf 107761266884616) (lf 12953526453) (lf 12953526453)) (node (lf 7047258149) (lf 1062968271664152632) (lf 7047258149) (lf 7047258149)) (lf 3309861)) (node (node (lf 1261021641035644936) (lf 1130517865209397262) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 9445602264933595545776) (lf 972886380558991372) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1080994217999302828) (lf 3277173))) (node (node (node (lf 13355786375) (lf 7822338307344378200092) (lf 13355786375) (lf 13355786375)) (node (lf 130304007577741) (lf 1130504673351368752) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027432081) (lf 114360215797796) (lf 14027432081) (lf 14027432081)) (lf 1103514964915290292)) (node (node (lf 9731956871) (lf 1835104) (lf 9731956871) (lf 9731956871)) (node (lf 31339638464533) (lf 138004682965102) (lf 31339638464533) (lf 31339638464533)) (node (lf 2056395) (lf 1071975469576732708) (lf 2056395) (lf 2056395)) (lf 17248821441)) (node (node (lf 86321931657349) (lf 16845438984) (lf 86321931657349) (lf 86321931657349)) (node (lf 1466523) (lf 7674638242969750470664) (lf 1466523) (lf 1466523)) (node (lf 15369543845) (lf 8707908145663846449220) (lf 15369543845) (lf 15369543845)) (lf 3178809)) (node (node (lf 972878684850667656) (lf 1130517865612050452) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1468229559387742214) (lf 82473304375316) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 16175194287) (lf 6346364587667236257808))) (node (node (node (lf 83572078723204) (lf 8855256897381701435422) (lf 83572078723204) (lf 83572078723204)) (node (lf 97318524477583) (lf 1130517868027969592) (lf 97318524477583) (lf 97318524477583)) (node (lf 119311307530437) (lf 140749300564016) (lf 119311307530437) (lf 119311307530437)) (lf 16577896681)) (node (node (lf 44531361898505) (lf 7527082325669036064814) (lf 44531361898505) (lf 44531361898505)) (node (lf 9002857884217955877012) (lf 6493884492663606050824) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2089183) (lf 7674728336952530599984) (lf 2089183) (lf 2089183)) (lf 3227913)) (node (node (lf 30238650343447) (lf 1130533257969762312) (lf 30238650343447) (lf 30238650343447)) (node (lf 1564735) (lf 972886380290555912) (lf 1564735) (lf 1564735)) (node (lf 16577847527) (lf 8781713142954398154832) (lf 16577847527) (lf 16577847527)) (lf 3424599)) (node (node (lf 999903581552459926) (lf 11007123492) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1925323) (lf 7305739396888977145876) (lf 1925323) (lf 1925323)) (lf 62129856716849) (lf 139647641436176)))) (node (node (node (node (lf 4630585349) (lf 131951059927056) (lf 4630585349) (lf 4630585349)) (node (lf 1324114369164140550) (lf 16846323828) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1062963875027648652) (lf 130851950936086) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 141303419347177)) (node (node (lf 95117487743115) (lf 112161863598126) (lf 95117487743115) (lf 95117487743115)) (node (lf 62126769446957) (lf 1153059506470518852) (lf 62126769446957) (lf 62126769446957)) (node (lf 135804250415303) (lf 129755660517446) (lf 135804250415303) (lf 135804250415303)) (lf 1153056760108089528)) (node (node (lf 792713258540826760) (lf 7896125297933001785398) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 35737953558581) (lf 7231799291609604079624) (lf 35737953558581) (lf 35737953558581)) (node (lf 1594336947366314084) (lf 7674728341350577111096) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3375385)) (node (node (lf 118208171532423) (lf 1130531059214909452) (lf 118208171532423) (lf 118208171532423)) (node (lf 9371810785588483047582) (lf 101164465455116) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 13429720636300764741676) (lf 3309933))) (node (node (node (lf 13221798021) (lf 98966515908636) (lf 13221798021) (lf 13221798021)) (node (lf 1417261) (lf 1153011674963247140) (lf 1417261) (lf 1417261)) (node (lf 1071978771065159822) (lf 9002947939163911618582) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 16309182643)) (node (node (lf 7527046280383705464964) (lf 112163071557696) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1080969475564863632) (lf 1130533262801600592) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14564384921) (lf 130857453863016) (lf 14564384921) (lf 14564384921)) (lf 2105473)) (node (node (lf 46731190542357) (lf 139651667968076) (lf 46731190542357) (lf 46731190542357)) (node (lf 516157) (lf 127552476479496) (lf 516157) (lf 516157)) (node (lf 7852564549) (lf 972886384317087812) (lf 7852564549) (lf 7852564549)) (lf 3227943)) (node (node (lf 119307280507029) (lf 1130531059349127182) (lf 119307280507029) (lf 119307280507029)) (node (lf 1153027620096901296) (lf 96766553096206) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 13503584177088541573222) (lf 3277175))) (node (node (node (lf 11208417415) (lf 131951865233436) (lf 11208417415) (lf 11208417415)) (node (lf 8707655931444491223180) (lf 936845489918836784) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 132506252353741) (lf 101166210285606) (lf 132506252353741) (lf 132506252353741)) (lf 13798732086116386390070)) (node (node (lf 10671480971) (lf 6641611587432091074604) (lf 10671480971) (lf 10671480971)) (node (lf 93089501971846011145191444) (lf 1130537662458789992) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 794701) (lf 972885282792177702) (lf 794701) (lf 794701)) (lf 3187075)) (node (node (lf 117108257235077) (lf 1130500272620437512) (lf 117108257235077) (lf 117108257235077)) (node (lf 2056347) (lf 7674674271766769500168) (lf 2056347) (lf 2056347)) (node (lf 7986815079) (lf 9445669823322025230406) (lf 7986815079) (lf 7986815079)) (lf 3391803)) (node (node (lf 1269907) (lf 1130537656821645332) (lf 1269907) (lf 1269907)) (node (lf 126458200121478) (lf 90169885884436) (lf 126458200121478) (lf 126458200121478)) (lf 16040911023) (lf 9371648630159615164432))) (node (node (node (lf 1006739467) (lf 7896125284738862252062) (lf 1006739467) (lf 1006739467)) (node (lf 131403384938639) (lf 1130537659237564472) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704738771141) (lf 14497022008) (lf 134704738771141) (lf 134704738771141)) (lf 17249001657)) (node (node (lf 44533509398541) (lf 8855301942174068244526) (lf 44533509398541) (lf 44533509398541)) (node (lf 65424767508519) (lf 5460875831733246869512) (lf 65424767508519) (lf 65424767508519)) (node (lf 8657838161) (lf 972891880533131312) (lf 8657838161) (lf 8657838161)) (lf 3178765)) (node (node (lf 47830836371475) (lf 1107970729612066824) (lf 47830836371475) (lf 47830836371475)) (node (lf 8523358271) (lf 8560226073697495678984) (lf 8523358271) (lf 8523358271)) (node (lf 16577781927) (lf 1099008065946943596) (lf 16577781927) (lf 16577781927)) (lf 3490145)) (node (node (lf 29140078338053) (lf 11812429872) (lf 29140078338053) (lf 29140078338053)) (node (lf 44535388872717) (lf 7305793440084505690132) (lf 44535388872717) (lf 44535388872717)) (lf 70926084186193) (lf 8855211853688846254096))))) (node (node (node (node (node (lf 1106053) (lf 95667175669776) (lf 1106053) (lf 1106053)) (node (lf 1315106070263537668) (lf 16845930564) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 114912724082829) (lf 8560226080294565445652) (lf 114912724082829) (lf 114912724082829)) (lf 70926083956785)) (node (node (lf 13624270987) (lf 131951999451166) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959783715651726) (lf 118760410406980) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1098997070630109332) (lf 108864805060676) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 17248985305)) (node (node (lf 10035389090457605734408) (lf 139649654702126) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 101717107859607) (lf 81372987424776) (lf 101717107859607) (lf 101717107859607)) (node (lf 141302345441489) (lf 1062968271127281712) (lf 141302345441489) (lf 141302345441489)) (lf 3211535)) (node (node (lf 100615582834835) (lf 698140415009931276) (lf 100615582834835) (lf 100615582834835)) (node (lf 8523341855) (lf 1108004264716713992) (lf 8523341855) (lf 8523341855)) (node (lf 16175145189) (lf 8781713156148537688168) (lf 16175145189) (lf 16175145189)) (lf 3228003))) (node (node (node (lf 4630683653) (lf 98966247473176) (lf 4630683653) (lf 4630683653)) (node (lf 126456052433063) (lf 1130500274499485732) (lf 126456052433063) (lf 126456052433063)) (node (lf 16040730823) (lf 7674674279463350894614) (lf 16040730823) (lf 16040730823)) (lf 132506789224625)) (node (node (lf 95117487743109) (lf 139649654702126) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318524526737) (lf 1044943975603830854) (lf 97318524526737) (lf 97318524526737)) (node (lf 9076798002144061571270) (lf 127557308317776) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2089087)) (node (node (lf 936845489248239752) (lf 8855401025763917086774) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1405158271937314840) (lf 8707538817509052563464) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1990887) (lf 7674737348549831868472) (lf 1990887) (lf 1990887)) (lf 3440927)) (node (node (lf 7896026205551489900678) (lf 10403037198) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11806492703664705601592) (lf 135249326424076) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 132507057823917) (lf 3342703))) (node (node (node (lf 1543626759) (lf 1277980) (lf 1543626759) (lf 1543626759)) (node (lf 90673421238059478307651596) (lf 1130517866820010022) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436448785) (lf 1153040261930024982) (lf 5436448785) (lf 5436448785)) (lf 13724904574675183108148)) (node (node (lf 17043571204107) (lf 139650862661696) (lf 17043571204107) (lf 17043571204107)) (node (lf 16308936883) (lf 1107999867945271376) (lf 16308936883) (lf 16308936883)) (node (lf 1827027) (lf 135256305746036) (lf 1827027) (lf 1827027)) (lf 17249067249)) (node (node (lf 83418980840614172431630340) (lf 698134917183275016) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1548443) (lf 140746616209416) (lf 1548443) (lf 1548443)) (node (lf 15638241477) (lf 8707800059272789360708) (lf 15638241477) (lf 15638241477)) (lf 3457325)) (node (node (lf 119307280490633) (lf 738675560972320788) (lf 119307280490633) (lf 119307280490633)) (node (lf 125358554316997) (lf 7674638246268285353998) (lf 125358554316997) (lf 125358554316997)) (lf 16175194347) (lf 3359103))) (node (node (node (lf 1677860873) (lf 1294366) (lf 1677860873) (lf 1677860873)) (node (lf 26941189316623) (lf 1130533260654116912) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430150867) (lf 108863462883376) (lf 14430150867) (lf 14430150867)) (lf 17114783975)) (node (node (lf 11745353871) (lf 8855301941074556616748) (lf 11745353871) (lf 11745353871)) (node (lf 101716973625493) (lf 1099009161364930670) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101321431) (lf 1098997067475222566) (lf 15101321431) (lf 15101321431)) (lf 3326211)) (node (node (lf 7822122132367603810436) (lf 1130512367248523272) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4094074925) (lf 7305793433487435923464) (lf 4094074925) (lf 4094074925)) (node (lf 7449927719) (lf 1153040265151250502) (lf 7449927719) (lf 7449927719)) (lf 3506497)) (node (node (lf 103364630364308) (lf 1130512368188047382) (lf 103364630364308) (lf 103364630364308)) (node (lf 5436399625) (lf 114359142055956) (lf 5436399625) (lf 5436399625)) (lf 70926084202605) (lf 94567664025616)))) (node (node (node (node (lf 1204359) (lf 105562780467216) (lf 1204359) (lf 1204359)) (node (lf 98967590576260) (lf 1769627) (lf 98967590576260) (lf 98967590576260)) (node (lf 114912724033677) (lf 101165136543766) (lf 114912724033677) (lf 114912724033677)) (lf 141303419363565)) (node (node (lf 24740957921293) (lf 105564659515436) (lf 24740957921293) (lf 24740957921293)) (node (lf 35737416622125) (lf 1130533261996294212) (lf 35737416622125) (lf 35737416622125)) (node (lf 65426780905495) (lf 129755526299716) (lf 65426780905495) (lf 65426780905495)) (lf 17248887001)) (node (node (lf 97316511015049) (lf 7822338320538517733428) (lf 97316511015049) (lf 97316511015049)) (node (lf 7010591510958326464662) (lf 8559955857719852957704) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 140752589668560) (lf 8707908134668730171440) (lf 140752589668560) (lf 140752589668560)) (lf 3522833)) (node (node (lf 118208171548823) (lf 1130500272888872972) (lf 118208171548823) (lf 118208171548823)) (node (lf 17114341567) (lf 9445795890026731372552) (lf 17114341567) (lf 17114341567)) (node (lf 15906726091) (lf 9445804952201567518828) (lf 15906726091) (lf 15906726091)) (lf 3211625))) (node (node (node (lf 11074084997) (lf 1245208) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 1130512369127571492) (lf 1400875) (lf 1400875)) (node (lf 16040681671) (lf 7674728322658879438870) (lf 16040681671) (lf 16040681671)) (lf 9445818464106941382832)) (node (node (lf 112711552868493) (lf 116560312827956) (lf 112711552868493) (lf 112711552868493)) (node (lf 132504104607917) (lf 1130534361642156102) (lf 132504104607917) (lf 132504104607917)) (node (lf 9076798002144061472918) (lf 15571026024) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1720445434923434046)) (node (node (lf 14161191059) (lf 9371864829330008408128) (lf 14161191059) (lf 14161191059)) (node (lf 12953526455) (lf 91268592222216) (lf 12953526455) (lf 12953526455)) (node (lf 7315726437) (lf 8560226100085774745656) (lf 7315726437) (lf 7315726437)) (lf 3195173)) (node (node (lf 31337759301653) (lf 1130511268139532302) (lf 31337759301653) (lf 31337759301653)) (node (lf 141300197744825) (lf 972874285930905612) (lf 141300197744825) (lf 141300197744825)) (lf 8855504637150434525356) (lf 3178869))) (node (node (node (lf 9597689991) (lf 7084360458003596869660) (lf 9597689991) (lf 9597689991)) (node (lf 97318390243469) (lf 1130533259983028262) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192721) (lf 9445777883324803252246) (lf 62128917192721) (lf 62128917192721)) (lf 16443547861)) (node (node (lf 96216999387275) (lf 131955623329876) (lf 96216999387275) (lf 96216999387275)) (node (lf 1089971177462849682) (lf 138004280311912) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1728715) (lf 972885282657959972) (lf 1728715) (lf 1728715)) (lf 141304358772929)) (node (node (lf 99516339626131) (lf 1130484879457419272) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564827) (lf 6789194527430081380360) (lf 1564827) (lf 1564827)) (node (lf 15906676901) (lf 1071975471724216388) (lf 15906676901) (lf 15906676901)) (lf 3244337)) (node (node (lf 972861642219094152) (lf 1130511268542185492) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1026937276964839556) (lf 1062968268845580302) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 132507192058031) (lf 3473791))) (node (node (node (lf 684626317392527492) (lf 95668115193886) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 91276186993368266130636814) (lf 1130511270958104632) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1089988771796639890) (lf 129754184122416) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 16577781943)) (node (node (lf 26939175854093) (lf 123156845821996) (lf 26939175854093) (lf 26939175854093)) (node (lf 9002857885867424759972) (lf 5239505895649074839560) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1827031) (lf 972878686393401392) (lf 1827031) (lf 1827031)) (lf 3547567)) (node (node (lf 7822230220957885309060) (lf 138003205914632) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12685058221) (lf 8707745983091911983112) (lf 12685058221) (lf 12685058221)) (node (lf 16577798375) (lf 1153040265822339152) (lf 16577798375) (lf 16577798375)) (lf 3342661)) (node (node (lf 157234323775502) (lf 1130531059885998102) (lf 157234323775502) (lf 157234323775502)) (node (lf 7046995977) (lf 135249863294996) (lf 7046995977) (lf 7046995977)) (lf 62129856913489) (lf 112159850332176)))) (node (node (node (node (lf 872488965) (lf 9371900831738748370960) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 15838961772) (lf 1368103) (lf 1368103)) (node (lf 936861435992506508) (lf 14496743446) (lf 936861435992506508) (lf 936861435992506508)) (lf 132507192074417)) (node (node (lf 80999653353768227677749252) (lf 1409068) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 62126769446959) (lf 1107993270875504708) (lf 62126769446959) (lf 62126769446959)) (node (lf 119311441748119) (lf 114362497499206) (lf 119311441748119) (lf 119311441748119)) (lf 1153056760913526968)) (node (node (lf 114908697043081) (lf 123157382692916) (lf 114908697043081) (lf 114908697043081)) (node (lf 9076653869361651826838) (lf 9445399573259522048008) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 876647) (lf 9445795912016963928112) (lf 876647) (lf 876647)) (lf 3162391)) (node (node (lf 100615985488019) (lf 118757658820620) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819226783) (lf 7674485122781442850828) (lf 12819226783) (lf 12819226783)) (lf 62129722466349) (lf 3195245))) (node (node (node (lf 13221601413) (lf 6715326497336932417564) (lf 13221601413) (lf 13221601413)) (node (lf 15772000427) (lf 1071946881670430756) (lf 15772000427) (lf 15772000427)) (node (lf 1071978771065159878) (lf 8560226081394077073430) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 16443662547)) (node (node (lf 112711552966797) (lf 123157516910646) (lf 112711552966797) (lf 112711552966797)) (node (lf 1080961229026328720) (lf 138003206504528) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 119311441764505) (lf 16510550134) (lf 119311441764505) (lf 119311441764505)) (lf 9445881521099733975230)) (node (node (lf 1220629) (lf 139650862661696) (lf 1220629) (lf 1220629)) (node (lf 12416622745) (lf 108860778528776) (lf 12416622745) (lf 12416622745)) (node (lf 7852630117) (lf 1071975470918910008) (lf 7852630117) (lf 7852630117)) (lf 3326245)) (node (node (lf 1261038683667218440) (lf 118757658837006) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1153027620231151800) (lf 972891878117212172) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1957999) (lf 3342709))) (node (node (node (lf 10134610055) (lf 8855355975473992138780) (lf 10134610055) (lf 10134610055)) (node (lf 130303739076749) (lf 882802294390292528) (lf 130303739076749) (lf 130303739076749)) (node (lf 16175079633) (lf 14496858148) (lf 16175079633) (lf 16175079633)) (lf 2023543)) (node (node (lf 10671497359) (lf 1966192) (lf 10671497359) (lf 10671497359)) (node (lf 64325255864357) (lf 1130533264412213352) (lf 64325255864357) (lf 64325255864357)) (node (lf 1663131) (lf 1153040262869549092) (lf 1663131) (lf 1663131)) (lf 141303419248833)) (node (node (lf 99516339658901) (lf 738675560167014408) (lf 99516339658901) (lf 99516339658901)) (node (lf 2056371) (lf 972874285662470152) (lf 2056371) (lf 2056371)) (node (lf 9003074085041038983332) (lf 972891882009526342) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3211577)) (node (node (lf 972878684850651272) (lf 1130533258775068692) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 15503909063) (lf 7674521155976508391444) (lf 15503909063) (lf 15503909063)) (lf 17114718443) (lf 85771570872336))) (node (node (node (lf 83572548509830) (lf 100066161770526) (lf 83572548509830) (lf 83572548509830)) (node (lf 131403519221927) (lf 138003206307896) (lf 131403519221927) (lf 131403519221927)) (node (lf 119311307530389) (lf 107764488110136) (lf 119311307530389) (lf 119311307530389)) (lf 16577896633)) (node (node (lf 44533509398543) (lf 98967723868206) (lf 44533509398543) (lf 44533509398543)) (node (lf 9002857885867424645268) (lf 6789032397843495747592) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1826975) (lf 972885283463266352) (lf 1826975) (lf 1826975)) (lf 3260681)) (node (node (lf 47830836387863) (lf 1071941932593037320) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362592311) (lf 8560181037701221892104) (lf 4362592311) (lf 4362592311)) (node (lf 16040911047) (lf 9003074071839315427408) (lf 16040911047) (lf 16040911047)) (lf 3490135)) (node (node (lf 999903581552459918) (lf 16845668388) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1663115) (lf 7674674278363839266836) (lf 1663115) (lf 1663115)) (lf 70926084186217) (lf 6420241635954756255760)))) (node (node (node (node (lf 1409392645) (lf 139647641436176) (lf 1409392645) (lf 1409392645)) (node (lf 10847144912193109417990) (lf 16510050422) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14027415751) (lf 135249997512726) (lf 14027415751) (lf 14027415751)) (lf 132507057856721)) (node (node (lf 112709673787531) (lf 117659421818926) (lf 112709673787531) (lf 112709673787531)) (node (lf 62125695672337) (lf 936857584546742342) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311441649815) (lf 130855172161606) (lf 119311441649815) (lf 119311441649815)) (lf 1153055660596461752)) (node (node (lf 936828446616682632) (lf 112162400469046) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 31339772813337) (lf 7305586267904576503816) (lf 31339772813337) (lf 31339772813337)) (node (lf 1892581) (lf 972885284000137272) (lf 1892581) (lf 1892581)) (lf 3424537)) (node (node (lf 118209782210711) (lf 1130533258238197772) (lf 118209782210711) (lf 118209782210711)) (node (lf 1581121) (lf 107761535320076) (lf 1581121) (lf 1581121)) (lf 13429734148748914294828) (lf 3162479))) (node (node (node (lf 1105927) (lf 105563585773596) (lf 1105927) (lf 1105927)) (node (lf 26941055082509) (lf 882796796832153638) (lf 26941055082509) (lf 26941055082509)) (node (lf 1071978771065127054) (lf 9076734915458884042774) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 9224480056519836713138)) (node (node (lf 7527046286980976582794) (lf 116561118134336) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1466419) (lf 1071971070926241872) (lf 1466419) (lf 1466419)) (node (lf 15101272277) (lf 135255500439656) (lf 15101272277) (lf 15101272277)) (lf 70927023743073)) (node (node (lf 46732801155093) (lf 131955623329876) (lf 46732801155093) (lf 46732801155093)) (node (lf 1414164371881738282) (lf 129751499767816) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 7852564517) (lf 8560181070686570725444) (lf 7852564517) (lf 7852564517)) (lf 3260711)) (node (node (lf 101715094462601) (lf 1130533258372415502) (lf 101715094462601) (lf 101715094462601)) (node (lf 1613893) (lf 101164599672846) (lf 1613893) (lf 1613893)) (lf 13503521126143666995246) (lf 3449251))) (node (node (node (lf 13355901063) (lf 95668115193886) (lf 13355901063) (lf 13355901063)) (node (lf 8707709976289488486540) (lf 1130517867491098672) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123709085556881) (lf 14496874534) (lf 123709085556881) (lf 123709085556881)) (lf 13798700558169410289718)) (node (node (lf 11745222795) (lf 7084333445201925619756) (lf 11745222795) (lf 11745222795)) (node (lf 93091568025198314593337380) (lf 1130538761970434152) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 794653) (lf 972891879862042662) (lf 794653) (lf 794653)) (lf 3195139)) (node (node (lf 117110136316053) (lf 828747552714588168) (lf 117110136316053) (lf 117110136316053)) (node (lf 9224227824150015983770) (lf 972878683709046792) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7047274567) (lf 1044953874094161990) (lf 7047274567) (lf 7047274567)) (lf 3350935)) (node (node (lf 1269899) (lf 10403102742) (lf 1269899) (lf 1269899)) (node (lf 5436399685) (lf 96766955749396) (lf 5436399685) (lf 5436399685)) (lf 17114718383) (lf 86871082516496))) (node (node (node (lf 9597722763) (lf 112160789856286) (lf 9597722763) (lf 9597722763)) (node (lf 131404458745999) (lf 891820488761327684) (lf 131404458745999) (lf 131404458745999)) (node (lf 119311307415701) (lf 127555697705016) (lf 119311307415701) (lf 119311307415701)) (lf 16577798361)) (node (node (lf 44533509398537) (lf 105564793733166) (lf 44533509398537) (lf 44533509398537)) (node (lf 65424767508503) (lf 78074452492296) (lf 65424767508503) (lf 65424767508503)) (node (lf 193522637217872) (lf 8560226095687728234544) (lf 193522637217872) (lf 193522637217872)) (lf 3195149)) (node (node (lf 47830836371463) (lf 1130538755527983112) (lf 47830836371463) (lf 47830836371463)) (node (lf 4228309023) (lf 9445669789237164769288) (lf 4228309023) (lf 4228309023)) (node (lf 15503777959) (lf 1153051261475487852) (lf 15503777959) (lf 15503777959)) (lf 3514795)) (node (node (lf 55528894341157) (lf 16845766704) (lf 55528894341157) (lf 55528894341157)) (node (lf 59928820162573) (lf 7674728321559367811092) (lf 59928820162573) (lf 59928820162573)) (lf 70926084186161) (lf 94567664025616))))) (node (node (node (node (node (lf 1138821) (lf 98965710602256) (lf 1138821) (lf 1138821)) (node (lf 10773348927599370608644) (lf 13288824902) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 130305886871749) (lf 8707800032884510294036) (lf 130305886871749) (lf 130305886871749)) (lf 111225898279995991998988336)) (node (node (lf 7453250302387237781643) (lf 139648580960286) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959783715618958) (lf 138003206406212) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1098995421161226388) (lf 114362363281476) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 17248985273)) (node (node (lf 79724190736521) (lf 100067638165556) (lf 79724190736521) (lf 79724190736521)) (node (lf 135802102669479) (lf 7231790284410349322248) (lf 135802102669479) (lf 135802102669479)) (node (lf 1153045214564909264) (lf 1071975470382039088) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3244303)) (node (node (lf 118207768879251) (lf 10403020812) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953575607) (lf 1153040260990500872) (lf 12953575607) (lf 12953575607)) (node (lf 131957033582820) (lf 9003074085033454960744) (lf 131957033582820) (lf 131957033582820)) (lf 3309923))) (node (node (node (lf 4630814725) (lf 100065759117336) (lf 4630814725) (lf 4630814725)) (node (lf 126455515504774) (lf 1130504672546062372) (lf 126455515504774) (lf 126455515504774)) (node (lf 14027382927) (lf 8560117995003019984918) (lf 14027382927) (lf 14027382927)) (lf 9445818464107210014896)) (node (node (lf 112709673787525) (lf 100067638165556) (lf 112709673787525) (lf 112709673787525)) (node (lf 132503030849709) (lf 1130531063107223622) (lf 132503030849709) (lf 132503030849709)) (node (lf 8191327264458147414166) (lf 129756331606096) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 70927023792239)) (node (node (lf 1204243) (lf 131953610063926) (lf 1204243) (lf 1204243)) (node (lf 101717107974297) (lf 9076473698983914684424) (lf 101717107974297) (lf 101717107974297)) (node (lf 1990891) (lf 972886383511781432) (lf 1990891) (lf 1990891)) (lf 3473695)) (node (node (lf 7896026205551422750854) (lf 738675560569667598) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11806492703664705601584) (lf 7674584201973245181964) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 132507057627309) (lf 3375473))) (node (node (node (lf 2617368583) (lf 8855211860285916020764) (lf 2617368583) (lf 2617368583)) (node (lf 97318390292645) (lf 138003206160422) (lf 97318390292645) (lf 97318390292645)) (node (lf 7584096337) (lf 8707908120375079010326) (lf 7584096337) (lf 7584096337)) (lf 1675403389523623988)) (node (node (lf 25840603766799) (lf 123158993305676) (lf 25840603766799) (lf 25840603766799)) (node (lf 12282388627) (lf 1130538760359821392) (lf 12282388627) (lf 12282388627)) (node (lf 1827019) (lf 140753998184566) (lf 1827019) (lf 1827019)) (lf 17249067233)) (node (node (lf 86321931657363) (lf 1130480481410842632) (lf 86321931657363) (lf 86321931657363)) (node (lf 2056381) (lf 972867688592605192) (lf 2056381) (lf 2056381)) (node (lf 15638241445) (lf 9445669822222513602628) (lf 15638241445) (lf 15638241445)) (lf 3457327)) (node (node (lf 119309428007061) (lf 1130493676355878932) (lf 119309428007061) (lf 119309428007061)) (node (lf 116561924366468) (lf 8707655914397899292686) (lf 116561924366468) (lf 116561924366468)) (lf 132507192090799) (lf 3383707))) (node (node (node (lf 9739988966106397196292) (lf 139648580960286) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 61026184060967) (lf 1130534360165761072) (lf 61026184060967) (lf 61026184060967)) (node (lf 14295916691) (lf 114361021104176) (lf 14295916691) (lf 14295916691)) (lf 17114783959)) (node (node (lf 6420178585566483398790) (lf 105564659515436) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 134702591025317) (lf 1130537662861443182) (lf 134702591025317) (lf 134702591025317)) (node (lf 1843423) (lf 1153040263003766822) (lf 1843423) (lf 1843423)) (lf 3350935)) (node (node (lf 7822230220957885309074) (lf 936833943771676680) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953559221) (lf 7674728314962298044424) (lf 12953559221) (lf 12953559221)) (node (lf 7986798631) (lf 1044953874765250640) (lf 7986798631) (lf 7986798631)) (lf 3522881)) (node (node (lf 103364630364300) (lf 936833944711200790) (lf 103364630364300) (lf 103364630364300)) (node (lf 7047012361) (lf 14496727060) (lf 7047012361) (lf 7047012361)) (lf 62129856946257) (lf 95667175669776)))) (node (node (node (node (lf 1204363) (lf 9371810759746200797200) (lf 1204363) (lf 1204363)) (node (lf 125355869642884) (lf 2056408) (lf 125355869642884) (lf 125355869642884)) (node (lf 130306155323533) (lf 107762206408726) (lf 130306155323533) (lf 130306155323533)) (lf 132507192107217)) (node (node (lf 42333143965709) (lf 112161729380396) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941189365777) (lf 1071964473856475204) (lf 26941189365777) (lf 26941189365777)) (node (lf 188024407908374) (lf 130855037943876) (lf 188024407908374) (lf 188024407908374)) (lf 17248886969)) (node (node (lf 114908697059465) (lf 112162266251316) (lf 114908697059465) (lf 114908697059465)) (node (lf 9076653869361651925158) (lf 8707529810309797806088) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 140752589619408) (lf 8781695110963702595632) (lf 140752589619408) (lf 140752589619408)) (lf 3195157)) (node (node (lf 100615582834823) (lf 882790748511567884) (lf 100615582834823) (lf 100615582834823)) (node (lf 12819292335) (lf 9445804897225986129928) (lf 12819292335) (lf 12819292335)) (lf 16040943787) (lf 3228009))) (node (node (node (lf 13221568645) (lf 139648178307096) (lf 13221568645) (lf 13221568645)) (node (lf 3154485291) (lf 118758262923300) (lf 3154485291) (lf 3154485291)) (node (lf 13624729743) (lf 8560172038198548529174) (lf 13624729743) (lf 13624729743)) (lf 9445818463007429755056)) (node (node (lf 95118293049477) (lf 123157382692916) (lf 95118293049477) (lf 95118293049477)) (node (lf 132503030833297) (lf 1130537660177088582) (lf 132503030833297) (lf 132503030833297)) (node (lf 9076798001593970114710) (lf 15839461484) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1720444884563640382)) (node (node (lf 12013723795) (lf 116561118134336) (lf 12013723795) (lf 12013723795)) (node (lf 12416639129) (lf 96766150443016) (lf 12416639129) (lf 12416639129)) (node (lf 7852597349) (lf 8707800052675719594040) (lf 7852597349) (lf 7852597349)) (lf 3227941)) (node (node (lf 31337759301641) (lf 1130512367651176462) (lf 31337759301641) (lf 31337759301641)) (node (lf 141300197744817) (lf 7674674273965792755724) (lf 141300197744817) (lf 141300197744817)) (lf 1080994218401956012) (lf 3195253))) (node (node (node (lf 10134560903) (lf 7527082315773431414812) (lf 10134560903) (lf 10134560903)) (node (lf 130304007577765) (lf 1071947981182058534) (lf 130304007577765) (lf 130304007577765)) (node (lf 15101206733) (lf 96768029491236) (lf 15101206733) (lf 15101206733)) (lf 16443547829)) (node (node (lf 9731956875) (lf 1736788) (lf 9731956875) (lf 9731956875)) (node (lf 1482805) (lf 138004548747372) (lf 1482805) (lf 1482805)) (node (lf 2056403) (lf 972886382169604132) (lf 2056403) (lf 2056403)) (lf 17248952545)) (node (node (lf 117108525670547) (lf 1130485978969063432) (lf 117108525670547) (lf 117108525670547)) (node (lf 2056383) (lf 7231916385199915925512) (lf 2056383) (lf 2056383)) (node (lf 16443547845) (lf 1098997069488488516) (lf 16443547845) (lf 16443547845)) (lf 3391797)) (node (node (lf 972878684850667668) (lf 1130512368053829652) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1630279) (lf 1153040261393154062) (lf 1630279) (lf 1630279)) (lf 17114734831) (lf 3506559))) (node (node (node (lf 684626317392527492) (lf 98966650126366) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 131403519221931) (lf 1130512370469748792) (lf 131403519221931) (lf 131403519221931)) (node (lf 1744981) (lf 134152230699056) (lf 1744981) (lf 1744981)) (lf 16577650871)) (node (node (lf 44531361898509) (lf 131952938975276) (lf 44531361898509) (lf 44531361898509)) (node (lf 9002857885867424759956) (lf 5460866824533992112136) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 17114587351) (lf 9445561724836340236336) (lf 17114587351) (lf 17114587351)) (lf 3178761)) (node (node (lf 1237015) (lf 1044920334828765192) (lf 1237015) (lf 1237015)) (node (lf 12685058205) (lf 9445615746041636225032) (lf 12685058205) (lf 12685058205)) (node (lf 15638257863) (lf 8707908152260916215888) (lf 15638257863) (lf 15638257863)) (lf 3162439)) (node (node (lf 855771350710796430) (lf 1071941933532561430) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 7047094281) (lf 140747421515796) (lf 7047094281) (lf 7047094281)) (lf 62129856913457) (lf 131951059927056)))) (node (node (node (node (lf 1409359877) (lf 117657408552976) (lf 1409359877) (lf 1409359877)) (node (lf 1324087980348203014) (lf 16846258284) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1062963875027697804) (lf 127553416003606) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 141303419363537)) (node (node (lf 81000834017446539126980612) (lf 100067235512366) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62125695688721) (lf 1130538759554515012) (lf 62125695688721) (lf 62125695688721)) (node (lf 122610110881991) (lf 14497136710) (lf 122610110881991) (lf 122610110881991)) (lf 1153056760913395896)) (node (node (lf 114910844559501) (lf 131953475846196) (lf 114910844559501) (lf 114910844559501)) (node (lf 9076653868811560468630) (lf 82472499068936) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942183) (lf 9445804919216218685488) (lf 942183) (lf 942183)) (lf 3211543)) (node (node (lf 118208171532435) (lf 138003205947404) (lf 118208171532435) (lf 118208171532435)) (node (lf 17114325167) (lf 90169349013516) (lf 17114325167) (lf 17114325167)) (lf 110016382146554406048989228) (lf 3244397))) (node (node (node (lf 11074183301) (lf 94568469331996) (lf 11074183301) (lf 11074183301)) (node (lf 11745452171) (lf 1130537657895387172) (lf 11745452171) (lf 11745452171)) (node (lf 999913480043151502) (lf 8707800033984021921814) (lf 999913480043151502) (lf 999913480043151502)) (lf 16577880275)) (node (node (lf 6346382602072256233604) (lf 131953610063926) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8855301943827497320592) (lf 1044949473161969744) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 15101272279) (lf 17181638784) (lf 15101272279) (lf 15101272279)) (lf 9445881521099197104318)) (node (node (lf 29139004465171) (lf 116561923440716) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953526425) (lf 114358336749576) (lf 12953526425) (lf 12953526425)) (node (lf 7315693637) (lf 1153040264211726392) (lf 7315693637) (lf 7315693637)) (lf 3162407)) (node (node (lf 84122774184073) (lf 138003205963790) (lf 84122774184073) (lf 84122774184073)) (node (lf 1153027620231151792) (lf 1062968268711362572) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 69826572574827) (lf 3228023))) (node (node (node (lf 11208351879) (lf 112160655638556) (lf 11208351879) (lf 11208351879)) (node (lf 6936768500368374268044) (lf 1130511270421233712) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15101206673) (lf 129753378816036) (lf 15101206673) (lf 15101206673)) (lf 69826975260727)) (node (node (lf 11745239183) (lf 139654083887216) (lf 11745239183) (lf 11745239183)) (node (lf 64325255864341) (lf 1071984265065775208) (lf 64325255864341) (lf 64325255864341)) (node (lf 1126021966727823514) (lf 8707908128071660404772) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 1157564758318907584)) (node (node (lf 117108525703317) (lf 1130494775062216712) (lf 117108525703317) (lf 117108525703317)) (node (lf 1400987) (lf 7231952413996934955016) (lf 1400987) (lf 1400987)) (node (lf 1892455) (lf 8560226107782356140102) (lf 1892455) (lf 1892455)) (lf 3277113)) (node (node (lf 1286299) (lf 1071941933398343700) (lf 1286299) (lf 1286299)) (node (lf 14430036103) (lf 8707538824106122330132) (lf 14430036103) (lf 14430036103)) (lf 16040943791) (lf 6420169578360718196752))) (node (node (node (lf 83572548509828) (lf 9371765731446508404766) (lf 83572548509828) (lf 83572548509828)) (node (lf 131403519221903) (lf 1130531062167699512) (lf 131403519221903) (lf 131403519221903)) (node (lf 134704470319301) (lf 108863999754296) (lf 134704470319301) (lf 134704470319301)) (lf 17249001705)) (node (node (lf 26939175837705) (lf 8855256906177794457646) (lf 26939175837705) (lf 26939175837705)) (node (lf 1499191) (lf 7674476113383164837896) (lf 1499191) (lf 1499191)) (node (lf 17114587295) (lf 7674737344151785357360) (lf 17114587295) (lf 17114587295)) (lf 3293449)) (node (node (lf 47832447000599) (lf 1130534357481406472) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362592303) (lf 9445624753240890982408) (lf 4362592303) (lf 4362592303)) (node (lf 16040911015) (lf 1062977069904658536) (lf 16040911015) (lf 16040911015)) (lf 3318163)) (node (node (lf 8191210140077751713934) (lf 11141341222) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1679437) (lf 8707691946493453205524) (lf 1679437) (lf 1679437)) (lf 62129722695761) (lf 7084324422609508073488)))) (node (node (node (node (lf 2483134469) (lf 7084252369413516525592) (lf 2483134469) (lf 2483134469)) (node (lf 100617059360903) (lf 16846340214) (lf 100617059360903) (lf 100617059360903)) (node (lf 16040730827) (lf 7674593214670058078230) (lf 16040730827) (lf 16040730827)) (lf 132507057856689)) (node (node (lf 95118293049483) (lf 123156980039726) (lf 95118293049483) (lf 95118293049483)) (node (lf 62126769446929) (lf 1130517868967493702) (lf 62126769446929) (lf 62126769446929)) (node (lf 118211661586583) (lf 135253218738246) (lf 118211661586583) (lf 118211661586583)) (lf 2089211)) (node (node (lf 7674638247921714299016) (lf 9371864823832450269238) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 35737953558553) (lf 7674521149379438624776) (lf 35737953558553) (lf 35737953558553)) (node (lf 1925349) (lf 8560172056890246201400) (lf 1925349) (lf 1925349)) (lf 3473689)) (node (node (lf 7895918115861830975622) (lf 1098963530625744908) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 70922862534705) (lf 114358605185036) (lf 70922862534705) (lf 70922862534705)) (lf 132507057873101) (lf 3211631))) (node (node (node (lf 1006706695) (lf 112160655638556) (lf 1006706695) (lf 1006706695)) (node (lf 59926672416805) (lf 1130511269750145062) (lf 59926672416805) (lf 59926672416805)) (node (lf 1071978770662473870) (lf 9445669796933746163734) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 64328208916533)) (node (node (lf 7527046286980775231620) (lf 123158187999296) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3691421747) (lf 1130534362313244752) (lf 3691421747) (lf 3691421747)) (node (lf 123709622493337) (lf 135255768875116) (lf 123709622493337) (lf 123709622493337)) (lf 70927023743041)) (node (node (lf 29139004465157) (lf 139652204838996) (lf 29139004465157) (lf 29139004465157)) (node (lf 1564861) (lf 130851011411976) (lf 1564861) (lf 1564861)) (node (lf 6778560549) (lf 9445624786226239815748) (lf 6778560549) (lf 6778560549)) (lf 3309863)) (node (node (lf 119307280507017) (lf 1071941932995690510) (lf 119307280507017) (lf 119307280507017)) (node (lf 5704884293) (lf 114358739402766) (lf 5704884293) (lf 5704884293)) (lf 13503584177088541573166) (lf 3187075))) (node (node (node (lf 13356032135) (lf 100066161770526) (lf 13356032135) (lf 13356032135)) (node (lf 8707709974640019669132) (lf 138003206242352) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 132505178579089) (lf 135251071254566) (lf 132505178579089) (lf 132505178579089)) (lf 17114783987)) (node (node (lf 96217938911367) (lf 8855220876281263800364) (lf 96217938911367) (lf 96217938911367)) (node (lf 101716973740181) (lf 1130534364192292972) (lf 101716973740181) (lf 101716973740181)) (node (lf 696397) (lf 8707800042780114944038) (lf 696397) (lf 696397)) (lf 3219847)) (node (node (lf 99516339626117) (lf 882790748243132424) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362575925) (lf 8560117987306438590472) (lf 4362575925) (lf 4362575925)) (node (lf 7047274535) (lf 1062968272603676742) (lf 7047274535) (lf 7047274535)) (lf 3375425)) (node (node (lf 1286173) (lf 738675561106538518) (lf 1286173) (lf 1286173)) (node (lf 7047012421) (lf 101165002326036) (lf 7047012421) (lf 7047012421)) (lf 9372026984762366017710) (lf 6346391609265000529936))) (node (node (node (lf 11476770955) (lf 9371864810638310735902) (lf 11476770955) (lf 11476770955)) (node (lf 7010555477762724118670) (lf 1130512371275055172) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 134704470204565) (lf 129754720993336) (lf 134704470204565) (lf 134704470204565)) (lf 16577798329)) (node (node (lf 10035244958226898321416) (lf 112161863598126) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 65424633258007) (lf 6493893499862860808200) (lf 65424633258007) (lf 65424633258007)) (node (lf 123710025179345) (lf 8707800048277673082928) (lf 123710025179345) (lf 123710025179345)) (lf 3244301)) (node (node (lf 47832447049751) (lf 1153006725885853704) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341879) (lf 1044953869933412360) (lf 8523341879) (lf 8523341879)) (node (lf 1908841) (lf 1099009165458571374) (lf 1908841) (lf 1908841)) (lf 3539297)) (node (node (lf 1315079681447600132) (lf 12349300792) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 59928551661581) (lf 8560172037099036901396) (lf 59928551661581) (lf 59928551661581)) (lf 62129722499121) (lf 9371720687753653223440))))) (node (node (node (node (node (lf 1204357) (lf 100065222246416) (lf 1204357) (lf 1204357)) (node (lf 125906229502117) (lf 16845946950) (lf 125906229502117) (lf 125906229502117)) (node (lf 112713566560397) (lf 1062968269248233492) (lf 112713566560397) (lf 112713566560397)) (lf 111225898279994892218925104)) (node (node (lf 1155085) (lf 95669054717996) (lf 1155085) (lf 1155085)) (node (lf 8781505959233624260750) (lf 1044942876092203076) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098997070629994644) (lf 14497120324) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 16443580633)) (node (node (lf 97316511015053) (lf 7822284277342989189172) (lf 97316511015053) (lf 97316511015053)) (node (lf 135802102669463) (lf 7305577260705321746440) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709958062288) (lf 1098997068146311216) (lf 123709958062288) (lf 123709958062288)) (lf 3440913)) (node (node (lf 87421443301511) (lf 738675560435449868) (lf 87421443301511) (lf 87421443301511)) (node (lf 12953575599) (lf 8781713103371979554824) (lf 12953575599) (lf 12953575599)) (node (lf 7449976939) (lf 9445795942803289505896) (lf 7449976939) (lf 7449976939)) (lf 3342691))) (node (node (node (lf 9463472261) (lf 105563317338136) (lf 9463472261) (lf 9463472261)) (node (lf 126456052375686) (lf 882795697320525860) (lf 126456052375686) (lf 126456052375686)) (node (lf 14966988943) (lf 8707691947592964833302) (lf 14966988943) (lf 14966988943)) (lf 8892402629997261095088)) (node (node (lf 95118293082253) (lf 105565196386356) (lf 95118293082253) (lf 95118293082253)) (node (lf 132504104607919) (lf 1130533262130511942) (lf 132504104607919) (lf 132504104607919)) (node (lf 9076798002144061571222) (lf 135253889826896) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 14093889002893308969022)) (node (node (lf 1543675923) (lf 139650191573046) (lf 1543675923) (lf 1543675923)) (node (lf 12416639157) (lf 9445408580458776805384) (lf 12416639157) (lf 12416639157)) (node (lf 133056612319460) (lf 8560181064089500958776) (lf 133056612319460) (lf 133056612319460)) (lf 3490079)) (node (node (lf 1253401) (lf 747682759824424974) (lf 1253401) (lf 1253401)) (node (lf 11806492703664705568816) (lf 6789194529629104635916) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 1080994218402152652) (lf 3457393))) (node (node (node (lf 2617434119) (lf 94568469331996) (lf 2617434119) (lf 2617434119)) (node (lf 97318390292621) (lf 1044926383417786406) (lf 97318390292621) (lf 97318390292621)) (node (lf 6510223377) (lf 8781695096670051434518) (lf 6510223377) (lf 6510223377)) (lf 16443662549)) (node (node (lf 9961448974183116652550) (lf 1671244) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 16308953267) (lf 1153035864219058256) (lf 16308953267) (lf 16308953267)) (node (lf 2056415) (lf 972868789983297572) (lf 2056415) (lf 2056415)) (lf 17249067201)) (node (node (lf 99516071190675) (lf 698136016694919176) (lf 99516071190675) (lf 99516071190675)) (node (lf 1564851) (lf 8707601867903835865096) (lf 1564851) (lf 1564851)) (node (lf 16443613413) (lf 1044953873959944260) (lf 16443613413) (lf 16443613413)) (lf 3178801)) (node (node (lf 119309428007049) (lf 1130504671472320532) (lf 119309428007049) (lf 119309428007049)) (node (lf 125358017388676) (lf 972885281181564942) (lf 125358017388676) (lf 125358017388676)) (lf 140203907735783) (lf 3408255))) (node (node (node (lf 84122371432583) (lf 8855211861385427648542) (lf 84122371432583) (lf 84122371432583)) (node (lf 61026184060943) (lf 1130537658700693552) (lf 61026184060943) (lf 61026184060943)) (node (lf 14430134419) (lf 14496956464) (lf 14430134419) (lf 14430134419)) (lf 17114783927)) (node (node (lf 1187857) (lf 112161729380396) (lf 1187857) (lf 1187857)) (node (lf 134702591025301) (lf 1130538762373087342) (lf 134702591025301) (lf 134702591025301)) (node (lf 17114603743) (lf 8707908129171172032550) (lf 17114603743) (lf 17114603743)) (lf 3449251)) (node (node (lf 7822230218758660702340) (lf 1130517864806744072) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953559213) (lf 972885280778911752) (lf 12953559213) (lf 12953559213)) (node (lf 6912794663) (lf 1062968273274765392) (lf 6912794663) (lf 6912794663)) (lf 3547567)) (node (node (lf 846763051944411276) (lf 1130517865746268182) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 7047094341) (lf 127553281785876) (lf 7047094341) (lf 7047094341)) (lf 62129856946225) (lf 100065222246416)))) (node (node (node (node (lf 80273610948740) (lf 112159850332176) (lf 80273610948740) (lf 80273610948740)) (node (lf 125356406513796) (lf 15570526312) (lf 125356406513796) (lf 125356406513796)) (node (lf 130305886822541) (lf 108861718052886) (lf 130305886822541) (lf 130305886822541)) (lf 141303419363561)) (node (node (lf 42334217707533) (lf 116559775957036) (lf 42334217707533) (lf 42334217707533)) (node (lf 62125695688749) (lf 1130534361507938372) (lf 62125695688749) (lf 62125695688749)) (node (lf 119311441748167) (lf 135253084520516) (lf 119311441748167) (lf 119311441748167)) (lf 17248755897)) (node (node (lf 114910844559503) (lf 116560312827956) (lf 114910844559503) (lf 114910844559503)) (node (lf 9076653869361651925142) (lf 8781316786604770230280) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 876645) (lf 9445777897618454413360) (lf 876645) (lf 876645)) (lf 3227925)) (node (node (lf 118207768879239) (lf 891797947766325260) (lf 118207768879239) (lf 118207768879239)) (node (lf 12819292319) (lf 78074720927756) (lf 12819292319) (lf 12819292319)) (lf 9224444023324234301610) (lf 3260777))) (node (node (node (lf 10000375941) (lf 7084360455804573614104) (lf 10000375941) (lf 10000375941)) (node (lf 11745468587) (lf 1044925283906158628) (lf 11745468587) (lf 11745468587)) (node (lf 14966907023) (lf 8707745990788493377558) (lf 14966907023) (lf 14966907023)) (lf 1990771)) (node (node (lf 112710479093893) (lf 1474612) (lf 112710479093893) (lf 112710479093893)) (node (lf 864788446912544912) (lf 1130538759688732742) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709622509781) (lf 15973679214) (lf 123709622509781) (lf 123709622509781)) (lf 9445881521099734106334)) (node (node (lf 14161207443) (lf 123158187999296) (lf 14161207443) (lf 14161207443)) (node (lf 106115288703129) (lf 101164197019656) (lf 106115288703129) (lf 106115288703129)) (node (lf 7047258181) (lf 9445669815625443835960) (lf 7047258181) (lf 7047258181)) (lf 3260709)) (node (node (lf 31337759285257) (lf 936833944174329870) (lf 31337759285257) (lf 31337759285257)) (node (lf 869299194305118384) (lf 9445561705045130936332) (lf 869299194305118384) (lf 869299194305118384)) (lf 1067481769849749676) (lf 3228021))) (node (node (node (lf 11208302727) (lf 7822284264148849655836) (lf 11208302727) (lf 11208302727)) (node (lf 103915728511117) (lf 1130534359494672422) (lf 103915728511117) (lf 103915728511117)) (node (lf 16174948557) (lf 101166076067876) (lf 16174948557) (lf 16174948557)) (lf 16443416757)) (node (node (lf 87420906365063) (lf 1753174) (lf 87420906365063) (lf 87420906365063)) (node (lf 64324987412517) (lf 130856380489838) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728667) (lf 1062968270321975332) (lf 1728667) (lf 1728667)) (lf 17248952513)) (node (node (lf 117110136283283) (lf 10402988040) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466539) (lf 7305703361494888349704) (lf 1466539) (lf 1466539)) (node (lf 16443547813) (lf 1153040265017032772) (lf 16443547813) (lf 16443547813)) (lf 3424567)) (node (node (lf 7969822186296669536392) (lf 936833944576983060) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 5839052807) (lf 8707908115977032499214) (lf 5839052807) (lf 5839052807)) (lf 140203907735727) (lf 3539327))) (node (node (node (lf 79174032212100) (lf 7527091324072197799966) (lf 79174032212100) (lf 79174032212100)) (node (lf 105015240155303) (lf 936849887965347896) (lf 105015240155303) (lf 105015240155303)) (node (lf 64327135043605) (lf 135251742343216) (lf 64327135043605) (lf 64327135043605)) (lf 9372058511608756486326)) (node (node (lf 26939175854089) (lf 139649520484396) (lf 26939175854089) (lf 26939175854089)) (node (lf 9002839869819446395028) (lf 76974940848136) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14967038111) (lf 7305793455477668479024) (lf 14967038111) (lf 14967038111)) (lf 3211529)) (node (node (lf 17044108140563) (lf 1130531058946473992) (lf 17044108140563) (lf 17044108140563)) (node (lf 12684992669) (lf 7674737322161552801800) (lf 12684992669) (lf 12684992669)) (node (lf 15638257831) (lf 8781695128555888640080) (lf 15638257831) (lf 15638257831)) (lf 3391821)) (node (node (lf 999886538786652302) (lf 1107970730551590934) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1679563) (lf 7231952420594004721684) (lf 1679563) (lf 1679563)) (lf 70926084202545) (lf 1179664)))) (node (node (node (node (lf 2483101701) (lf 123154966773776) (lf 2483101701) (lf 2483101701)) (node (lf 1324114368627269638) (lf 15973179502) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1062962225558880396) (lf 129752439291926) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 132507191877809)) (node (node (lf 86321394720907) (lf 105564793733166) (lf 86321394720907) (lf 86321394720907)) (node (lf 35737416605713) (lf 1153029267149291588) (lf 35737416605713) (lf 35737416605713)) (node (lf 122610110881943) (lf 127556637229126) (lf 122610110881943) (lf 122610110881943)) (lf 1108019664322756792)) (node (node (lf 114910844559497) (lf 139650057355316) (lf 114910844559497) (lf 114910844559497)) (node (lf 1515577) (lf 6789077433839769534472) (lf 1515577) (lf 1515577)) (node (lf 942187) (lf 7305793459875714990136) (lf 942187) (lf 942187)) (lf 3277079)) (node (node (lf 100615985488007) (lf 1044920335097200652) (lf 100615985488007) (lf 100615985488007)) (node (lf 17114325151) (lf 96766418878476) (lf 17114325151) (lf 17114325151)) (lf 13429734148749316948012) (lf 3260781))) (node (node (node (lf 13221666949) (lf 95667980976156) (lf 13221666949) (lf 13221666949)) (node (lf 1053937981860438154) (lf 1107975678689460260) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1071971074081079438) (lf 8781587010278994346006) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 16577880243)) (node (node (lf 7526974222789667537028) (lf 1490998) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1080969475564880016) (lf 1130531063778312272) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 123709622509721) (lf 129757942218856) (lf 123709622509721) (lf 123709622509721)) (lf 9408965512754617893054)) (node (node (lf 29139004497941) (lf 131955086458956) (lf 29139004497941) (lf 29139004497941)) (node (lf 864792845495992472) (lf 14496628744) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 7315693605) (lf 7674737355146901635140) (lf 7315693605) (lf 7315693605)) (lf 3211559)) (node (node (lf 101715094462613) (lf 1044920335231418382) (lf 101715094462613) (lf 101715094462613)) (node (lf 1153027620231119024) (lf 1153040261258936332) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 69826572574767) (lf 3252619))) (node (node (node (lf 13355835527) (lf 8855392004271011168284) (lf 13355835527) (lf 13355835527)) (node (lf 8707709976289488486564) (lf 891809493645049904) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16174948497) (lf 135250937036836) (lf 16174948497) (lf 16174948497)) (lf 69826975031351)) (node (node (lf 96217938911371) (lf 2080894) (lf 96217938911371) (lf 96217938911371)) (node (lf 64324987297813) (lf 1130534363923857512) (lf 64324987297813) (lf 64324987297813)) (node (lf 794709) (lf 972878685722312742) (lf 794709) (lf 794709)) (lf 3162371)) (node (node (lf 99516071190661) (lf 792718755695558664) (lf 99516071190661) (lf 99516071190661)) (node (lf 2056363) (lf 7305739390291907379208) (lf 2056363) (lf 2056363)) (node (lf 7449944167) (lf 8707800060372300988486) (lf 7449944167) (lf 7449944167)) (lf 3359035)) (node (node (lf 1302683) (lf 1130534358286712852) (lf 1302683) (lf 1302683)) (node (lf 15503777927) (lf 9445408587055846572052) (lf 15503777927) (lf 15503777927)) (lf 17114718439) (lf 85771570872336))) (node (node (node (lf 1138699) (lf 105563719991326) (lf 1138699) (lf 1138699)) (node (lf 131403384971407) (lf 1130533261190987832) (lf 131403384971407) (lf 131403384971407)) (node (lf 117112149942421) (lf 114361557975096) (lf 117112149942421) (lf 117112149942421)) (lf 17249001689)) (node (node (lf 44531361882121) (lf 100067235512366) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339772698647) (lf 972854494452875272) (lf 31339772698647) (lf 31339772698647)) (node (lf 1843297) (lf 972886382974910512) (lf 1843297) (lf 1843297)) (lf 3326217)) (node (node (lf 30238650327059) (lf 1130537656016338952) (lf 30238650327059) (lf 30238650327059)) (node (lf 4362592287) (lf 972891877848776712) (lf 4362592287) (lf 4362592287)) (node (lf 16577781959) (lf 1071986468182671468) (lf 16577781959) (lf 16577781959)) (lf 3375457)) (node (node (lf 1351717) (lf 16845684774) (lf 1351717) (lf 1351717)) (node (lf 59928820162629) (lf 9445561709443177447444) (lf 59928820162629) (lf 59928820162629)) (lf 62129722695729) (lf 7527046280379342618640)))) (node (node (node (node (lf 4630618117) (lf 86871619387416) (lf 4630618117) (lf 4630618117)) (node (lf 127005875364007) (lf 17181139072) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027415695) (lf 8560036930209727168534) (lf 14027415695) (lf 14027415695)) (lf 141303419347153)) (node (node (lf 112710479093899) (lf 131953073193006) (lf 112710479093899) (lf 112710479093899)) (node (lf 11216124826914795126800) (lf 118760544624710) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 135804116164759) (lf 140750776959046) (lf 135804116164759) (lf 135804116164759)) (lf 2056435)) (node (node (lf 936845489248256140) (lf 116560447045686) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 35737953542169) (lf 972859992011096072) (lf 35737953542169) (lf 35737953542169)) (node (lf 1990885) (lf 8707746009480191049784) (lf 1990885) (lf 1990885)) (lf 3359007)) (node (node (lf 7896026205551489900690) (lf 698139315632504846) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 11806208975238779568176) (lf 14496661516) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 132507057873069) (lf 3244399))) (node (node (node (lf 1543577607) (lf 116558702215196) (lf 1543577607) (lf 1543577607)) (node (lf 59926672416781) (lf 1130512369261789222) (lf 59926672416781) (lf 59926672416781)) (node (lf 1712209) (lf 1062968269382451222) (lf 1712209) (lf 1712209)) (lf 1675403390463279156)) (node (node (lf 7527046286980976582788) (lf 131954281152576) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12282405043) (lf 1098992668690514000) (lf 12282405043) (lf 12282405043)) (node (lf 14564368537) (lf 140753327095916) (lf 14564368537) (lf 14564368537)) (lf 70927023611969)) (node (node (lf 46732801187861) (lf 139653010145376) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548467) (lf 134149546344456) (lf 1548467) (lf 1548467)) (node (lf 15906709733) (lf 972891881875308612) (lf 15906709733) (lf 15906709733)) (lf 3326247)) (node (node (lf 119309428007063) (lf 1130534357884059662) (lf 119309428007063) (lf 119309428007063)) (node (lf 11953940565911115702276) (lf 14496677902) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 13503584177088541540398) (lf 3219847))) (node (node (node (lf 7305658333200028598407) (lf 105563719991326) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8707709976289488437388) (lf 1044931880975925296) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 132506252353681) (lf 101166881374256) (lf 132506252353681) (lf 132506252353681)) (lf 16577880279)) (node (node (lf 10671480967) (lf 98967589650476) (lf 10671480967) (lf 10671480967)) (node (lf 103916265447589) (lf 1130537662727225452) (lf 103916265447589) (lf 103916265447589)) (node (lf 696349) (lf 1062968270456193062) (lf 696349) (lf 696349)) (lf 3227907)) (node (node (lf 117108525670533) (lf 1130511267736879112) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362575917) (lf 8707691939896383438856) (lf 4362575917) (lf 4362575917)) (node (lf 7986864231) (lf 1071975471858434118) (lf 7986864231) (lf 7986864231)) (lf 3408193)) (node (node (lf 103914386137229) (lf 882790749182656534) (lf 103914386137229) (lf 103914386137229)) (node (lf 4765294601) (lf 107762072190996) (lf 4765294601) (lf 4765294601)) (lf 1974385) (lf 6715326490739862650896))) (node (node (node (lf 13624254603) (lf 116558836432926) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715651750) (lf 936856485035114564) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1098997070630109380) (lf 130854232637496) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 16577667257)) (node (node (lf 10035389090457605750796) (lf 123156980039726) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 65424633159703) (lf 7674485120582419595272) (lf 65424633159703) (lf 65424633159703)) (node (lf 141302345490649) (lf 8781587024572645507120) (lf 141302345490649) (lf 141302345490649)) (lf 3293453)) (node (node (lf 84023517546404981246148614) (lf 698136016963354636) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4228243487) (lf 1062968268442927112) (lf 4228243487) (lf 4228243487)) (node (lf 1621357445551800420) (lf 1153052360987115630) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3162467)) (node (node (lf 1315106070263595045) (lf 16845832248) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 12249124497688531337228) (lf 7674737328758622568468) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 70926084153393) (lf 7084333429808762830864))))))
set_option maxRecDepth 524288 in
private def p21977 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x70c0148eca9d9f0fbc20a4ecd805a3982765c04f00e1371e1848dc69d9309840634305860a088e2bc82229d8f0fbc2194ec5859a050a761c63309aa3b06097846a9d7f09a410b4ebd8aba3a5275dc0db001d0c0e18187729d7301fc26a4e7b8af239ea75bc5890b4d37d62ed8df49d2f070474b4eb59c360192745c05b1d1511ce23984d49d6710bc26a4eb180b612841ec4717808e1c5a757c2f50ee5184e30985848f6f06bc16a87b68f271efc3c9443b87de135221bc437098a10ea756c02d0a86384425f80708a7314e423786428f6f0be43a88e248e031ef4380479f8f6e1e7a755c23f0a6a0ff474747358e6a0a7a754c1c31d2d3a9e2dd873f0eb61e8a752c5430f893a8e273850a9cef035403947c588f639da3abc7c50eae0cea750c53f0b1218242d54e9f88de22aa74cc1c31d313a7625c81cc9d3719b41884e99805201aa74bc02900e11d1e26584c509451cd63a387348e271ef43894e9585ee0862749c2e105ba0d6a748c3ef08713a3e2c385948b731a942dc4e8d824e05fa745c56d0e653a261388de49d0f00cc20783c69d0b101c26a4de98ad637a2741c19103a13a0632e85268f031efc3c085189cff0104712c5651c4939f62c485aa9cf70c141134dd9836e376273cc56505fe086273bc037079139d62b382189ce715bc6f54e7184c6085a737c1c700e539b61cb84f503e11e463c8873e8e770bdc16a87510e7539ae001854d08f20f22127c47b02c5091e127824706b5125e26284108927125c24984d48957099410b44a98952130c2554e698966399e23184a69ccb153423c8e109cc70bfc39d47918eb61e442bf4ba5802e004c5d246f58eea1bd2730c1bd1cbf01340384e5d8aee0c4e02883d886230c441a383129cb7009c0828cfc9cb31ce4382c7b70e09395e29187329cab000c0ce473b8aba011c10c4717824e06ac17b821902fe1cec3d0871685e7115470142ef85e60cfc1774e539b3207a2728c4e30a0d1dce02e87729c9f05542414e4d88a6392e272850a9c9313c42e686ae9b830e546e04e47921239161ae835f11bd390e46886bf11ad068e63c81af17c9067e0d1800b033d3906018820a9c7f0fbc21a45b18d9a14322d6c00d013e369a28ec5b10a3a16b23a1c7a90e8538f623b84d483e70d0c19e84e903e538ee06c800e9c7316cc2194e37871a0c2a71ac12903391f1e28d851d0bb91d063e387409c67007412082009c6304a40b34db380f6039267fc4eb09a933f603d80b899f733f467f85e119f51f1e3e087c68f93075c6d984d48f770c043e4874f8f761d3a717c54d079611f41d34dc38726370a0f2c1d503c938b627485069c5701ec05b4e2983b6075405b47ad8f7e1eb2713c231001d389617c82189c471cbc3d8c7a10f6136560de8d949c430d0c1aa82549c3f00dc0b14e1d8aea149a70dc77f0dd93866097849308d5385e27284349c2b15d402782249c2711c4708472b8e561efc377474b8f6e1d2a3a3c7bd0e8d29e61f683e112c5276653c82d113b1384601683c89c1f149c34f863509a91e963d2820487430dd41d0476d8f7a1db2706c4d30825382e026806c9c13012c02884348c671a7c3194e078dfa1cb2702c3ef0825380e27285068c6718cc26a4e0185a214c401082029bff011c17b82170ea30c8439a87bd0ea137f6117808101c937ee0948162817f13d41cb86b4817702ec00280be83130e3c0c44df986f605c40f44df78ef21dec3b141f183ae07c2373c4e70d3a1b2c1c586b487731234373872282d70fc435084f10ba61ad41a4858e82cb0594003816a876f00ac2a782e5041d01d61dc833d076d01ce03a800300e5365602680728dbb00dc1e246db80021b7436d440380fe100c05c42a18542365238dc7bb0e3537d61ca86b69be7150c1e14df18a8a16126f7c531040137b62bd82249bd70c0c1134de989320f626f3c47509a937962b782249bc70b1c1ad4de18c9e1a5a6efc56d07b1377615f830c9bb700dc0b347539b9e1d4a6ecc12903411ade34e86b68eab1e843aa4dd78072003a6eac46309a91c363df870c9ba71e243cdc7bd0f3526fe20d8421093a13524dec9bf137a13526e8c55100720f1a3b4c7750ed1373e3df872a9b9b0c64411473389360f62372c6e50e6502160ed80849b970fbc22684129b9316cc1414dc78af2089a6e2c36f03c505660af814d001d05260a48159001d370e27981d701c607ca6e0c69d09e2176c35a4dbf8af608a26dec36707651bf63db86fc8f8707543e147118f421c423cac7b70f291dce2bd82268ee31dec3b946e78dce1dc23e1c36903c91e963b487750e611ac634e86b08c0b1e9430247a7845e09fa3d2c7c30f8a1e92374c6e90f4d36561b383ae865f0cbc6ca4315862a36ee1a782869b7302bc0f24db7845e096a6dac6e90e1203fa6d9c12f03e136c63af874d8f821d326d7c29d074936b615f8dab845e0dac1ad4da986da054c1d34da783ca07841b681668313075c0c481f09b4b15341e44da38e521dfe3de87348ecb1f3c1d086eb8dd61d9236cc6d90efe14623a2c7a90e893686094800e9b3f075c0f94d9d88c6120a6cdc75d0e3f1f1438f4d998f9a1c9e3bd87269b2f1f143e14d9586ca0eba6c9c36b04ad36460ea80b307530dbc0f241e383aa05540f143a783aa078a19cc3a906720e9a6c7c37703d1363618e8373074d) (ReplayFast.packedGroup 6 0x7640ed800e8b4315ec02e8f368b3b16742d085268107020c03d84d5068a07920ccc1950332003a0cdc38f09de066c0f8501189de062c0f74d5589de062c0f8470b871e065c0f640ff89f603fc385877c898b132c26284a6890312cc2404d419b2e1c7c1c18fef03d616cc060843c96f335045bc83df1aa939f63068e7ca01f0f6c1f48b568923124426a500d89c612d4283500b89761432804c667072213c435950078cee0c420a9c15305dd40162288e04850b199427686b285030a141a48280a00713ac0c284b9094d40060aa81e09c931b0c3328e488d931b242e79000890305542405001872a1ad27ffc0a903c13ff623381309ff70f5471f4ff9805201ba7fbc6d11f453fd61c38369066a3fd27efc3351fbd3fd636883b29dcf0a247734ff380aa08827f8ceb10f0e0c327f7c3830d553fb627385089fd70fcc0424fe98a9608327f3c12b1fcb18d42354ea38d963a8a6e4c0c11b913f8e19883b29fc3114408f4fdf86d20eca7eec0a90f85090e116828f04853f6e27386c50a113f661f784109c6f130417940cd87e603323acc21d1c6d1b8637087588b3f168c2cf85269faf0de43544fd58d9a39327e9c4c11f853b9e19a8ee69f9f028c7e74fd18b6e1aaa7e7c099001d033606680849f9b15241e44fcb8ca605b41884fc982b6120a7e3c3a9074e00bc04e8145001d1d3e3a787229f8b15341e34fc389ca3f0622985069f370dbc7cd4fbf88c612927dec4551c953eee27184b70a113ee625b8e029f6f12f41794fb58b6e18127d9c46b1f093e5e28f8f969f631b447d7c4c11f5b13942844fab8b4a02ac12d46058c0a1aaa369c6d31c99062627481889f530e1419583b29f4f0d3c12b4fa582c20e9a7d1c4e3096a14227d0c6570d513e7e25d85089f3b00ac03847718ee21f327cdc0a703c93e6601b8eee9f2f14942d34f95806a082a7c9c16d0ca60c3a7c8c00304493e3e29e8f509f1b06d471a4f8b8a8a00ac1064f899dfe064403847538b7a0b4c3a94f87807a03bc0324f85805e05a40ea84d49b43014c6d04f838ace085a7c0c4e70d653c1e2a280391e0d09e602a82788c2318442c24f7f806208327bec5690b093dee2a185849ed715447b54f798a760b5c032872b04053dde1ce83229e6f154401c8f369eeb00cc1e24f738a623d427b8c55100720f2a2c6c74b053d08de2c682369edf1354095846a9eaf09c47ab4f6d89361e1a7b5c03907913da621084d49ecf100424a4f658836125624a848f09a91c4638882029de709a47794f6388f61b727b0c471083e109c26a4f5f8a863b827aec0391e7111f601b847c9dc300cc7704f5b84760a7a759c42d1d6512ae2b184aa8b7f0b8c10745bd85a63d6a289c5bd0a2616fa7adc53b04053d6615f830e9eaf043c15947538ea60c82388c71102853d5608a862305713d4e03c8269018d382e0de8e0a9ea3007411d82009e9f008c16882029e9b00ac7304e95808e3a527a5c54f041d3d2615f838d061d3d1e1b58db69e8b06140984f438056013c79c4f418a8a083267fc46319fd3cfe26185069e7b06d40354f3b809a01ba79cc56f0a8a3cde1138225041e36b410646d78aa2083a0b7c16f0dad3cd631185849e6715441064f318056082a797c05100dd3cb627981f08e231c443974f2b805a01ba794c04b00d53c9e1b683a68f7b1694313427984f21ef2792c1291bb53c8e2bc82248cb7196c3c1878e9e4304c40074f1f8992134c21a4f1d879a10da78dc5210b4d3c661c483b49e2f130c2404ebd808e3af20a7c14f0261000600080c69e2b00b4789c543078d3c46262850a9d57098c7554f0f86d20e9a786c2c102613c2e013806e9e13013c0374f07897e0f22000c70500013c1626285069e0709cc70a4f0189d207ba767c5491d9d11f623e8da49dff01446ef4a2b8ef610da514ca291456135218ac38d06293bf627981ee9df71b8439e4ef98a7e3bde30485849deb01141318ef38aba085a778c57307b13bbe2a483c69ddb04a43d44eeb8986132c21a4ee9812e003a773c6d100e93b962748d9e9dc70db40f24eab818e396410b4da78986120a3e0c4370f7f09cc3dec57504491ee62728e3e8f6f13cc1cb8d9e8f5306740d0838f0f4313cc6cf47878af60f623c2c1d51b4d1dee2b486128ef301043db47758bce3aaa3b3c0411ce11c2e3b3870a8eb71dec3bc46e38eb61b8a37bc75b0ded1b863ba86e08dff1dd437f47098f521c2219dc7c106751dbe3e0876e8f071e843dc46fb8f7e1bea36bc7bd0dad14663c385188eb31e1428c46df8f06146219dc7590675000636f80008daf1b5c00046e18dc20002371c6e3000139462578e509caf016c72b4e75809239d2719c5371c65392634e8e4885430e1c1504deb80b237aa399c05b0e6537c62b78df0875307541d4413183b204c231dc69f0c751abe34e86ae8d671a7435946b58d3a1ad20f0c1d503c1079e0ea81e68b1f1a842c741ef83ae07ba0fac1d703e907b60eb81ec9b8f01646e34df589e237d2758c5771d6139ce02c8e729d13015474440bf8d3a02fa6dfc05d1b7d3b8620583c69dbf06040074edd821601ba064c0c9001d3b6e02681bb00e1097e02782710449096612c834104bd11d6016854d1c220f1c23a843a9db316ec76bc50f0afd3b5600680b49da7126472e4e878a923a1a6d6c38d1b591cfe3ad873e9da3)) (q (ReplayFast.packedGroup 6 0xd0c0ed83df0fb229fc6eb82548fbb40940b7860d0112144c29f84d303b2076c3ee87fd12a6375c209903920991ff6044860d09a61324219834306aa07dc12a902502de183404485130fb314fc3ec47dda04a05bc30680890a2614fc1aa81d90686076c1f183e914f6375c12a87dd0fb22aa23eec4d3099238e23ecc5890d6b18242d4451392da2ad41f18aa2811305bc50787dd0c1a409404482298a7e1624304857b09a63dec20985a681131f7426484cf01120c0c3488e7b094e377a044c0890c1a08a434587fd12d108a63ee80890c1a132426984390fb2104c4fc834306961ad41d8822912ca25cc4ae895b12fa0fe41ce8969125637a43ff42298696132435a84d3087215ec82888010ffa37a4289822901aa21241f48a6f158e2034561484994d22a5c549880d873a1a9440647fd95060fa455847d9a03e250a3e8c2550a391e8e336830e811327e430690250fba0d0c1aa81db03b2375c12a87fd20a2003c01b80110112261c4c089931d16260c01f81a91ef2409a044c4c909a610e40ed81d9001e00dc6eb8011011231444e78ab11d16279401f81a91ef21a1c55f4089811237b2289c34b06a237a4745830e81131e1c0ed81d91bae03540448a3310922b3c11d84b90fa1022613081db03b2003c01b8dd700220754264834b0be21f8c11d8a2d138637a474586b7146e277401f812701121a943458a388113144c3ec87a301121b8a3fec4c909a610e43c381db03b2003c1dd857b128625944b9902101f208ec6f687731ef6035430c8e490cda25f43fe87ff8d4a25e23eec7dd0ada1ffa424cacf1d4a3a2c4ea81a913d91ffe30684d306aa13241a581db03ae1ffc13f8849087123c653f8a270be23d6a404c0411d6a12aa400cabb07d22a323ffcef920491f76306816f13f20d540ec834303b6265c4b68ab5148e03d43ee8ad507d22a1c6eb8255145e08ec82587e28fbb010407a81d903b617c413284ab0e721d2c14f823b07d228bc6eb8a86823304643f2460d82de283c3ee860d09a613243ff856d08791ffe81e90248fbb0d0c1aa87dd04aa409430d860d069637c413f901d0feb14fc78d85848fe728041ef8a04851f1fcc3fc87f5051e20223fcc28b05261fe23f9c7f310020a643ff47dda04a14fc30d85a90a42161236dce070129183681285890c1a1b6c3ee853f0b511f760b78a0e8db705bc5078569204a18341a1835504aa152c2c2416fa04a0d540ec834303b61b6c0b787491bae095473e474988461d241f583e520911d264b083dd12b905be81286db0b1227e41aa81d90686076c46c85491bae09540b7894312a6259411d801d1ee60f8439689610dfa10c44a3902b07ea16ba0b7c34306aa076c0ec88d91bae095436d89f903ae0fb41f29051156226445d28c51153608ec7b984311de21ca4398811d135e126c37a87dd00f200f44f2816f1f0d1b6e0ec81db0db61d246eb88d991b20fac1f68a7e91b325941f3895c8e931b6c4fc81db03ae1d244a1897312a625942f6823b1ee603e4396874b1d4e0a7c4a382611093048c072474983b2076c1f583ed07ca414453f8ab113222e9455d8c51153617b411d8f730e5a1cc43a586f5053e09945208f6d001e279401b902d139d1b6e4fc902506aa0d0c82d825520be0fac1f286db1326261c4c6898f002e15242048f99078610944c08479209e25fc4ce803d1ef2069c0d490528db70d0c1a88a290db628cc5678a8d047615242048f990786275423c8ae305e20b5c44446db884a17b442486db145a1d244d948498bda289c3a489a88db717b4212834306a215248208409006e0f0c23c82f10db6270c4cf874984763dcc8118ea68db717b41aa834b084a0a0c07a801303aa1d2411d89a500f200f413387d5012223c436d813720b11f563ea845710911d262f680f500261d2437d8dcf1ee6269403c803d04ce024c46c86db826a1b6a3a4c0f500261bbc3a4902d1d4e0a7c4d08f6d134d28a626984c9099e28a482e8aa8a0bf416c4fc894312e6254c82ec5ed0aae14c480a8f72a0b727e41aa81d90696076c6eb905b128625cc4ae85ed07ba25842128947050603ac133905d113d416e0ed81d91bae27e41aa834b07d60f944c68a8d14f603d42f68425050626a482d826720bb115c3f2505b951a0d541a582831352099c44f50598dde019273ec5491cf9415e20484790785415682189dea0a7410c4c1505181f603d44c8504f81de03d44bf504d89a61324219504b88620472824c42314f539f62048e7ca08f07640ea803502c541162c48e1ca08707640eb849b033941062a4903f88120f1a81ec61b207714fc2c250398c123ada81bc5690ada10ca81ac5210b5d40ce2b78584a0630be445241bf83b20d2c1a881d7033a06940df830ca05f17842bf5025a04a27e23fbc0f907f21fda812d025142540b601f81a900c940ae03c80eb012940a650283dd141d40968128984a04f1a1c4ce5025847e0d0c1aa825b112527c601589f0a047373c3a45021a04200e40168952a04325740158a26a03f26341ef898d131e0fa421289909d1b122417a803f03523a3280bc1db03ae405a753c26701d60a7a526c499061d26f67538216934f269c13382631499269e26984c9099e269c13289bca03b076c0eb845101c9406e51d8263135140661bb83a2a02f043407250159b9e404e3c5857e9e6f) (q (ReplayFast.packedGroup 6 0x1a4435b830d095a1d223f9c11313451f5605e894e8c37009429e82008bbb02f450980891d0e3cdc013861b0bb9042626984c912ae04243b3c4d30992012c21e474983ae216c451889b12d2225232eca130c12134c264888e8bbb25844b283db12b902f650980bd0a7e20342ee904d14261d242ee90410fe517763a481d903b6177402b800e8bbb284c3a4896d017a0d541a5827d0bba134c26484391426047405e45dd8ada14fc2c486090bba149c264834b06a2133c32e86b30d0218ea3a4c74914261d9c05e461b8006186c04447678006022401987670c37186c20687f48213042421e47678ece0f7c1f48a9a8ecf29ec1f18a7e82130d541a5827f0112076c0eb904d021203923a4c003011200cc05e8a13023a28241f48a008ddb14f47a7411d8ada40f208cc7290e2605fa05ec06114260d540ea834b02323a1c4ee8a0f07ca0fb41f588d912a6047453d80bd0006004401780310e9227245138a8d084a0a0c29885ed135200f407782670faa1d9c03288090dde1bb451d8dcf0e2615ec3c38dbf04061ccc24482f5026a05fc4ef4767834e06a482a40bd942607540ed896d134602f451d81090472094c2ae89a9144e1d9c00b8da31bdd1f76018800e823b10342078a7e8233046450987dd023a2a8c1f68a9b07d6275453d411d87ca0224001811d14251f7608c8a131c420224001895b0fba0f9408ec11d07c62ad23eecaa3131e0fb41f58a9b14f639f4514411d87ca0f7c8208a86823302240308057023204744a141198112017408c834b00ae0d5413e80031426108c82087dd148e0fac51d47dd8fba2b541f58a8c8fbb38844db8269110e27743ee83eb1001277652f83eb14a526de4db83eb1351046608c8a5f13ba0fb452c49dd94260fac52989d58812374208cc08900ae017408c8849134e0fb421189af9482098c4d741198696022402b835500ba09f404880610231273e1938333033d270e01c898693673b244a3424f806e093a4d2c1910399187630e89a484e309c421e49a58ade40ea4d1c40d1c51268633984a6933f04140858088933b00ac4c34997822e01ca4c8c04b1e3d263626984c91c11261e1268fe88e2314ec16b8710930b1a44176498385ee1d4a4c0c263035a0bdc7c38e1b042925fe2a28f348ef71dec21e497d9b4608024bcc355068607540ed80b7017600c412b497382263c2a4b6c1d903b60174007427589a613240ed81d701ca09d4219441189a607540ed80bb016a00cc208408b81161f4a446c2e30905022e446808b107925a60be865713dd256e52f83e514ad254e1f58a82928f01746f647438e861d82127c1d903aa093a4a1c0910fdd24ae13187e491e33dcc44cd023053d223e30d84328e6b099439a84aa906f14fc406c5691ded1ff618582f7112905be1fe902a812302244fc898501d603d44d1804b129d02268128089012208a40b747f795062b241ee8a9e8c1b011475542298a9200b481f416f81123cdc114816f012227e44f88985140208ec7b9872d0e9640a42118425142e268c2f68ea68b1b40a4500451381ce01ba114ca0f02df0244044902509a60d54264834b0a7e186c2c285690ade15b413f901708790246812809102de163428982291569144e04481d903b618342c6899113f202440b78279135e03ac2ba822504c202243ff8a7f204a1624269841306aa0d0c26782550ffa31447b98f37111a1cb4014874b0a260ef42d5888f0a8e12123d1c3e107ce29ea2c6c9f90b1a024404487ff02de15d4112835503b20d0c0ed800f0056095430083e70ba21f74448458da04a024426980890ffe104c0b7822913f216341aa81d90686076c54383f9001e00ac12a8a2f04762232114c27909a61324114458d812205bc81284d3099209e42c68997045308a421a458d81121ffc406416f8f46134c04480910ffe104c4fc835503b20d0c0ea81db02de1fdc4c88abb156a17b48268ded001e0984015825518a23dcc41a888d0e5a02342c647f7811207640ed860d13f2022404887a302de134c3ff841306aa0d0c1a58255209a37b41308283106e03e444c80d50fed22665438a27151a23c48118f72906f265c406c3e7131905be0b787fd0ffe1f741f38801932e08ec51747a389a60224048835509920d2c2b78225044e0a0c3d184328ffb264411d8c508fbb1ff44c647a386960d4477f8e77065a06443d146b580520732048c08906aa0d0c1a587dd04aa1ad4400827f03b2076c443800f09a607540168413106e2264048898490032034400892a8d6b20344008a09011227e44a386b5128627e24a3c92b0ffe251c52383e71475251e1328a8d07ce2b524a1c9f504ca285a495c431140920361a183550fba0954504808913f2409440689a70fb221243ff83e7203521264db8263148d203650489f9101a0d2c1aa827d06861f7412a8089204a134c3ff84131092221c11d8a2707ce28ba424c4d309923a8421c480d86aa0d0c3ee82551412022481284d303b213240ed8439001e00b42698413131a3a841f3899690030f345048089209a1ad43ff83e107b62a1a3e9c7d30fd602443f147ff805a3cda35ad0250b120d0c1aa87dd04aa14fc35a47fd8476289a3eec1db03b20224306c02b001d144e2ef829f047631440b7c02b1e6d0226306808909a61324219860d01121f7454d896502de144c812835503b2) (ReplayFast.packedGroup 6 0x83a6ebc71f1b2e375c1a78a409d5b19b40c88e9b128e3aaa6dcc54504b136c62e88eac953715bc54d4a41870636e23a7c37b14811b5e01c86d6860305f4180874f03d10e1e153838707610b6e1cf8db105b53e4e32585268c8b00c401782e88927124c63340f181e22cb2320c6450a221902724cf7f1c9202e27c6c00302c53e0e176803505d53dfe004800301713df61c181e885f70e0c17d4f7b804e3c2276fc38303d51ab6356802b05d13b3e76f82869c4315142a082ee975313ac7104afd846a3faa4c7c3f119fd1ab61748f4f041916a62a585a88bb3195c35645d58baa17642934197832e064c00740e381c6263c11b805904f90bf61be86a905fa07a2543c69f150d08de76782828103020411b4af195e22bf407480f117513de623384d48b2f13cc2cb4f6d86be0e927adcf4f1efe0ba26ebc3830e3e365c6eb4f4f85d2153c1764f3b8a3a31aa256c65309593cce02d81a09e3f084c1864d9d8962367277cc44902053bde4a384369de71c240814eeb9b66000c7154e39804e38e276fc7730879061e0c38efc8f1b1e543c64ecf8bb2089c13e4759831a1d62534ca6911793b261c483b29d7702740424e819d021c8a75acad51df93ab622786288b1f167c2c78526964b195c0ba8b249d5712e42544b6f87ba2dba6ccc3831b313a8615f830a9d031c6c0d94bc3877a2cc25c8c1f100a6367a035c06b1cfa00a40f34afd95fa2e4407b8bc295e32bf457880ed16a139f6013806c9ca70e0c4fc817d1ca539ee6568caf0bc232aa111c4b90445060627981f10302367a738c2bf0cce0c32727c4b903a13666117827d0f4e03042d98d9903d5392600381a09c77013c1134e39801202da6cccd991fdd38a633388d89453168c5144e219dd61292111c2231b7e088402c84a88b930afc3268dad0d3e17222cdc073165d165e56a8d9e8a1f166c28785968b930afc6d6838d0d42172270dc4eb0f0d3826327815b05dd06060c08ad48fef02fc2e087f68af337d454f857904fd381e1a4825c9bdb012c02981ca9bd3023c1ffc443077a0ffa6ebc6a91f2607a26e4c5cf017d36e67f78dc903d536d6350823306b519361b582070c9a0baa6d5c1871dbd2e96025806e95c736d43924ad581be38ea567c1d31e760732259c4b308c6393a564c0e11d752b1e0ec82c11b552ad606e8ab486ff03141bf81ea958736cc0018cfc957f052c0ae800e9577366c1d24ab581ae003a558c147001d163e1f8858e95530b040074aa39b560b0c2934a9f84fe2a6c1414a97874e2a5c0f24a9b80aa089a54bc02f01712a4e0f283a7005e33f22e6c6c30b992a3607b8b96950f0b0c1ad4a83818a07aa519ca3305e129fe6cd839e94f700cc1e54a6f801a0682534c2911139297e027822094b3368c0ff4a57857231c20b0c16103cd294e3338df481670dbc059825a948f0db47d24a4182fa07a251dc36b02c228e605981e6946f056c24345c98a4e172410f830c94670d3c12e4a2f84b2097411782b68b93198433585268b87170c2e48526945b13ac21c4a2986d60a94103822f04ad172e2e285cb0a4d26060108f788c0b1af430245ad80822602041c1d50105001600285ac931b0e047e8496d87de26323eac96d0fa9177629d85dc8ff30a443fc4a2788ce400a240c4630901285e00a902c941f0ab47d54a098a863cd2502c0411de528060228e708e7706ac39d49f986fa3e824cac4e51329255e27289568cc713c433149f580a225ca4f8c0491f0527be02d904293db15b47bd49e5809a3e324efc545041d277602d8f6c93930e2477245618bce158413385870b7526de0ea8db8935f0da40f1498f89e6263a4d4c0391e651e1e02e8786934f3744743825493470e9c0f2807b02b11aa61c186a8933f139c1c886b2932b0fbc226843893271164282499186be0a5c1cf42fb8e3e365c0f482fb0d51263e1c980e303e92636767841292d30dbc7e34965815240024b0c1711b1d25762e786c3017d256e4ca899309a9255e226850487730ee40f4495382e607a24a1c4f301a6367a302c3790b6e0a4c30248d989ea0e5c359489b8c9e3f222e6c5cd017d223e1b58fa705d5198e2eb86630d5d21261f7844d0829203633286ae900300dc71e8fcc8ba7174c29346b1872a173c35847f7872e13d405f86b30b8e3a02202c40509a9151e2a390448fe7013c75647dd9dfe13ac2a18e111e2a118c21d47d58a860f1c02e83c91bbe1e8e1f78cfe8ecf013409481b503411d260ec81db0fb906fe02d8eb1037d177616b82028b1b152482b44d380b606fe24d81be821310242d340bd80a60692048c0bd129e024408484c98096267a084c1091426163402884c907761d9c3fb44c9942604242c6805109a613245418229086902460848a1306aa0d2c3a4808901220144027804b04fa1e8c3f287d50bba297a3eac1090e920224048834b009e0d54025827d0fca1e8c0288a13109217763fb82290bba0f8454f47a38e9202245098767906e01443b347498cba01bc32e8a130fe62632084c7d5021201442c6c65d1e6d042605e894f0e92284c084858d01123a1c3d18a9b07ba29fa2c6c9910213042450982290b191d260848a0e8cbb000c01380888bbb26bc52c4109942614fc32e90330cba284c29f8f7d0cba284c05e835509920d2c1a884cf04fe04242ee87d5009601344d3903b0ad6)))) (q (q (ReplayFast.packedGroup 6 0x33cc69f8423022e34e415b82b90d6a08e452c42039b8e11fc2a1853f0b06151433e86710cf619d424b820316ce353c6658d491a9a178c2fd85f9002e352c6798d3f0b7a108c3948d390efe1ad415b845511821b0446846b584c209cc4f88cd8840719d433d867d0a7e150c6e384970a8a14a433886b50406408441483e90bf22e12414cb7718a2416416983df0b7a354c394872f1d621dfc3d88c310c7e06b428a87531d2a0bd43b98cda8d6b333c5bf8d79002e0f7c6ae8eb1187e06b43a982f505ee1dcc66f42038cea19ec33e853f0a86371c24b847f0a8a14a433886b517022d145c282d3004a17ec1018b530e5a1cbc3ca87b10c8218fc1de85170b3208e41208f5515ed1ad633a867b0cfa14fc2a18dc7092e11fc2a285290ce20f7c00c86b51ac633346b085fb05a616f467b872d0e5e1e543d886410c7e0ef428b8599047209047aa8bb08d6b00641ef8eb10846334462085e3105236043a982f50d6931066208d7d035a1d4c17a82f70ee6338224bcd311a3634d45ad85e30bf20f7c6998d29084634920abc0730a7e151433e867105de0dac0a98157036a097403784971c713a86117853f0a8a27d42118ecf04b9310e3d886408d6b358c758877318860bdc67244978cfa19c42a2904d0a8614fc28f856b0cf619d424b8fdb1f461ad4750866e9b8f160c46946b59b8e1ad40e84cd1999e334c2f18cd09f1b17ec6b54505898614120b4c1691ff1388e05a8f0a892f116c24b47a58f4a0efa35ac6b51e1136f60058f8c90530f7c0d68d631d62310a3f6c82900c61fb223fc6710a7e19d42a185830a8a19f433d8dbd118e388c23f88cd077a321a711c8c711a6388c23088c711a601d465682a92007164c4494e23888231446b38d691a7e34a42c982d3077a186c6e0ce230c8136f633a85830cfa19ec80188d311a211146508dbd11ae1aec65a4dbd80ea0e2c6de8dc0a00719d433d8956892f125c282447f88fe130c2844ecf86820cf420d842508423b3c143866d0f0d37066e0845105650a6614c8f6c9bef37dc27d4a2d945a10da738c3271ce100160ea80049ef704447bd45dd8042177257ec0db15f90b261649002a0b70d5404885910686096a82cc01718a13b662ab8ed89fe3016c7f848c381a6048242fc8c31162394c42f4abf957e3c9a813cb6707ce2df2810cd691a9a0fa45c04f4585d611f41744e0989720f626e9c3331c11051e0a38f4495eb0ddc4a94aeb95e203bc07580f315e9129627584a481f303ec07c8aea931b130c4c64bbd80b60f6205ac009000602d25c7c57b0a4d297e52f902115f603d45c74a2d945a0f6253dc40f14f503c6078902715f603ec5de4a339ba615fa3cec7810f39163e51983c48467149c119858ea0af146c1ec50559b860aba829c1b91bf5414602d8eb4a09f250c3f4504d868e0cf4175504b990e32ac1f58b36a093003400380b8973b0ff45ce50438256058a81fc4c709a210ca26cc4d9118d05861b68160829f11940a7503b80c606ca81cc3eb1a7d3fce6518c8507ba324a7a2c4671e893d667f98f231eb102360468ca2a06b37441e186dd0a9a0bba764cec9078940ce2a183c8946700e45194af395e62d2c07c8b589d930db40ae803303cd2a367648a8c95530db45548abf05d90b066508cab07c23252052c0a5001d053e160814e9e8b0b047a2502d8a3640d2814c37707490b9617182e4a04f03c407780f31669023659a83eb1909022e045808d011e20d2812cd531aca0f945bb50238a920f0a53dc54914f52ac60148ab100e1408607780eb15dd407e4bc80889fd30d841af88469f2701445dcc02b00dd03c65dc80f118c93cb60158ba49e3f055c0a38ad494670dac019803714653c666558ca107da2cda764cec9173a03d459a4ec981f203ec5774a8d98ca2a345964a6f87b2148c235488780a6015475047e38fc6221a172cdd105ca121a443c89714de222a42dc26704c633823f1c8870fc51f6e3ed885f0522216a714c0a903c9376664a8b3707ca32aa38bc5630e2d29be14687e8931b132c21e4943863a1f9a410c29110411f8e3f187e4910f0a5c148888691b3002453747e385161f8a45ec0d3202105a6005800302d122ce3238f928e83090c3a0898c85770e3c4a140bf817e0aea456c18d043a0c4205ec0e5017918de45988ad063222f2183c0ad02a2079a123c3971c520a140d040bf91b20da4764839709ea07c41838b910f6e02fc0ea869d0c6e0d6c040824703ce0a146ec4a5f972e2cb40748bb881cb003400580e48c6f04b4165c63705950c0615e837b06011d961108a5f00b20722392c1510e4905f63b289f8827b05f409e4e0f831e012c0e84a3986de28e22ecc3891e590df61be85d895070e045414dd7871a375a3a2c3851fd11c9605781e080bf0f5402f459f8cbe19a42cf418795aa061c00747218aee383a19dc22d06c60cea15dc3691e3102ce2d280b284d71c84392833b0e8a0aec78f826aa03b0c7c5ee501b863229fa31cc63908ce0b2a80bc2c70619400e234863a94831c7c6cb8a408c4b18b4214862485b70af418c82da8f1b1e342ca4fe986560ec27e8c027016d3f26162830e9ccf12c47334fc78ada149a7d5c0491df627c23ddc6c70d6509de1b98990810309dc040413d86fa195c3dd89f8826b04d409e86e29f4f087413e4fa584ae00c44ef4fa18056) (q (ReplayFast.packedGroup 6 0x11b43f585550dae0b342f5896b08f225dc31886430f5a404a10dc7eb0ae625d46e883f5135208e42a88adf12de0d5c1a289d51dc2096c4b885a91d1d04d6350869f026a149c1eb869f0d4204d429385730aaa2b745c283e707d614bc10d896712aa25d4212894904d2011417f89590bda105e3c88ef485ff16a412689710b0e26f210dc69f0d42149c2b98add06ae0d4c266802b1f26083411c821b1cc23aa4098800f1f9e033210dc0e715662b440868117136a297452285ed008a1cd2104cea9038e0bb209acb8507ce0fac1dd834d06a6153c09a896714b22b04015805100e2398475481c713ce27445268a710e76290a09ac54f0a9614bc1a68353084a04d401d805b00ba01444a6895512d625c44bb89490aba108c4ba858704d208244bd867f061615da104c63105fe146439f821a826b146c212854f0a9614bc1dd84d1068a13341ec8423171e00ac01a8031041225ac4b88977129225d44a5848503ce251420b87330932155c2c3846f07fa01e44a6897b10a2242c0218631026a14625c7c51b084a152c1ec895106ae13441a28f9313ea01c408b808504b6003c0a3820a970b284456fc54513ad15de34f869d0aee2e12526c773149a1e1a4ddc42513752b76350869f171d2abe1fb893682131a84531810914b5299630085eb14c926c652d8ef509562af454e843113612aae295852d15be27545604aa793aa2b724ccc5e70e69094e11c87eb0aa20104530857315ae2a9c4cc82531dc22b4c55b85e701f61cd2553c7eb0ae62b5c11c804114c20d5c1a2808701ea096c39a89d50be22ada53ec04101d23d4a4ebc6a10d3e3f1a126c6210499274e35084d106b2131c54a872114f91de63c88e7e8ae31fac1dd85df049a274c51f8aa70bc22aac2b88aaf1ed62eac23d8479139a1de455649d38fd6154435084d106b2131c390857313a62b9c2f08cbc93a71fac2b983bb13a6293c7b58bab130611e44eb877915c9274e1dd85e10bd6292c7b58acd130611e44e9877915bd292e5218a3d13aa292a126c6a104992eae5508a8515a215cc3f545a98d42177c2f08971049b09342d44b85893219ba57bc3e507d629f2562c52b205d296654283e71565260e2a887c491eb14b42bf47bd86ae0d3413f8353061a2a5451e8a6b14aa2a3c17c85ed04ca23d2108c357069a09fc1a9830d158a296c5218a71157a0be42f6826511ea1ef46f08210894719a425148c5918a0f841f38a7c918b2a741ee8a80911f2a841ee8a849053290c0248a9c8fd71a8434f85510a4d1eee2ad855d147d1e965528a8907be25ba3a8c52f0a5a2a4237ec5671402368c30d46cf847a080235fc04f17710e1e35f8fd686631b3c19883868d6b20642c9880e8ce315a430785848c7f17942c382410b2917e62d286288b3315ac2c2449787161eea23fc4e9071207c2222c53d0f490816010853b040910661a8834b06150c8e500902b0dfa1ce2136c7511ce905be12589a882af0bd471d41538406371c23f85430a7e160c2a285290cfa19c433d8675092e054c0ab88290e5e1d540b7826d1af6180c681426d8bf217f4684416f911e05bc211826d1a12179c6bf426d8bc617ec682416f9f1a33e20abc6750cf614fc2a18dc70406055c08b81110a1a106431f8445088223120abc56b0406054c77f866d1c763ac46e3847f0a8614fc2c185450cfa19c433d8073056e0ae479781a71d420044013841902de055c694416f889211043f5415798a235a4618898319b5054e0a986750cf619c433e85450b0614fc23f8dc7040635746928d63199a35842f185fb0bf20b4c6af8cf70d6a18fc3978073056e0ae43aa81a704da055c19141538cea19ec2b586710cfa14a42a285830a7e150c23f8dc70406125c1ed86b50e521cb4397877f0f2a1bf43aa87b102a605bc01285991a6235e46b3811700e60adc0d382610ea627c417a8e3b19bd166633a867b0ad619c433e85290a8a14fc2a1847f1b8e080c2c1849707b61ad4394877f0e5a1e5437e872f0eaa1ec40a985991a6a34a42f181171a660adc781826113e2335a2ccc6750cf615ac338867d0a52151429f854308fe371c1018583092e0f6c35a87290efe1cb43ca86fd0e5e1d543d881530c7e0adc2cc82611b0227c42f18ce31e0635f231fc1171941166633a867b0a8a160c29f847f1b8e080c2b586710cfa14a42a1849707b61ad4394877f0e5a1e5437e872f0eaa1ec40a9816f05a6009403982b70572069c130822f0ea60c8c4f882f51c7633940abc6c1115e055c468416f98a2334408b8f03056e331c13089f082a70f6c447816f0b32054c52c45999a6a17ec675416f9b0217ec683415387b60b4c0b78cf90c8218fc1de85170b3208e41208bab0226388c0398153115d05be1698025047a17ec6b5816f00e6069c3a9832305ea0a4c71d89f119c905be089810d176e05bc5e6488f999e35ec6988d791ace340c169839d114e0c8c44781a7111601cc11d811317691ad633a867b0ce219f429485450b0614fc2a1847f1b8e080c24b86b5105320a46678d311af200942de48299052296666485fb19a520a6012861b047a33ac2de8d068d6b080c29f85450cf61ad408b811118a2359c7198bb28d6b19d433d86710cfa14a42a285830a7e150c23f8dc70406125c15c82390c36314a24bcd1b1a9e332c6a48d4d0bc617ec2fc82d31a96) (ReplayFast.packedGroup 6 0x32923ddc0cb04ad1e9610387a48f5b2bd46cd90188f1b0e2c3c6479387ca2d923c6c6c71fbd1dee32784bf146d1de61de8c848ecb31d459783e518f51d461ef8b388e7f0e247f14391872239c236fc44d1c051b3e639839d18c11ab629b86ce8cb710a46a546118aae2b122dfc3dd190d13c667983df19ed11160128444892f13c424b45a9990e32541ef8b368aef0fac5b74571854a3d1a1fdc3fb19150efe23783be8a9f044c73e45298a3614842d54499827604dc41f4485915620e409c88228907013c74b445781d2019221ac4e90a110ede59b80ef177d0ec66e880ab13510d660268f3c865f045c7c942ff80f20252136c04b1db9094e72188c0849b0434796421b806a16fa104c345069a0eba0fac1c3132d04263528cbc819707d406586d71ed608247528a0c8197032c0848a0712a20f7c50142118ad21842104c34506a613343278985090507d60fa8a10840f2bdc4b183dd12bd07d608480cb02b7281c1f28950826b29e44b383e51539032e0848357068a00ac065815b13be082c36b820f1e96152c09a8aa5155a231444781f500e6044c08b825a83eb013c3dd804d13c628fc02589ad098e0d341a981a700ce071c0e18a6d03ea273209ac15b0dae00ac4ef80cb009601340278109026a0824126811300e6280c1a6835704fa0f7453089b914922b2c13181c7040d0826084815b0dae00ac4ef81351e96032c025804d009e045c10483dd1421082603981a7098e0d341a98a89147a26ac4f08a910f76223c73781c314d6272c0fac2d503e9056e065804b098e0424268815b086904d6462813482b704241ab834502b601cc0898117140e08241ee8a03135208a412d42098212032c02584c70d42134434f82091421056e065804b098e042435084d10d3e056c1088aa50413151410485268423032c026810913c6013c51f804b135a019c0d382cd098e0d341a987bb03ea29b40e3821083eb07d418b82f706161f9c42e80c51bfd056e06581a7059a0134027815b07ba094c18b82ff04da0d141a989e90436278217fc34506a6291451e821b8386086a136c2f704d9094e1a283530422071c0e18a6b043739941764211821213344478a731ed60edc446415b82b62844065804b0212134426385450ef5056e065804b098e0424268815b142208262b4843c840f27ac524834d06a61ff453a415b869a0d5c065804b009e09f403386a10d3e149c2a2820714c20cbc3f14147954a04d654483db156d032e015806f00e20d5c268834506a6051c10880cb02b6082436b40cb89a20d5c015806f028e0844006807102120d141a981351d52071c0658fcf1eb6082a065c02b00e20424268835700de051c1088135038e3aa473088c501ce1a8434f8345069a0d4c04284130216032c1268f590d5a3d3c11c825b0a4e169c2ef821b14060f6c503421b956e296c52188290ad21cd455e421192e604340424147805601c403781090d420d5c268869f068a131c1a68353099a003c0928211028e056c4b9810d049a2ac409881bb03061ab47a7823704b6149c3b28229111e2a845658a5d12b62a144da8a450ad2216c00f80791f55056e01580710212133409a86d711363daa0a3c10909a2267408b8111082a374409aca8515420f6c559410986ae13441a984cd0212086c0158f9300a22e1409a899d022e04440858415010a3744007821114b104d609a810904362e14015805100e23e4c1ab84d1069a0d4c266815b13ea108c0868283010a251c007824d1562051c0988e5d0376114422b8dd10f7909361ab83450416083c2a5825a84233984754813082b704d450181350212086c5c2802b00a201c47c98adf079a1a841ab84d106b20d14263834d06a613344d485510dae1fac7088dd115ba1c842b9815b141e1e9c1048483076e08445328a5d17562914132889e841339941044109826a2b7c0848a891ba23dac12989c305fe2b4c126853315b211e4565425395be154456e8a4904a626a217fc4d1138605bc20a424d82122b7c565810915be04d454485510fd615cc56b89d515a6161c26386a109a20d643908adb1ed611b42aa86d7059a11e456c86310c861b643d54109826a0fb417f86a109a20d641a284c706a609344d485510dae1fac6e88f6b04722b7439082cd0aaa15cc1fa846d0762042455e8ad115ce2a9c4c1847905da2b9431886430f5a1e2c2bf85f30d1e2ba2084c7eb0aaa154456e83cd090a15fc56285df0bda17a408489c30ae22b34570868f14ed12160208dd107ea26a411c878b0f121e4c3bf8a05090a161c2f08594890b0f342428ab9138626c2242c9d513750ec65258a4f0b0e17843c68ac4849b2a0454283b11522121451e87730f0e0bd4211848909322a3c54a8557049a18c432d44858aba108c547824d0f121dfc5028425135509362bf8ac50bda2a2c1268a5487630f34350869f0a9e1a2456e852713a629ac51e84230aaa1de454785e90d062a6217fc135079a1a842688359068a131c1a683530a5214ac56e872114960bfc5408a850ea2274c54586890d0609341868a6b15320ec452a82f9073a22c217fc6d71ed6193c555421b826a2b7c4b7895f0dae3dac10d852d0c9e25da10dc13512be15443f5857312ea131c35084d106b21c844bd85551ed62b7c4b782ff12ce275410d89710f2a161c36f863112ee11e44b542ff9ed6))) (q (ReplayFast.packedGroup 6 0xd8c1168a8284d70e0c0b989530772194c32b88b7070a1d14195828905560a9c44988a106c608b611680c504d50a161b483890fa102fe4d7882b050a218c52380be850b0e2c14288cf02e60cec80488b686770e2c14288cf06f60ee4329849684ef136426d884304ee3644449427789ee390c1cd86b909ae233426c84db10860d7c804833b073e0ccc13b88cf09660d5c323864b0b8e1704293439f8736291c19b433b89ee390c35c9009116e0dcc1af84f909ae233426c84db10861b6c415831d148e22bc19d839f13220a2414587ef114211742e786b11a5219ec315433b857a0dcc3ae875f0e3e0cec4b088a112ba218a36dc4bf02aa28e480488b70db622bc6e989a90ef51b6e18c8c7884ef230445b8373115e0cdc18b832d12ca22dc3f782bd052e09dc4e4875f10c60cec6e488a08403007436d8200939b3bc471f49cb808e12ac6608e63197127261bb901b0e9d271e2388e18938b12dc7dc818b20221094254437f86fe031457149c3865a3ab24dec2f10d120ba2364c4e70d91264e3668992933f0b5c6e085dc847f267c5d0823f172a08f45cb49bb86da079a4dcc6cd1f7926d635c8fae9363130436f49a188c626846ce49ad935a26c45ff83e917f126c61ef83e317f526b65838b0507b62c224d5c1911d35268e35c8134933f08fc62a823b18d508fe120823f18990c0618c83008a970e34117828303aa0dbc1ad82c5058e152c3fdc09d015a003a07ccaf115d603e457f80f517251ad635a87fa933b267458e8c23035e2f4a4cec99d161206b45f9499d835606a45ac498b956a0a0a2b5c2bf0ad61a7c06587bb0a8e0baa4c2c009000602da4bec77b1ba2374a462c009000623124bdc37705222aec1bf497787263b924bac4b51fb5259e22384fa92bf034c77e48f58726175a3f3c4e70fcd0e8614583a0918b13a46d580cf03dd2036272844d0a1511fe1b481e508fe0e9a3e8c4f30f93367c5c889a28f4f119c0ca84a68f4b00340058aa888ff11fc31389c88a9708bc13e8db70a96095206dc22f013a036c7f546c189ce1b2c1c586b28baf13a47728da103e1174e2eb85d28433005c020897d04311ade46b86bd1181199e33681911d55194611f80948c4f01ec0178da08c3f367c19e81e48c17234446086c111a50e461c78667072213d435b82790f6d1626333899e8ab308bc3d3833d04ad13b62c485730a4d115e01e801308ad131e34e83970f9102be2268e2d03aa0fbc27284b5098204d405784d51dca38fc77e812f071e3cca1a9c353068a032c17486508827116c28543af9f3e12ec6d3418d8306063404d435789da2032187c3ef1ba109c60868ba4844300b402883d91c221e8c1e34209825206e424d8f3300b638d41c789dd02b60c9c6ee4035806a3ce2103c55911e9056e23d81b91e49051e23d8dda826b231409a8a0d14421a0c0658353068a0bac1a68677061a27dc4f989ff143a25ec8184135840e23144c28a0d131615f409a815b069a0d4c0278221037a3b344cb8146826b104c1038a21118a2614506898b0afa032c1a2869d06a604d43d285030d060bac10486d5115e259c4ba897708f61b7422e87e2840f2314506898b09a2131c103827304e1081e5068a21118a26144c58345069a1a741d78413061e1b544d58206861f283451089850a0604d2103c985040e28844c2857d118a0d341a280cb06a6283434182eb0cee0d5c457897508f600dc36e83c91f9a146c3138a9f08160c3c0f2905288270d344628345075e032c1a98a0d14421a0c17589850afa1a8434f84c70d3a013c75489750c16104c1a2804f141a3aa4462897501960d4c1758a210fa2187c4ce47d1868a26142be80cb06ae095c313897312be237a209c0cb06ae13441a2869d0daa140c2608071005a009c12a84130fa2262450a460b8d0619dc70e857504f238ec6cf830f037a3b34730855312aa182c25a86d49357185409a499d918a28344c5903e933700b41e2498b86a60d342bd873314990886791830f0441031e07980c691130904444496392c625ee4bd89fe9313243446f8593122926165108a110d1628324c1c029009a04a40d08e5102cd25ee1698a1892ef032c5288a2305a6299a4bac0cb12ea289451a82d5138925d64ec82d305ae271a4afc0cb12be288c4c5824114c525be2b78e3a92d73fe40e647818b0e2b143c0878a918b28843478a0c828f23140a3495f819625ac4af8a3092d708f411d899a92cf032c1ab834504aa3a1c3dd47d181960d5c268834508261f424b1c0cb13e5257e11f898891e303ac101435980520d62057c4e501b202bc1a6834503e226dc3d6cda1074d02be22683ef03aa139426a87ad015e2b54443c12b0f92200619e83a68f5b075420a841310020782322c31f0f5915ae1c6822f057e36b456381db20b6191400788871f4d080e11d88f0814b15ac10185848137026c052495b81423ba24accc0b165e06a45ee449996ae2d741f08b58890b1264242454b8a9641123a4c749011125560038e54864b0c947a4494b891632524a4c53d004a1b824a2c2971ed922ae22584fa913708bc151828287470d7418f83a2911f139c357488d898e142a1c0c29507023ed242dcc5d198209a45e047bb86ae1eea41fc3e107da2d8a41cc0ab082520a6366850a8ffb29fc57a47eb87f20fdc5d047e78d8a142a3decc85173a) (q (ReplayFast.packedGroup 6 0x14dc1208e330b0e086439486d905ea0bdc3b6862f1836109c20f83d1073e12241cb83c1081b386426a43c1878212f423042c988123d846f9426d803a31bc08e8b41002e150c0018053183632cc7528e6b07922fac661846d0352049c3884203835e32cc7528bea818f031c65d801d18de04745a083e3193a32cc2188ddf1d163a943488cc10912306c5f587171901031e06383ed16810476025810b1e55031e016801d04da31ba03bce131d65007650d8a1d003a327408e8b4100ee323c3ee8cbb018e329c30082c9178210c46608265081a039c08282031745103603b8c8f023a2d0400e8c9d07e300b479742c9823a2d0450e801d193a286c03b8c8f0fba32ec0638ca70c02098c77a88f101e61ce45d1874b1d0e0a7c11e8cbc818f04745a08a1d003a327450d8077191e1f7465d855d0a62108c66085ed018e105c5e0407780ee0b24653407780ee2f0400e8c9d023a2d0450d8a1d07ce32ec6598eff091e3aca164c0771782031e00e8425193901de00e8c9d023a2d0402884971746009c289811d1682125c5d18027008a098c012801d193a01442068ca707ce32ec1f884ab0c361ca439687010e96031c14f80770bfa180c65e8cc50a7e1a0427682c9001d12ae11c823d0fb232f21f8c01d193a04745a080511dfe13ac2b68ca7008a03046608a2d1d2217c41f88735047208f465e853f0b5d103608e8b41092e2e8c0138045003a327421181131982158c25587371b9e1ab430d8cbd0472103405c80770c19125e022853d003a327411d8f8f01d601e439482010efe0fe425584c6823b005c24b811d191d131e1dc8cc0892f010400e8c9d092e32ec26384ab1dea33042188bc0898f005c39b8dcf1ee61ab45d18e871979125e00e8c9d0a8615b40208497178210942188ca7198203ec2558cb30e7a1f1439986f517d6285c60d44979966007464e856d002e1ccc60d85ad077f1a44640411d803a32741df86ad197a0fac65d844b003a047464e445d8d2232ca225c3e9194d0efe02087290efe12ac66083e90773108c65343a38846330200ec3a3003a2d0400b83e307be329c6478cb31ebe150c7528ba317d603d43488b41190206bc1088809198100761d1856700920ee4647802507b6329c659801d1cde32041df87371b9e16f43438cc2877f12ac5008cc108522f021dcc3a3005a150c1e4846d196639947528cc3133e2faa1d1ccbb0ace0f941f083dd1682329c647801d074600b40378f7300961ca45e0877f14010e8e65d8ba307ca0f745a08c8f19660074013840b00de26147bf8f7506de11ec1d343239dea2f0200ec567022604345d18bc10476007450083230dfa1cdc1fa8c8f1b9e3c546f78cba873f0f1c1e4840108e213521cdc2d5035e208a1cbc007000606821c8c5690a8a184a1c5c26914fa39644f843858166234213ec38d054608bc13e821d070a0e2c2a588430166234408f845b09c2231a1c5c38d054608bc13e821d070a02ac2a588c7070f13844214385871a1a7c1518233113608bc13e8547070a258c457438586d615aa116c35d04590d4e34f835286ff13d4263437b8196168201ac0cb00690d5e1b2873e8677008c1df433187ce15da18ac0cb1eb90b6e0658f3885af0cb44d542c789de1e9a155c0070f49081616b8204854f032c7a142858d8a162213bc5451f4108ce1a287ba845b0dcc16d421f91b239220f5d0230b1d06062e1823281c70e4c0714161864e17220acca471d91053636187f681ff0b1c31d40bf86ee2512059c4db09ae210c26c88cd045a02cc431814d0fde03fc46780bf11ae0e0c72988b702b220ac0aa89af14722304449835f052e25ec1d288a10eba1d8c38f8d970eb6363c0f583871fde05b406086530b660fbc18a84fb043a087c21f8a2c82b302cc43180bf11ae0e0c07f88cf029a1fbc11689530e3e1ddc4b340bf81fe233c0598863029a1fbc11684d7119a136426d884302b2058436380be82c320ac43188c106ee2bd4523871f115e1d741d141598f1a05544608a3906ee224c1af829712f60e94450875d0e3e1d3c52988b681ff08b426d884303aa135c46680ff09b10536059886309b2136c4218fdd1182135c46680a902c222bc4b2882b045a0d7432288cf03aa03fe09a87a28167136c42184d7119a136405987ef1ffe38a40af814d067a165a059c22d09ae233426c84db108602cc469844b030223041b483891b223c3c3e187c91126021c04f84ef09ea0a6c0ac88cf11ae13ec07f87770182365c385826b93f222da0c0c0b311a6112c073822d09ae233426c84db10860a7413588d7072e09dc4158725030109de26d884309b2135c466822d01ce02cc469844b053a09ac46b82770efa1bac19c8d8d063e22dc1c888ae84ef08b405988ab11a509ae1bc826b11260dbc51d81e3115e20ac6fb83a284d713dc1cd86a30daa08e452b40b389ae233426d8843050a23042e688d7045a135c46684d909b6210c059837904d60e947b6835d112628ec457426b845a1d8c3ad896681670a2414882971142224c11780b2845b13dc11688c104ee182a116c4f90d72135c46684d909b6210c4d783691fba20ac3f780bf11ae1aec469828510c608b4457833102c228ec450808711260a341bf422d84d6233c11688b71bf205c418d87230e3640ea116c383070a1d14195866d05120aac15388931142) (ReplayFast.packedGroup 6 0x1e42010ccb30072006c640801518de00ec65d8beb004214c47008dcf0f1600fc5a0802d1cca330c2bf804918361cec0d58c5d0ea615ec0ab40499c161ccc08b8573194e17ac660403f807200fc0498c5c807f006c6408beb035e00ec65d8e010e521c4c65989dd0f0e306c244803f024e3abc0bf403980363204659801518de00ec65d8beb1436156c2ae8557193a3174660837b13ba1e1c781827318ae306c2448b411b7e380401f81a9024e0bd408c401b802a31bc01d8cbb0072156c00d8c9c807332cc01d8cbb143600e462e80f3168201dc0248c5681e700b40e38eca80ef32cc03b8689198501de00a8c6f00723174659803b19762fac2ee87290e2601dc1f28c9d06061dcc3c38e8d183500e601c8c5719660054637803b1976024c03bcb41005a01da049c03b1976084c02083e507da327465380f30066108c5d181430e521dfc0498216828732cc5f585dd1c66330c2c68cbc81e732cc00a8c6f143628748208cbd01e608e41208ba31dc2102c08a811d8a363dfc201810f892a0f62079c03b19762fac01082131bde1ca43bf82170846024e212885a807332cc00a8c6f007632ec50d8a1d00723dac238807716820f941f68c9d061e3da46534077838e01c44cb8051194e0f8464e401b8aba155c62e8cc100ba1efa00ac077193a024c00d8c57007200545e0803b197609c4063c3e1194d01de049801b18ae154401c8015178200ec65d8a1b143a10c47088221198237442bd85ed18ba099403b8eb3085e11d42328ac9018e1a5a03bca1d0aa2286c03b40938036315c00a8bc1143628740498c9d1ed632cc2388eb281272d0401d83e51975006e00a8bc100762fac010801b012503ae1f68ca681272d0465d83e5193a0fb42128ca6803732ec00d8dcf0f16024c65e85f701d603cc64e40eb997a32ec218810e8127007462e8a1b143a15241148ca707c232742bd822080373dcc6f786ad174608e465e840f1cb5005600a8c57003a317401d8cbb17d6008400d826104ce33040498cbd1c2a2d0407780ea81e714c42ad857e81d700ec65d801518ae2fac01086ad0e621bd400e8c5d142e0f9460d8c9d13ba32ca049c01518ae007462e803b19762fac010801b04ce33042ba82610a6215247438ba301d601e411d820107ea3e441e3401b80362d040778093197a3a1c5d188f10c0217b41f28ca71982108c64e40938bee1ab411e8898803700b40498ba31d0e006c65e8c9d0bee1ab411e872d1b9e1d2c3c5829f01e6329c211810f8c223302049c53101d601e4478823b040217dc1fa8eef1979006e2ad85311d0e32f42fb90150d59005601d8cbb17d61544049801b002a2e8c5a0811d18ba098c77a87390efe1e7c3c4810f193a0f847708ca6823b03041448142812703041448093168204740a1cdd10d7e0ec47f0411d81262d042a8803b197631741318ef50e6e1ce43bf86fb0f3e1e240878c9d07c2329c1148dd11dc232f41fa8ba301d601e4328410f807632ec2a88a1b143a08842b98cc10bda3b62063c0511db608341078f93113e053c71382df141d024e2a88039007632ec50d8a1d19660fb465383e5073e108464e4049943a3dac6e8804907ca3272024c7a30f0d00ee5f58a1b143a00ec5e0804918de031c64e87dd16820054077809318ba007462b8039023a3dac02d846d183606a40938a170dde1c3476289de8127287450d87dd168203bc01e805d0faa04740198c57174608ec03c89b300f2005438187050df6373c378809303fa04dc22b40c7809231bc01d8bc10a862fac0638ca71ebe2e8c00d818d18ba050c1e38dd10006043c62b41439ebe2e8c03c80eb0a860fd42048143197906367af8ba300f203ac2a1801d18ae27546e88cbd07ea050e32886f90f3608442b08cc0818f00ec0248c6f0a8610fc0a18569031a00b478a83c907ea11b40638c5d003a315c7c582770b0a20dc11c82cd0c9e177c65e8cc30c82143c3ca87ae818f3c5401680c6831b0f8c5a04143807610fc78e40c78fe63c2408f8f09009e15bc71d8071065a06340e640498076150c50d8a1d196601240638b410fba28aa063ccb300760124653806107c632743488e8b19020724101882a80932f040248b411ebe2e8c3118543141208444f6856f198232741c58c5c8093150c70884bf132d00ee5f5804900a6012c02b805518362d0464e8c5d0352049c00a826d18ae00ec6378cb30006277c1668f410472261c65e8e6b0d163dac6e883911986331423683f5198214cc2f181431d1e1e54387403b807632cc7358cc3077e005465982d507c6329c1018f5f174603d403286f30eaa1a2c7bb8cc48093031c62b803919663dac6e8847919860864637847114360c5462e8a1d023a32740248f410472089c66082c9194e3d7c8208271174632f45a080f513310b2662e8c6f198208e450d8a1d05920f06272843a859317c40248735088e2342113cc6f0072150c3388f070d2233140388c8100ea2d04101839d104d08661fa846d130e0e447a0868b13be32f46608239198a0b3429985870bc616546218796823b00e46ef8f130f463daa063cbeb018e3174087c02119661fcc5a0856f044e1a1c34882f5198632041018752818f043c64e8425018e329a087c01d18de04745a080410a86286c50e8567018e329c311810f1ebe2e8c2148cc119661a4464082c9197a))))) (q (q (q (ReplayFast.packedGroup 6 0xd1c6dd40658d8a223a02ec4c108690126272844d1d8d011e35b88d28083041473e403f808e39e201ec72b0bb900ee1b68e2880730d744e440358fd62e6a012c7bd0fd60fea011c4e3096a264a010c16d0959007e27484591051006638f8d971efa3f2c354401588c612c427583d3094500163668fa28003005465d8005191e0fac5a083e7194e0f7464e842319820064297800118ae0cbc63785ed0f22005465d8005191e0fac5a083e7194e0f7464e800118ae0cbc637802b003e108c0288cb30042126c60d89cb18ba15ec35f84251c76251c038832504fa3cc2010c0151976001464783e7194e0f7464e878718ba10941914001803e32040028c8f002a32ec1f38ca707ba327400c8cb307d62d0450d8a1d000206f40e18c1b17d63804394877f1d2a317400ecf650f0d000600f8c81000a323c00a8cbb07ce329c1ee8c9d00320fac5a080511966153c5d1801d18de000408b8c5d1d3201b45f580071c021ca43bf8e951836126c21287a8803b005465d8005191e0f9c65383dd193a108c660852f0bda007200fc0151976001464783eb16820f9c65383dd193a108c6608051196614bc0e389970a9e31bc5d185ed1f3a315c00ecf5104761cb43a58ea7084a2f0200cc0151976155c1d140019ef6251c57e826f04c21dcc17a857b04be2f043c38489009e005465d8ed109362fac60d8127008600046408a4d03560b140bf800f0e2a00ac6e78e0118ad00067bd8ba300f20014647801f1cde039c0004015996600645a0801d18ae00ac00a8c9d00a215b47048070802b1a4400e8c57000a323c1ed8ca7002a00645a0802b04e21514108885b18ba32047a68c1b05ee0c447c5889505020a846fa868b132e22c466284c11c8500763488c8100322d0400a8c5d000a323c0fb801d18de008464e83db194e1a1c4cb81f519860bbc25f8beb05a63a7a010c005191e009400c8b4100a23a2c754868718362fac66181ab024e00e200cc01908ba320200cc02118ae00146478019002a31741ef83e9193a32cc653856d1d1610944bf8c1b18de16b45e04021802a31740208005191e00641ef83e9193a32cc6538e8b084a306c34382f7198616f4394877f042a108c42d40158ade0014647801517d600d45a0803f004231bc311845d19020f7c2c28c9d19661504710805d198638241cd4021804600fc01a8b41000a323c07780211781008e01f803b006a2d040028c8f002a2fac011856f00923a245e0803d00ca1bbc6e7845d19021bb44bf8c56809300ec01a8b41000a323c00a8beb004631bc0248bc100ee1dac37b8f8680ef00fc2b78077207a32f203bc035168201245e0803d007600545f58005191e286c29a8cb30d0e330c19d898107fa0f7c62b8ba3193a00c402e82da809300fc01a8b41000a0084647403f800a323c01a844b168100ee01a8b41002a2fac0d781a9190239cc60d4035800a323c00a8beb004615bc50d82a71c76315c01a8ba300762f0403c803f194e0fe4076804918de3c0c6608093012a090403b409387f214f437f87990c7e01de30e8cbc80932f045d18ca701da001464783f900f214f411d8200807f0014647903d197a0ff41208049007e31ba024c005191e265c79a832d0a82320466182d108de111201fc241000a323c1fe802320561bfc65987310d0e0814661403b806a2e8c0028c8f14360a9c62b853d009e37942b78e3b002a2fac744827918de330401d8ca7207a32f41fe87750f3232cc3b486870676330a01dc005191e008c1ed8c9d1dfe39dc0d381911836049c6598687198600e62378710806b013c4b98027009e15bc71d8015194e00d401c8c9d1dfe01c41968e9c807300141ed8c8e806b009c0028c8f0ade38ec0278f8907b6327200ac45d000a323c00a8b41089600545a08035128e00e464e40358ade40f465e8c811436287401c8c9d00ba386c3c38773006a106c1c68c5719663a2c5268687091e11cc7a4833f069e0b146618f8505a62e8c12e8888807300141ef8c8e804310941ef8c9c802b3b446594005802a001465d8ea51965006e2a18037078d001600a803708fa330c00d80051682008462b80170b7a373c3c580391f9a32f43088cc107ca0fb41dc8c9c8073005423d8cb28043005423e801b062e15f47b5847b0d2d001665980051da20052002c015004211ec7b58c5718ba006c23e8cc3000a2d041f28017193a16f4104872918361dfc75e400598ba0054010847b1ed6315c00e8c6f006e3f3465e801b0386001460d8ebd0e6e373c7198ba3022201ca002c03702520134002800e8043006c18b857d002a11f434b401b802a3204010801b18ad00860108c80800b00dc36e80051bf5008600a8021038a32ca010ccb3007200845a08015006e286c50e847b0dba0f2428d83e507da32746538f6707b100e60108b41002a002c65980eb006e11ec0a386dd02c60b8420581e4804300542418e9703823174028801d193a31bc4cb80c68037154410d40158042327401c8c1b0036320400a8c6f007632ec5f5803f19860f9439d8b4118ba00b47848117018d00fe0108c9d196600ec65d8e6507ca2d0201cc021193a32cc01d8cbb07ca3b345a040218072006c6408cb3007632ec5f58a1b143a008462b837b1ed6374462e847908e2330c296873b18361ccc2b98eb30876330442d8bc10842011465382170bd6) (ReplayFast.packedGroup 6 0xe542bc4561852e0a7443343758256059a0f6c37706e9045e8088117031607b22aec1530b31156e14888a08aaf39047ca81e08aa305cc23343a1827e0e842a5c1370276213a122c0cb0489136e22a88c2819b034426d409981320332010c71f1efa0f342458021119d151e48289111ca6245a240c59307fd0a860aa848103c200cc150437586ea21aa29ec83b09be22ea256c32d115a0e34256800e8a6f001c037417d86ba05f20f6c00702a207b40f0417d863205f229acf7f1e1514ce14b88348a6301cc58a42f789d60fbc17b451987c6356a289c68705dd136614b889083f707ec26c434f83560d3a287c51f0a3619ba27dc6290c5613e62c0859c89ef137c49a444f889e3f6227ac6b51e7513b6055825889b713ac2288ffa83f707ec0d781ad17ad13665938b6103562c4a26bcc6318ca0f6c63044cf89be2042266c5731779131e063890c897f0ddc3fe44b180d2070479044ad83063f22255d02716ed120e02d819c86f304a470f42c989061dc41be42bd8ece257a145c0d50baa0a0204dc2c9013508c6145889c83230cb40c8419986be06620bec37902f904f615e8319027906460c88e4e819b08c406642438d9a03ca0ccc2430e860662253c5830b95128e6e6882488fb11f43a743418b06168c3164235868208d454b43018cae0c0224bc08f0b261d02248c45501a6047a09fc81d106204fc417448d9a422ebc1fc8d2e82af1b2c36084e70dce1a740ea81570a123a8c20e849087f70fec494448582ea05cc43741398272213409d8850827304dc09c890a86cb0d947d4448382ea195c246447d8e4e1f341be428f85260a4440c428d851a0a3a23ac17502e61f7a237c657100d119e0ba885c88c30c7c454445d86f20ddc43e444b8b2624c200ac0151165111e1de8d4885330de414c44458b26216221ac4eb1ccd10be2c98868884f164c4704421881e2fb2010cd970e3e13ac6a08f7d0d52132c01043158c1e0c52042ce2701090efe2718420851b0a3407383be860f17f418342f586ee0bd2020c04b0081108625d89a0882f06d44c1440f834e12121fec55f0b710fee18e891a87e70d8442a41fd8cda07f21d0c139120d079e2c9860483330d7c1d040cf89de033c0f380a1012e03240cc81ee83cf13bc06781e707a3032430f41e786da05740f3428d851a23e414d88da851b0a5414688e2877f0a743fc829711b90ee633c868f09510ec603187ee872302441c8905a8447270c1114221859608821d1c6a1131d0e6e6e889a704ad07ee0fd8c28872316444bc438b8a7e36e21bdcf031ded0dce02680511f7d096e7d2825a85f70d6c17d82cb094d0d8e0318b36869f06b458141a383462cda19dc51b1e350cbe26782fa864b147c291858486472f94658846f190d0c563e38670861f33ec1838d6d0bda35c2183c5e70bee35ba181c41d09a90bf60318b34845b36cc029822c85f7133431c835a810b003c3fd8084842b08c410a41fd83fa0b2c6da42f785922b220f5c3c30a9a07aa17ac37906e621d2176c29d05222402170cf6b04b10b6e0168eee85b30b6416d83dd0ea10b6e64b83eb16650b666418c8907ca2cc2164c1d91ef10b1e016803703950a9e19e8254854b0dbc1d342a189023f14259429f8d061a3c176428796f20cc43c98d36850719d4254425d8196097213ec98d094906160c7818484ef0f54755427380da382c02581ee84e30d245c88e26832b13bc1c98d9f03e2065455a422d87aa12a20c2c185001d0886713835a830f12e4102901103163aac1638057001e01ec1d441179aaa0d1c808818b01b2061c08b8ffc83f706a45fb41f9888608820bbc00b07b105061ae8379074a1d746cb86a90e3e3df43af874d028218f40fd822c8283365c7f7855f0caa05dc0fc851902821b8a0fcc3631b2e3fbc2af871f0caa0bec17e817705b207e40fd86e084df18d4760414f8982053a124c20506de25a41d38009022d08161b78306818f13cc39280c71dfa081430f4245848a09241ad426d8f3a16ea0d0c1a1043e04a40f042678d3e378a132c9cd1329098e10683c884bf0dbc10742419daa067211ec0350c5508ee238843a846721247e68dca804b00943de42298726075c2d2836b045e0a945148571150e08cc05885cb158e262a113c0631df108865718ede84373dd436e81e08433324410bc503190d03761b6820e81af0a94117836f0726075c5148a870b960a0c06e80d7157d08561f98eba842713047ed41579e1e075434e84e70dce1b043658ea31fda10740ab8fe709a9083e0f283a7005e03ae1c780eb00f63b92106c00708d50826366805c840b027c6d542038da23ea2100c54d078507f6334865f0a4d07de0648d9e83eb0f5425241ed80f6072c6f68027001d0726277846303aa07bc6cf861f03320d3475c40c781b2031a067c467032a052c78640c9819e03220e2c393156a07b20e1c75d065a065e15c8dd6831b014482b8e1082ff0144778415789fa3c3c0ea869d0dce1074239414f8da214220a3c4bb0a0d050e09a84d4815f203435c80ae813b0dbc1d4809d074e02b447a4127878a0f0c0019056823301440364117828a061a079c4e90a1503be22687b8806b015c6ef4025804a00d2076c14512b503ae274819703e1031e27983ef15aa031c1a683450f5a07c2063c1d5110e135204ac09d03c9024e117828680ef)) (q (ReplayFast.packedGroup 6 0x1742ab408f80be010c10d851d125224b407081f880870e1400c88cf09721b7c150821b022e138c28486cd00be010c28e887b10fe220c21781f880870e1400c88cf0972138c28486cd00be1b7c10d804311d2239c47683bd053a0ae463040438032233c25c838509c6142435c80bf0ebe1dbc36f86cd00be010c487890d131237a2021c019119e12e41c284e30a121ae405f875d0e3e084c36686df0ebe1dbc0818edf01863df4021805f1b2e3fbc14b821b1f7210fc09e80f7127624dc492808f07fe161c0a040f7852e053c49a891f011e164c18c80f6829f02fc3ae8d971fde16d438f8edf01863df4021875f0ede0a5c0a0891b084e37a209ec019119e12e41c284e30a121ae405f875d052e0ddc366805f1c8a0b5c0cb8222820724e44a0893d011e120200ac3a3002903de19c87610e121ba4081860707d6321a072c0b311d5036e2058f74818b12ac0628d6507d2351a062c3ed207102565a58ce901ee2e9a03bc07d05f5017e00c88cf00720e14027c4e3029d00e61b78019119e075425c8205007208bc027838509c63ee44b483a90426142421f800b031e021c35c86cd026a0bec02f8371018a19e42d981d100c21fbc4608077010b0a7446940778ca61ae446b86a71de61f2a02fc0db144e061413b800e809f08141b7866d012a12b201cc2490032233c01c866d0cca12e41cc813d009e01762718fc0809f006446780390cda19941cc813d0b3e197c33482051b220dbc0f184b903aa060402780e50596017470783c500ed01760728dfd0109013e00c88cf007219b4102836f042a061402e8305074e013c0e0805e80bb02cc1028019119e08540c28039027a19b433284b9039a0744027805103ea18dc5d4898d00ba008430a8a6904a633b209ec019119e00e4332836f03aa0e144b4800b03fa1f1c062c18f097213ac28483d503ea19e42658e0f087900e600c88cf0972061c01c822d075100e600c88cf040a12e41b78215030a3aac26283a707aa00e2042cdb304ba088203bc1530cf219cc31282450aa5017613e86171751013e1b781d502a2051401c84d1044100e60a88145010900666d48019070a3fd41c284c11f8600e4027805d070a0064109848900ee245448b88df0d7a370c43680bf0386151a03bc039100901761c284c11f860e1400c809d007221b41098489122e371410984c1122a1af47018547026a01da027c90900730e1400c8ff5070a13047e183851f5e0e1426086df00ba0e142608019009e1a1401c8235057203140aa81e32002121c19e8f7f006633f411b40c5870a00e406286b900ba084c46b817d043604f20bec3850072130410d81ec80730e1435c805d0426006404e803911820bd40cc875d1b2e09aa01cc3850032027402e82131266206c4a0829d0071013e1c286b900ba130400c8489009e370c0d2821b03ce07b409ec51d027a05f449288e11236247c2c981f9877a322a0bec3010ac205f20f6c51d01c224a4223892c834b05548008f7f0349079e00c83851b86013c02e821303ce24ca0d2c1e1039a41240d241e7903623bc14b8038809f0e1435c805d0426006404e896903ce013c02588c105ea235c0fc85b305020a240f641f98d561f3c3758199827a06644928301110500e649380391109079e1c28dc512d213040f381d083db05f445b41e780b6086c2d4413d900e04f43f0405d870a01747d7419986ba36ba070c93111ca164c494405d870a1ae4196801909821b7c09a805d01c205546e2853503a5038600c8385065a017426086df1c061394244807701c101760f081e515fa05440a2805c81c30e1400c8235065a0e34260848903aa41247bf8f0b03a605440ef840304ce3eca03bc4e5071a07541b7822f12d2099c1ad800b043a0384235830300ed017602e800e818b370c00c405d867e1d6200ccda9003223cc1c28fb103320e141098da90032031402e82090492245c72388df0d72245424b84c6818b066400c81e7018a06641c28da9003221b44848e470ad503166d483a91b22021c4368909121a031414881f883cf0e141098da90032245a0cccda9003220120c4c0b31225047e78081f1018f0cf454940198032031c08f818908fe01741098209049223dc47d86b912060a340be411f816623fc063c11f00320e140c4847f00ba130410982090d7238b421f81ed0492031c148819902fa249447081e7123506664a088ef124e24e40478319033107b64998931070207b4063892883db112c12488e48333164c0cc411f900600640108209023e008400c818900ba084c403828f0d7205f440d411f8032008423f880a804302cc40b4019870a3f54059811f06ba12240f6856f11fe200c480886b053a00e447b857112061af41d284c1065a1d7400c8d970f0e3f5c0108c948ae302cc2b7821311fd15be08f835d070a1fbc431856b936a25ea08fc11f056b3ec41c2411f823e26c41c2411f823e02cc7ea892e823f047c2ab8877101623ec4948931018a0a542b58dc52002147415a8ac311ca164c5e2456b926216dc0628929125a086c1de84c11c06196c5e34557816624ba08fc0b3023e1e347d8893e823f02cc49782131265033619e81f08137114406a84eb019a0fbc04d811e859f0c74452422b8fe20a7446a4197871a065c15c8557148231c4626822b0d0a1d5c1678c6c899f133c3eb45678bb6) (q (ReplayFast.packedGroup 6 0x1af414c408984ea0222022c04502d102660dc80988087039c02142f5802613b2137c49f04dd0bce2a18e1085e300dc1e383c908ee10ec09a847b0d720bae4ab8384818f031c55142cf863e0b3a170c4a3104d05460f080290f0903961028df302a102ce05980e4856f25d41c242b18562004c15b42d78d8a0c5205fc0bf18250b2e25d84fd1edd0b160ec83c084a705f47fb8203033d070e23787f0829f070c44140fb829e0c3c129830f0bd617d46884095812a03ec5794231814610c431541d3852e22e2038c04d00e1068e0e981a31055072e0e58230804b009449b82c518d632943008cb6858b0b142fa85f718c90b166448c69194617f455742bd9d66048211bc2371bbe26b2156c2bb057a136a065c0cb1ba23dac2008dd4826f069c09b40fb81f603d45d640df81be403c5aa83e31a2d0aa61938f4485471b3422c900a8543083c147c337165d065e2d28196851b0adc04e82b8850f138427b4237846e0a1c5fd83ed17f90a1e1f583e9180508c6118882a84fb25641a781e684ef251c188830d00b604b40ce41898aae0c7c0c440399f3636a401c40f9817603e209ece6d00a61eda085c0450efe05a2033c0670279034e81280d302162dc2135cc0f03522f82133c3c7078a15341d740ab8156121448c425d9e2e3e7a129cd0b0bca3432038c95500e1088e35c86928443234c80188c68317052409a41698ac63afa0a4c81910161af440d413b896a0e1209bc3a10a96212a08bc915026e04ea087c10f170e17a45c5410f8bc217cc5c6410388aa01ca06fcd191a460f7c5ac40d9a022040c0c584b903a2073406c8f1f01be052408b88bd02d1040e0c584ef044239a425c89c5022e040c26f810e844319e408dcfbb0709042e1f08b7c81a70fb428c409988f60de202ec33d1c0d004e1c2845509ca034c009821301860ab415184b500ba046c12980990146042c1bd850b0d1e19dc18881fb92aa3982051c221050e0cc441f4099855a084c1c2809901863e6c25d80d3050a0aa4051825d1055028e05183d701a619ac1518947055a084c1c2845500ba02640618f9b0976059425a801305520c444aa819d00e20b14186834d1182088c415833b081e06045ee8bdf17c60fdc23040a38546251c1568213070a01740698285097612d404c8f9b01860aa41ec873300a220ac12e80a3062219dc0fd425d82ca1a3c112c0470841046e02e80d3070a0a141098455055a0a8c28d87c701461a3c72540a388aa028c4a38733062219dc72540a388aa139421b850b02161a2c16c405d81a60e1410984bb096a1154272801301860a8c051851b0a9201741e2800312aa142c112868f200d028e25d84b507860f24406800312aa1a3c33b8311128e1efc0244099870a034c109836b057e12ec193864d01320f247b58037137902661568213070a115406982bf064e193412984bb06d613947cd809901863ef435c86770d060a7c09a82eb1f06411c0518dbd20862ac426a811b085a0b620fdc5731de21ccc6de804703f5094e272868b0b0a3c4481b4245982e091459d424993de061a122c1a917d1041e60a81a917cd028e0618dbd0546028c0838dfb048a0c420aacf7105e215240aa4245928e1f0211bcb0516120f9c58540d3870a030c415801304260aa41448f9b096a22dc460831d10860d8443184bf119d02ae242817110f1004e06182a9057609140bf80ab10560fec109838502fe030c4af82bb072e034c088845509e6142c345868f0025034e22a80d3046e257a0bfc385096a084a055c0d309e611440558e3f1d2205fc08d42459f360e1a11bce61023508d62078be717c60fb4581423197ca2cdc0d48c12845b13041c242238156383441c811b09963aca110c28704420fa41ed8b7284432da41f18d3a842b12f41c2421385e60e12104c6c509ce3e7a09dc9150276215a0fac01903e9080e1b48202840b13c45a9415196a633dc1f28d0081db231427480ed02a20f420fed02305c107e6368835683d30e0c74081e8809f006402788ce83eb3e8c40a41ed83da2f5461381af164507b60f68bf503522d7a0f6c1ad03562c320f3c959162a06bc5e841e391de25042c98938838710bc43d41a5908a1114429419982e605d4438419788b218b20c3c9c1129e06a44ed408981121d241aa83430122164412b8410830331f459d81af17d105f623f838482df150c2a4862c82ab00dc1e5414f860e0c3c2f886011b05050620d84d4827b06ec258411d8d4a157c08e86590a2e144451983fc823b157c3da87830f3e1e3c76b83fc816702cc118410f81662322081c0b31081005600a8d9c81ef01ec0828fd0808736a402140e98dba00dc11940e19b7a38d2041c4e91dca020c2eb40c78d3e1a84293401d872a3e02009cb2f18f627f44ff83ed0eca31dc63c801d165e31ec1f68c770eca004c2128bba802731645978c7b18f20fac63983ed18ee1d9406380130e6d031e502842318fd004e4fe89ff0df6373c0098c4f002e031c6f78c7d0472188420490410a9214a42d580030b16043a009c16f135237445cc823907ea03a400982fe818f27f44ff80171c6637bc5cc8239022a3b84019840b0239030e71b8384817f252c000405d81562122021c019119e12e402e86df0086155a02ec019119e075402e80150965023e00c88cf2022031c6aa405d8086006446784b9011e) (ReplayFast.packedGroup 6 0x30d20a6cc9119520f6c64f41479eea266c09140f19fe603c464483db192d03c61f383e11905038e6958d1907ba348a06bc6330d2502565bd83df1ab1020622d84e5028e01ee802896d1c22048a018c0d7038a065410f40259b86156c4604023806201ec126882b00c62cbc01184430049008e04a80230102137c41e4025806201ec01282fd1055020604088cc812b00c419b838500f60094078802310560a240428063151a2cd4793900d0886189c0558b14810b38b434780f281030e1403d80311056018c126828f097601ec018882b00c609345ad864f059a12ec236802305ca009401880231056018c03d8b770892110c0e98084804b01ec0188023105600941c28081066e230425d82e50c9e11b41668063053a0a5c042cb81168a14ec0ff872f1b9e1ec43c586430a2a18c42bf8b830cfa2df2040c031004a0cdc011882b00c601ec0408085053a0a5c26f8091118e08ac0f5889281230b34348867f0d12000459f8b390a5a081c3c58dcf03fe2ca416f8dd105c62f0c1d3883c810b020401880231056018c03d8289018e09040dc8bc3117102061c28453038d0096018882b00c6093403d8b2e80470e142268023048209d4117828901c61f9c80682bf119d008e03d828908b203c401284310d9a008c11e40258546039c144807b004a1f8c22c80f10d9a02140a6824d0102025474382310c120122040c07b01e21a7c36682890b22024407387e300620cdc1618649032e18ac051808104f629ec74989bb0a7a233426f8532832f1a4433e85050c75053614480e7004a1f8c3668db0804b01ec22c80f1049a00c41448025066e1b340118197006a02f2012c6cd004902f663a8c7707c62cba012c28908b217e42d981970ad201ec078803100460d04467822900c6053405e894f004902f60738023119e018c03d845901e2093405e825702ea22c212bcb170d222c7a0a6c0630b66093403d80e70522253c012889502ea06cc38c871f1b2e2bd41be88a3029a1f6a012c27b004908a64138821104a1b24114882d08fa207a042c4fb094e0212126c24d118102f6011801f01790936018882b073a0a741c2807b00c60c7445a86cd16850846170816f859e02c617088b10636229a042c2310c5605bc2e5407b81ce01cc018c07b00620e1411685b080f7095404288c080630a24018838504aa08b403d80b108a6090413a80f504ba08bc4b7838b04220a0413f824d054d02c601880b084570ef45b340f5884a0a62058c22d01e901ee144844d08a601ec12082750a9208bc1cd833d06763adc54f407b851221242298dd104b20902018c38504aa010c11680e7053601ec71580330162114c212803101a71fd412e4031850e095414d80b101ce010c03d8eeb051202ec21484251c5600cc01882a90ab22a6c16c40b18536039c1c2825500860a1c03d8eeb051202ec4c28dfd0ace38ac0198031055208b40628a9b0a1a08b406280b10c321fd2058c6b9050e039c14482570ab20cf42e888c1053a08ac6cc886080f7039c14d82a904aa0e14116807b016200cc120844f089a255c30c80c480f7039c14d82a9070a08b4143807b0016015c06942bf808e039c42f829d045622d4729886081a72b24226895700920b5c069407b855201ec6d9800f089a255c35c813505ee0b14095812f08d211940e782bf006a0f64062851b04c50afe4ab844d0d1a034a154c02717490a6e1c282550086039c14d802700de261402880ee853708b41db40f1851203c214cc77308460a0200cc019119d05ee769817a850f0a1c7e98384850f09546e1827481eb2cdc07a8b9e84eb039c17680c884ab3b9c1c2424184820a6c14e888a8483136445f41f5962a122c59941c791760a7446541c190920e120ddc3850d1a255a0bdc787062105e625c8126827f31fc59e81ad183104c61c286d11f7903de272838481b312ec7e640b592aa02d412040c788a60e12034c3bd10fd019e3698384807f00640bd40258b8a031a008c33502620e140dd81c70382019c00884e91e0201a40f8804b1e5a2e9419e8349072600b401382b104ba1b7c06c842504aa0f64816802480230e140e38011005a00fc36f83c4807f0e140dd81c703820efc01f88cf017e19e40fa4011870a071c0e08011090e1a1409f4011838e00441c281c101ee05e40bdcfbb119d05e6342832310fd03de0e3806704ba01441c281c10912139414c8cab026a32d4143841b08aa14dc1544067870a071c3468fac802309d4008803f070a06ec0e384e50a12233c33c80be807f00b41c28051031a3edc037401184ea019c1c281c7007e097400880511de227d427286df1e0a03dc21c403f84ea06ec0e38eff0cfa07f2008c2750376071c061825d119e32ac143842500a201bc0088e5d00021e1c6098bbf18b62e7c0bc817b00f23bec01f42a98d0a121c5378a0b09a90a6635c850884bb09746554287990e0f9c6504275838e06ec1c281c10dbe0efc0338287108509762df8c9483eb19cc1d74131870a071c7e1410d867603ea033c3850376070402181e1004e019c00c81f5119e3cbc1dc406783820e9c19f81e1038e044c04b8f3f00cd032645f87e9052a225a034c4e903e20d1c7808069021a032479f813083fb02fc467415f857e0aa209fc4bb04b9020e0af8082826f04dc09f418b8d3a062a0dccf7503f903b60a280ec82d3)))) (q (q (ReplayFast.packedGroup 6 0x1b141c240a98da20e12053c50b0709029628483848143141c1c2409f8a060e1204ec3850372141a04bc6df070901ee03d8051012d01ee1c2845b010e1b7c03d8dcb012e041404e409b870a116c04384e50026035404d8264813b3bc44ca408181020e1204bc385200a0414077407b870a116c00984e5012e03bc08284c9047601ea04bc38509ca01440c687ff047502561c284c102060e1404b84c1012a20aa04bc3850a0639341c284b50a060d3434e80970316233c7d483b30cfe070c0004097826a0d3434e8013076a011a04ac06312a1023e26a847306e9021e1c281350d722232041c41b0e8d01fe725838480d70824035880e80fb085c1c240778cc2405a030cddf00063c4a01cd033005f004c0168038804300840738385005e20ac02788cf00c205cc0398253162901861c2802f009e019c41580e7119e055c010817d00e61b44101825300ee01840528873164a219203bc07708ce2c9a03bc87310c217a4164886480c3119c590404f9fee0e12017c38501ce013a010c38500c2039c7878063105600fc00c8fb90a06020c01783ab036e00647dc803f0a02140c35c8f0f028a36a401087c306d2075436f8a97026a01da017c0631056039c03080191f7200fc281808304aa140435c87c31e1e00bc0108403135e36a41b481d503a2061403f807d026a050c4df832f075a0392042cc79035a304a041c01906523a0a03fc7c31e1e26dc04f81291c62003c0c7801880d71104104881880bf01ac1c284b7065a199c02f819080d70e1422a8fb880bf0f547fc89a4808308bc04a40398066048a018c17303d100965978691166d00866d4805e800b0e14057817d000a0e1401c84e9011e03b40f083a70142025c6d580cc800b0e140108f27004a0084793815d029603741b681e5105600c400280410ff63ad404e817d0c4e01640358023209e2eec4958c5880d701ac59680630481010601880211e4e057406e836d03ca05f40ea80a7023e02e410f89fb00fe124a002c02101ba05f4042803100d63c9c0ae836d03ca0104053811f043e001411040419e4e0b8c16e82e702ba052c523836d03ca13a43fd82711b26055422987f520a20b62018c0410062114c042403189d200841b681e51e4e052c0be815d01ba010401882af0ff62e44125806b148e231c4158241209a38bc0318bc31199009600980cf05590086415808300420e140318024808305f4146402581ce01ac274817d004a021c59680b1071e083c12f80eb1dca07c419f81df057200cc060816d01fa1c1c38d81b3062e02ca010c083105605f40208021002602a40c4811281530284009817d01d60cdc0b78c5e80430104041817d004202a40568fd5026502ce0cd880102fa1b347f880f305b23d5459681af17b502a6010808301d609047bf811f19fa06840f981c91c620e9a020c0410fdd029e3f18cfd12ed010602080610512020c05384db1b8602ca020c083105602a40538dc3008202ce0598256808302840be80eb008202c619b816f165d02a6415817d004201ac054836f04be0a844a180b0815305f412c408382fa02a41d4825901060e141d480a902fa04cc080843f048504ce15c84f4820304042298c6482030ea40be905481070e140f081e5067a0ea4054811f0252020c274861f018205b4099806b105605f4012806315de2cc40d8871d0e1204041fc88c684430ae428e822118d502a605483848227317c15d83368083010408981f31e02105c1d342599b861f8a08fc4e9023d020e6ed8477010501ae035804d06b239f40f0406b89d23c040f8804b067a01aa12bc17d118109067cd87ee847b14341c242198026048a104c449088624da0fdc9bf177906960d28cf0812b02546a241c5966e08641ef8c94834b2d441ef8cf482871ae40a1417f81e2140c12e40a980261242040c0a90102004e009817f119d065e1f681eb02d337cc6ba4159856e011a098cb3107ce2ce208acb0b07c22c1a088c11502220fa41f38b5c822b34645ac83eb1a5504465aa83ed1a39030e651810707c6126c64b403b98660fa46164013870a26e40618013070a0a2411e82410076065c0988af511263b8c38f835f022a1d7481486b91c9500ee0888385042612ec009824100761474061823d02e612240e28159034e305c4aa89cf1bf606020acc0c3034e071479381590296305c24182068223084c009824100761474061823d02e612240d381c502223b8c09881fb182d04c601d8209047a030c009819703c6069457a88930e3e1d742708169126d00ee09888c1070a090401d823d0186004c1448af51fd21c7c3ae90290d721394209424d8d22144a104c38509ce1b1420981970026090428e82570912071406181a7070a0a140cf8209047a05cc144824d182d095e1c28ee3022a1f9a126cfe9034a12fc26f831d123d090614480c3047a0e1400981311182391457a84bf0e3e0c7418f875d120a245446f828502d2245a11ec1c510c5082610483848463000c1ec422f845e0f6c1f18b6c845f2dd41f48d3c845308b441541d383a634b2103cb3b19160f7c64c41ff968632441ef8c9e83d70fa46a441d396be0fa468f40c3818620aa0e2c38509d2071422f8828838f2cf464d83e507be32bc65c8c8d097640ca0e2c1311b860ac20dcc455070906960d288470b2621520cbc131118106566b38d570e66) (q (ReplayFast.packedGroup 6 0x9c051849b000a004c0aa8100804f001400981bd1cbe009c0c581bd00e2126c07840059b2a033c051849b1d62395c3c384d31c3200140438184800b016c0468005019e133c22188c6823b018c267405b80b6042e347807e810717a408e405b8146126c085805b045a120a02dc05b093604a404182368217028c24d8101845a067a041c12d0252126c06780f703063fc4415833d074e029c14f840e8077020c01d83eb07da30aa071c10101c503360dc8013019a0692084c1b90026135a080c10107b60f9c6934105837200bc1e441019a3a0f8468b40d5820a0622068c1b9014d033606683db07d22d3a066cb4d07c633ba04dc0d10135030e5f181af18ed02ee0098154802b005459d80bb0185006e04a80dd1ec600dc23d840b08020e7c062851f003604ac066846a818732641f28cb6817702ec00a8206817732b4752822d0d220604415406f8a8602bc1e1404581ba13540a889c70a3e0f0a00dc03702561e148214015802a006c0228b3a80c3016c0cd80e9034e01ba022c3eb196d006e59d80f7008a006c031882b045a0292022c045013e32b200dccbf1426011420d842300c200540dc83bb0036203c1de80f70202044c745822d0d2219ec409882b021204fa030c0f700ca05ac0a98720808b2cec00a83e9194900f6345807e803702bc7ec40159426005c00d801501ee02bc1f781c11fb200cc01e8d750a8615b481982f119fe2ef40dd81ed039e20aa01ec0af1fb20fbc07b823b092a05da00ac017002a006e5698a8b0a86275a00ac017002a322c01e8a130216374421284230f0e049c03080bb003500f6509841b19fe12540b44015802a00f46a181eb002e35447458c2f045a20ac0d6869103a5005607b803d002e284c00a804519fe1b746f98d6d032e030c0bc40459426049c03084d508e235d200acdd1002e10b421580150f0e049c0308d7508f23d8c00dccd5179e360c6738d85181201146d185dc802b00f400b83d3002a1ccc06a8f6302f237cc60481a9188900565098d751be6006c00a4017802e00f65b5803d16fd042e10080f70836379a065c6dd039502ee07b841b1c7900f601e849b01763d8c1228178817700f424789711426061201ec971142606d43c38b4912e2284c6e88f63024e2d1c586847908e203dc7598b8909aa2c042ee842b0e52042c5c3401794260fb46458017195a00f43c380bb1ba23d8c093847908e203a460281a9019503a607b841b0189032e1f683cd14262ae466e8c511ae6065475985dd0ae62f243948d710efe281205dca13036d00f600b83ed093600f40d18ca4807b3d8c122401787da070c1098d67007a1e1c66f8425015e108c5e5882b1ba235dc00c8ccf140a1cdc39e8dcf002e1bd46f78457047202ec5da403d87da070c6b38acd142603ac01e8463028100f60758a130196333c06d8bb5084a02bc0748bcb0402301c22b803d1af1070e1f68a1302f2068c55c81c3091e06120e1ca1302f206de0d18ab9036b05dc238818482ef07040c280330792147c28d817708d505e6415821502f1068e04f81228337037472b841b018a20ac10a8e18822b04545844193842601ca0abc0131cdd050e0dc8072825f0f941f08b0881db050c076812e82a3037423880c48287050c0768d0a828703b46c385ef1b0504be0978d8b0bda344a097c5ff0bd23442076c0ed025e17842fb8d14825f03b46c485e71a1d03b62f185fb0be63432069ce19018b050c26a80a5012b0d1404a409d9822303c1ed8c0c810b0924415402993ca1d9c014838f032607da041cb1d16320f9c590407d8232153c003815080df04bc037404d81820132037c425137e1ea202bc2930fc9013602b804d00de027c16d80d2809b013402b833b079a0c4c015c02b00e501be026805701da017e116807280af01340358057013e033c34590230119015e02b81a31f32017c3fa80c480bf015c0d18f9906761ae409a819b141607ec0e8882b010a2cda02bc0ed0d1a0cec35c81351bb2015c7cc8b3719560fac03e40578396282c0fd404d8372004c19d804d042604ec1ec805100ae0482026c04d01da1a2c0bf404d805e3bba015c0cd009a00ac07580a0809b055c06680eb009a0144052828304b900ae00880cd18f20334008806f00520734013805f005603ac04e81a7036a12743b984a10106314c5f28cab05a23804397875518b606dc000408381d615b40418097018e40f42c281a1028602a41a1901f145e0ae20dac0cd192901be07580cd013a01ba0abc0eb019a02740ab83731e55055e07580cd013a00b40088acf01d6033404e83f1036a12940ab80db01d106de17c832083671a3411e41b180260ae20d0c54102a61a520cdc1c5070906460e3838482ff05fc1c240d981b20e1201fc03f0709063e1298384831b0b2c1c2418b89220e120c4ce17070906161e0838482fb099c1c2416f83f20e120aecf110709055e79f838481d303a41c2401d803a0e120aac4db0709052e119838480cb01941c241458fce0e12079c0f307090126024838481df03bc1c2401f803e0e12099c2850709048e4068384823f26541c241139f3e0e12081cfdb070904067d6838481fb39341c240ed9c060e12075c4e30709039627f838481bb13f41c240d5895e0e12067c4bb0709033625b838481831b341c240b389d20e12058c459070902be2268384815b) (ReplayFast.packedGroup 6 0x1a0c0268029186630e461b8c350a5e18c43c0402987ce3052012c01f181900860128021003e0274014868b004a03cc116882b0276233c0b9887b0276233c34580f3019e05cc26e887e8053009400f80f0804b06e4116801f004a01cc16c4025827606e4467822d1056009433d8001091631d40d68073166500960dc8021003e08b46068c0f07be14c2010c0cf045a04ec0128033003e008401482d90cf6000404f81ff018e00b400a8037083e107477680650006064435285e3128100de01080c7019e08b409d80250066007c01482d9012a00ba019c1d703aa0382017c325031900b604a813b0a7e3e5c2d3858b03190096012822d003e20ac010802905b21a1c09d88cf009206bc59f8b3316620f3c063867b000218c416a85390f661b943d5877f045a20ac0d786ed1c4a2ca46f88b2a804b007c010802905b231cc63a83df004900a61168142804308b40178073005e04ec01089e5016600a2010c013005e08b4415801f0042033c01680e30d163d34019824d03c200dc09b813918ea123436783db18ed00de5f98bef07b62fc2016c013005e00dc632801f004208b406780f117c61a2c7a68033029a09340f0802c806f00bc00f8021045a033c07881090d163d34019814d049a07841ce813717c20f6c5ef40338d16057406a402f803e028c345804101be008401780fd045a20ac010813b00d600cc09982fd029100ce079819e805f03341ce88c0805b0e7409b401f80aa04ec11680cf003e006c016802f015e20ac4cd827c805f025406e895507920f1428f8401081900b600f809501ba027c02a813b019e00b41c781f10f4200bc019840101a100ce04a841f008900be067806e805b007c067806f045a007c0dc80dd005a015400d813b005e0e5c13e882a805f007c04f813b045a033c1e48da5078a1a4c200850f06fe39b409e8246805b00b4139401f819e00bc10d8081019e00bc01983c90a3e086c0438055027608b403f80e5006e002c036814b00a6033c01990331b4a08b409d8055010e086c1e4851f006e0aac005840700e2023c00f882a806f00cc3c2846b1d0900ce019803703c100be02980cf1ed60084116802f0182057401c86870cf60bcc8198df31d4a093405e80330422029c20a84c301fe13e201cc02f018208b40678039005a00dc0918088807300bc0608058805f08b4017813b119e014c02d868b0cee001400080390916324c64b806b07da2ccc0168f2901dd016e116802f00b200b401b810080b3033c09183c48073303c60a83e1182100be03f8013019e051c0a2802f1f9a36947b582f5020a00e4043805500a6008411680c101ca20ac02d80fb11da08fc742904305de016202dc7c7013603ba02cc915022e4074498405580b607641a5835103ae033c010813b045a04cc02a8955033a40cc1e28059061a001433b80b1008e287a02ac22d049e014c067841900aa1ffc0c3882a80ab000c02a80ef0789014e09d822d0f0e014c1a8834b13de0c2c02d405380a604ec067812700c2000c73590331f9a1a4c4d1817680c3014c09d80cf024e377c1ec8ef10a46146c08f82630f8a3acc09a83530445016e0678f6b045a093c1a1835105d2008410889fc80a704ec06781270cee048a010c0a900fe02a40dc806700ea01841b382b31b860082024cbdf17c20f7c581402182760084116819f12aa01841a1833d067e063c067805b02ca02a40a180dd10560124186867b04de0314029840102f9012603083670042016c09d822d12aa082c03381b9015201d4159818f016a067c46780cf02ca050c013882b06123d5c10e87bf033a049402486872066187400a840f17b20ec457c8b3f161e2c1c5768b11160a18c42af8587079e01e44a44049804204ec11680cf0152050c013804905b1018601080a9027608b41d98fa90712067a02dc0a9027608b40b78365033d00860dc822d00e606e402d80210fdd016e054822d027620ac13e80cf02ca06e446783650bb21fbc03185511629014e13e82d9004f02544f78060803f009c00f404992aa067c1848da50d25009e013899d035206bc1f18c20804f007c24c899d03562c841f08b1a800b04ec002401f822a024c60083e318050016116882b019e001402d809900a60784013801f1d9a01242668327081e047408a4053800a012426680cf010e014a00fc087019e01242668005003e014e7ba80f701de014c038401f819e08b4002805b01323b340f08089003e01da044c82b206a08d200fc0c102ba007c20a895501b101de0028ecd004e016c0678099009208b404384cd0186040407280ef0382052c029808904f22554202838f00ee3862080c123018501c6019840707923cdc28f840c809308b4067800500e2016c04c80271d9a040434780c10092030e415806b01862cd2080c0cf000a01c40ae80f7086502667b5809902b60db40af40d189aa3b0c13786928127045409783ed17fd023615c8093056101c64ee8e57024e06fc08f8e19010e3aca02dc13b00b60014067822d072e0f147e681c080b7001406780331eea0f2428f8e19010e04ec02d8e850166040202dc1d70201009e0028ecd019e086401983c90a3e38647ba80130242021c0298f370309001606780050026009c051849b1d622ef472b878701ee134c28d8e190516016c11680710d1e0342038c01302aa09dc1a682bc80b7))) (q (ReplayFast.packedGroup 6 0xc0068929005a00e400b8003126e001400e83f3053a00646e1800f0eba1c7c003800b02da21ec7be8938800f00e4016801307e624dc14e800f0ec21c24002800d1056018c113801f000e01cc4a78b2f02c20fea00fc02d002620ac03184610b35006600188fd007200b449b829504c2003400c801e802f00b400b8021005a000400b8363105500a600081a0804f00e42c24023815a198a00ec0010205002e000800a803300e41584017856a010a00ac0010d310046000904a800f004c003400d81ee000405480a4801700340e84009800a00046f982010d3500160058001001200146ec40098012001400880010326412a008c005002a00241dd8001018e03dc05784230026064c0528caf166e32ac02687ed0bc2005a004c0130012004400c8015000a0004057801d130a0f6428d8ee12095007600a800900220ccc19680050002412c00980af0dae108c15a8425018e1e1c00e80f50362023402e9041067608c200ec2b505620074011801e803b0ad4158801f0026206402b80c8802b00140008f190017004401040098012002c06086790152001400080130d7204d41e6802b012e0f4c1ea84250846013482580151bd607ec1a5808d203d005621a80ca801703ac00080a08013013c01c82b7008e009a002c00900721a3400082eb0fea0ad4005867d066600440028047002603dc19286b30d5e007419e83490ba60ac412d85430fc60812002c01300160024346800105d60ad401c87f50022005407b803f0cfa15b42c285450052377c01a898500621acc357801d00ba108c00286b480630ad4017c039008d00a6004803900160ad40ac400b8d1a009a004c00900421a34415806316861a3401080290012002c00082eb0fea231c00a882b00c603dc0898df3045616a4211893b0bc62cf2005c0010d1a002a004c68d001100b600987ee80130004004823c805300040d94027800232d2012c00104b900860008192803f0004633401b81ee044a007c45d074900360008013001a0144008896a801b003c0068675000212a40fe400d801e000404b804d01ee1ae409a803902fe0b0416383c51ba20f1c006854d1962314c5058011039a31e471e82d3083a39ec48a40138002084a007c07f015e046c00780f70002044c4cd825d1cba004434c400f8072000408d8eff119e157405f400d842a025c4be400b818e08f2004c1b90fdd001e04587d2800b039c15780f88007025c000c00102160012000c0cf045a04ec0028013003e02bc0638003000e00041288f9706760ea41ec8dbd0016021400d4001819e08b409d80050026007c00a81b90d1219fc211882b084a1e1c347869100020ec45958b39167e2cf457d8565021e14ac318858704d209b2003c0050cfe004c2118065045a009c2128efd015e20ac06380cf0276007c0dc8317119e147400a81e30d6a053c0318030800706e4067813b01ba004c00180af001200341168005003e001c074812b004202dc00583d9084a031c211868f0d220cec01240098026033c116813b000a007c05780dd0006001c0748425018e108c0dc868f0d2229bc23580090a3e14940078021016e169c012c0ed14be2062010c2a501720782007c13b019e004c1168005003e02bc06e8003000e03a423585250a3e29bc00480c7084606e4347869102c6059c2d381dd06da03b454b87ed119608e4048400783b607540ec80851b7a003a001c0c7083602bc0dc8007000629bc1ec80c50a36148480f83910b55007e0dc81570626046429180070cba006e23580e8802706e40028691045a004c02f82d9049e006a009c1b9045a01cc00980050cfe0004348813b045a233c0fa882b04d60f94083401383720014348813b045a033c02f82d9003e0cac009401f81ba0e5c0cf83c9078a075c28f840101a5004e0dc80cf000a1a4402f82d901b60784347822d02660c9c06382251055001600980af002600143458122800b007c0128005007600841144025804a0144009804b01dd00961168013003e04ec012807b1cf90096009801f1c09008608881ad02622cd2009c03300520094010822d105604ec0678013007a00dc017802c807b20ac0dc88cf02ea05cc028817b00fa109477e887f09be20ca016c01300520094010822d105609f4016803793fa06b44a74013802619dc03f4013807200f40148025027600843c3822d1056007c0678013006e02ec014801f045a20ac0128111035a01ac59a4037822206b418880ab008a11044678b6502e601a2009c13b00421e1c0148311007200f40198025045a20ac00f80cf008202ac0228049002600da024c0511de2043418940458332248c0b8888080830c4c29180f703ae07bc4af8eb3041a3ca201cc0c101f900de467817308ea21fc2218778806702540434029804208b40138e8b00090096010822d105604ec067802500523bfc6ef8037006607546de81e6806f02544f383e9129900ce014868b01ee029c017c02102763bfc116882b04fa106c063802e80530084116882b003e00a401d827d13b600b604a80dd013e04ec067841b01d206340958fe501ad00a61168143004204ec189855500a23bc40bd8ed3004a1e1c0148c2307ce3092014c065019e00a4019802d07ce307c6248c4705f21a9449083bd123900b66198c1d186e30ec17c8082805300b40148c3a806730f41f38c4a805b) (q (ReplayFast.packedGroup 1 0x1c00780230d720004175800500120034012400f80460adc35c800105d600140048e5d0022003601480268017003401740078d72006a001c017070e) (ReplayFast.packedGroup 0 0x30d72002c0118001000a003400a40018016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21977 : (runProg 6 (evenMask 217) (s21977,get4 s21977 0) p21977).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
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
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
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
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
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
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h20 h44 h46 h62 h80 h84 h100 h103 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u37 := (R u46 (R u45 Z2299 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4305 u20 20) u62 62) u84 84) u126 126)
  have u81 := (R (R (R (R Z4306 u20 20) u62 62) u84 84) u126 126)
  have u33 := (R (R (R (R Z4307 u20 20) u62 62) u84 84) u126 126)
  have u97 := (R (R (R (R Z4308 u20 20) u62 62) u84 84) u126 126)
  have u36 := (R (R (R (R (R Z5380 u20 20) u62 62) u84 84) u100 100) u126 126)
  have good : Claims4 f s21977 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4822,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z906 u17 17) u20 20),(R (R Z6310 u16 16) u80 80),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨Z1951,Z7259,Z1951,Z1951⟩,Z2859⟩,⟨⟨(R u65 Z232 65),Z5299,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1197,Z6540,Z1197,Z1197⟩,⟨(R Z2184 u110 110),(R (R Z7442 u16 16) u80 80),(R Z2184 u110 110),(R Z2184 u110 110)⟩,(R u124 Z3089 124)⟩,⟨⟨(R Z378 u16 16),(R (R Z5582 u62 62) u126 126),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1383,Z6743,Z1383,Z1383⟩,⟨Z2469,(R Z7667 u44 44),Z2469,Z2469⟩,Z3382⟩,⟨⟨Z539,Z6034,Z539,Z539⟩,⟨(R u29 Z1568 29),(R Z6866 u44 44),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u124 Z2659 124),(R Z7831 u44 44),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4938 u20 20) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z983 u81 81) u84 84),(R (R Z6348 u16 16) u80 80),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R u103 Z2008 103),Z7344,(R u103 Z2008 103),(R u103 Z2008 103)⟩,Z2882⟩,⟨⟨Z284,(R (R (R (R Z5338 u20 20) u62 62) u84 84) u126 126),Z284,Z284⟩,⟨Z1229,(R Z6576 u44 44),Z1229,Z1229⟩,⟨Z2235,(R (R (R Z7461 u16 16) u44 44) u80 80),Z2235,Z2235⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z404 u80 80),Z5692,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R (R Z1437 u20 20) u60 60),Z6773,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u113 Z2511 113),Z7696,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3462⟩,⟨⟨Z562,Z6106,Z562,Z562⟩,⟨Z1628,(R (R Z6941 u16 16) u80 80),Z1628,Z1628⟩,Z2772,Z3823⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5083 u20 20) u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1114,Z6418,Z1114,Z1114⟩,⟨(R u36 Z2042 36),(R Z7379 u44 44),(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R (R Z2969 u60 60) u62 62)⟩,⟨⟨Z300,(R (R (R (R Z5371 u20 20) u62 62) u84 84) u126 126),Z300,Z300⟩,⟨(R u93 Z1286 93),Z6620,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u124 Z2287 124),(R (R Z7484 u16 16) u80 80),(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3284⟩,⟨⟨Z479,(R (R Z5871 u62 62) u126 126),Z479,Z479⟩,⟨(R u93 Z1486 93),(R (R Z6791 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2550 113),Z7742,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3528⟩,⟨⟨Z605,(R (R Z6174 u16 16) u80 80),Z605,Z605⟩,⟨Z1756,(R (R Z7080 u16 16) u80 80),Z1756,Z1756⟩,Z2815,Z3875⟩⟩,⟨⟨⟨Z141,(R (R Z5204 u20 20) u84 84),Z141,Z141⟩,⟨Z1148,Z6472,Z1148,Z1148⟩,⟨(R Z2082 u100 100),(R (R Z7424 u16 16) u80 80),(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R u124 Z3029 124)⟩,⟨⟨(R u103 Z345 103),(R (R Z5452 u62 62) u126 126),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1345,Z6688,Z1345,Z1345⟩,⟨(R u46 (R u45 Z2338 45) 46),(R Z7614 u44 44),(R u46 (R u45 Z2338 45) 46),(R u46 (R u45 Z2338 45) 46)⟩,Z3325⟩,⟨⟨Z504,Z5994,Z504,Z504⟩,⟨(R u29 Z1503 29),Z6838,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2587 49),(R Z7779 u44 44),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3617⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z6256,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u36 Z1824 36),(R (R Z7193 u16 16) u80 80),(R u36 Z1824 36),(R u36 Z1824 36)⟩,Z2841,(R (R Z4782 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4855,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z929,(R (R Z6318 u16 16) u80 80),Z929,Z929⟩,⟨Z1962,Z7278,Z1962,Z1962⟩,Z2867⟩,⟨⟨Z255,(R (R Z5314 u20 20) u84 84),Z255,Z255⟩,⟨Z1201,Z6548,Z1201,Z1201⟩,⟨Z2189,(R (R Z7447 u16 16) u80 80),Z2189,Z2189⟩,(R u124 Z3094 124)⟩,⟨⟨Z383,(R (R Z5606 u62 62) u126 126),Z383,Z383⟩,⟨Z1406,Z6756,Z1406,Z1406⟩,⟨(R (R Z2484 u80 80) u110 110),(R Z7672 u44 44),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,Z3395⟩,⟨⟨Z544,Z6048,Z544,Z544⟩,⟨(R u93 Z1582 93),Z6875,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2708 113),Z7839,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4948 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z988 u81 81),Z6366,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u103 Z2013 103),Z7352,(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z2890⟩,⟨⟨Z288,(R (R Z5343 u20 20) u84 84),Z288,Z288⟩,⟨Z1241,Z6586,Z1241,Z1241⟩,⟨Z2239,(R (R Z7467 u16 16) u80 80),Z2239,Z2239⟩,(R (R Z3234 u47 47) u61 61)⟩,⟨⟨(R u65 Z434 65),(R (R Z5723 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1445,(R (R Z6779 u16 16) u80 80),Z1445,Z1445⟩,⟨Z2522,(R Z7705 u44 44),Z2522,Z2522⟩,Z3488⟩,⟨⟨Z567,Z6130,Z567,Z567⟩,⟨(R Z1632 u16 16),Z6974,(R Z1632 u16 16),(R Z1632 u16 16)⟩,(R Z2782 u126 126),Z3830⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5111,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1132,Z6428,Z1132,Z1132⟩,⟨(R u36 Z2049 36),Z7386,(R u36 Z2049 36),(R u36 Z2049 36)⟩,(R u124 Z2976 124)⟩,⟨⟨Z328,(R (R Z5398 u20 20) u84 84),Z328,Z328⟩,⟨(R u93 Z1299 93),(R Z6630 u44 44),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2321 109),(R Z7505 u44 44),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3298⟩,⟨⟨Z489,Z5960,Z489,Z489⟩,⟨(R u93 Z1490 93),Z6813,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2554 113),(R Z7749 u44 44),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3546⟩,⟨⟨(R Z612 u80 80),Z6194,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1762 u97 97) u100 100),Z7147,(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,(R u103 Z2819 103),Z3883⟩⟩,⟨⟨⟨Z178,(R (R Z5220 u62 62) u126 126),Z178,Z178⟩,⟨Z1167,Z6494,Z1167,Z1167⟩,⟨(R u109 Z2128 109),(R (R Z7428 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u124 Z3033 124)⟩,⟨⟨Z354,(R (R Z5492 u62 62) u126 126),Z354,Z354⟩,⟨Z1354,Z6700,Z1354,Z1354⟩,⟨(R u109 Z2412 109),Z7635,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3335⟩,⟨⟨Z510,(R Z6002 u44 44),Z510,Z510⟩,⟨(R u93 Z1529 93),Z6842,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2602 113),(R Z7800 u44 44),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3639⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R Z6268 u44 44),(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R u36 Z1831 36),(R (R Z7197 u16 16) u80 80),(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2845,(R (R Z4788 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4887 u62 62) u126 126),Z35,Z35⟩,⟨(R Z934 u81 81),(R (R Z6328 u16 16) u80 80),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1971 u110 110),(R (R Z7299 u16 16) u80 80),(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z2872⟩,⟨⟨Z267,(R (R Z5323 u20 20) u84 84),Z267,Z267⟩,⟨Z1209,Z6560,Z1209,Z1209⟩,⟨Z2218,(R (R Z7452 u16 16) u80 80),Z2218,Z2218⟩,(R u124 Z3098 124)⟩,⟨⟨Z391,(R (R Z5641 u62 62) u126 126),Z391,Z391⟩,⟨Z1410,Z6762,Z1410,Z1410⟩,⟨(R u49 Z2492 49),Z7678,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3417⟩,⟨⟨Z548,Z6070,Z548,Z548⟩,⟨(R u93 Z1592 93),Z6889,(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2734,Z3800⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5005,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1076 93),Z6384,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2022 103),(R Z7370 u44 44),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u49 Z2895 49)⟩,⟨⟨Z292,(R (R Z5352 u20 20) u84 84),Z292,Z292⟩,⟨(R Z1249 u84 84),(R Z6602 u44 44),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u124 Z2271 124),(R (R (R Z7471 u16 16) u44 44) u80 80),(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3259⟩,⟨⟨Z455,(R (R Z5748 u62 62) u126 126),Z455,Z455⟩,⟨(R u124 Z1452 124),(R (R Z6783 u16 16) u80 80),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u49 Z2526 49),(R Z7713 u44 44),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3495⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z6140,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1654,(R Z7002 u44 44),Z1654,Z1654⟩,(R Z2786 u126 126),Z3847⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5158,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1137,Z6452,Z1137,Z1137⟩,⟨(R u103 Z2060 103),(R (R Z7403 u16 16) u80 80),(R u103 Z2060 103),(R u103 Z2060 103)⟩,(R Z2997 u126 126)⟩,⟨⟨(R u103 Z333 103),(R (R (R (R Z5410 u20 20) u62 62) u84 84) u126 126),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1321,(R Z6640 u44 44),Z1321,Z1321⟩,⟨(R u109 Z2325 109),(R Z7548 u44 44),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u124 Z3309 124)⟩,⟨⟨Z496,(R (R Z5972 u16 16) u80 80),Z496,Z496⟩,⟨(R u93 Z1494 93),Z6821,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2558 113),Z7754,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3581⟩,⟨⟨(R Z616 u80 80),Z6204,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1791 u33 33) u39 39),(R (R Z7173 u16 16) u80 80),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,(R u103 Z2823 103),Z4736⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z5254,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1180,Z6504,Z1180,Z1180⟩,⟨Z2164,(R (R Z7433 u16 16) u80 80),Z2164,Z2164⟩,(R u124 Z3080 124)⟩,⟨⟨Z360,Z5512,Z360,Z360⟩,⟨Z1358,Z6719,Z1358,Z1358⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7644,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3353⟩,⟨⟨Z518,Z6012,Z518,Z518⟩,⟨Z1553,(R Z6849 u44 44),Z1553,Z1553⟩,⟨(R u113 Z2612 113),Z7808,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3719⟩,⟨⟨(R Z773 u80 80),(R (R Z6294 u16 16) u80 80),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z7239,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2850,(R (R Z4798 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4899 u62 62) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z960 u17 17) u20 20),(R (R Z6340 u16 16) u80 80),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R Z1976 u110 110),(R (R Z7303 u16 16) u80 80),(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z2877⟩,⟨⟨Z276,(R (R Z5331 u20 20) u84 84),Z276,Z276⟩,⟨Z1216,Z6568,Z1216,Z1216⟩,⟨Z2223,(R (R Z7456 u16 16) u80 80),Z2223,Z2223⟩,(R u124 Z3103 124)⟩,⟨⟨(R Z400 u80 80),Z5674,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1414,Z6769,Z1414,Z1414⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7689,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3432⟩,⟨⟨Z556,Z6080,Z556,Z556⟩,⟨Z1604,(R (R Z6935 u16 16) u80 80),Z1604,Z1604⟩,(R Z2759 u62 62),Z3816⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5075 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1095,Z6398,Z1095,Z1095⟩,⟨(R u103 Z2027 103),Z7374,(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R u113 Z2939 113)⟩,⟨⟨Z296,(R (R Z5364 u20 20) u84 84),Z296,Z296⟩,⟨(R Z1253 u84 84),Z6612,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R u124 Z2278 124),(R (R Z7475 u16 16) u80 80),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3264⟩,⟨⟨Z472,(R (R Z5816 u62 62) u126 126),Z472,Z472⟩,⟨(R u29 Z1468 29),(R (R Z6787 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2530 49),(R Z7734 u44 44),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3501⟩,⟨⟨Z595,Z6148,Z595,Z595⟩,⟨(R Z1658 u80 80),(R (R Z7070 u16 16) u80 80),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R Z2808 u39 39),Z3855⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5188 u62 62) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1144,Z6462,Z1144,Z1144⟩,⟨Z2070,(R (R Z7412 u16 16) u80 80),Z2070,Z2070⟩,(R Z3021 u60 60)⟩,⟨⟨(R u103 Z341 103),Z5418,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1328,Z6664,Z1328,Z1328⟩,⟨(R u46 (R u45 Z2331 45) 46),(R Z7590 u44 44),(R u46 (R u45 Z2331 45) 46),(R u46 (R u45 Z2331 45) 46)⟩,Z3318⟩,⟨⟨Z500,Z5984,Z500,Z500⟩,⟨(R u93 Z1498 93),Z6831,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2577 49),Z7775,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3591⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6224,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1815 u97 97) u100 100),(R (R Z7188 u16 16) u80 80),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,(R u103 Z2832 103),Z4767⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5279,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1193,Z6524,Z1193,Z1193⟩,⟨Z2176,(R (R (R Z7437 u16 16) u44 44) u80 80),Z2176,Z2176⟩,(R u124 Z3085 124)⟩,⟨⟨Z369,Z5538,Z369,Z369⟩,⟨Z1369,Z6731,Z1369,Z1369⟩,⟨(R u46 Z2449 46),(R Z7660 u44 44),(R u46 Z2449 46),(R u46 Z2449 46)⟩,Z3372⟩,⟨⟨Z525,Z6022,Z525,Z525⟩,⟨(R u29 Z1557 29),Z6857,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2616 113),(R Z7824 u44 44),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3762⟩,⟨⟨Z900,(R (R Z6302 u16 16) u80 80),Z900,Z900⟩,⟨Z1937,Z7248,Z1937,Z1937⟩,Z2854,Z4809⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4824 u62 62) u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z907 u17 17) u20 20),(R (R Z6312 u16 16) u80 80),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨Z1954,Z7266,Z1954,Z1954⟩,Z2860⟩,⟨⟨(R u65 Z233 65),(R (R Z5308 u62 62) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1198,(R Z6542 u44 44),Z1198,Z1198⟩,⟨(R Z2185 u110 110),(R (R Z7444 u16 16) u80 80),(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R u124 Z3090 124)⟩,⟨⟨(R Z379 u16 16),(R (R Z5586 u62 62) u126 126),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1394,(R (R Z6749 u16 16) u80 80),Z1394,Z1394⟩,⟨Z2478,(R Z7668 u44 44),Z2478,Z2478⟩,Z3384⟩,⟨⟨Z541,Z6038,Z541,Z541⟩,⟨(R u29 Z1569 29),(R Z6867 u44 44),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u124 Z2665 124),Z7833,(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4939 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z984 u81 81) u84 84),Z6356,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R u103 Z2009 103),Z7345,(R u103 Z2009 103),(R u103 Z2009 103)⟩,Z2885⟩,⟨⟨Z285,(R (R Z5339 u20 20) u84 84),Z285,Z285⟩,⟨Z1230,Z6578,Z1230,Z1230⟩,⟨Z2236,(R (R Z7462 u16 16) u80 80),Z2236,Z2236⟩,Z3211⟩,⟨⟨(R Z405 u80 80),Z5694,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R (R Z1439 u20 20) u60 60),Z6774,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u113 Z2512 113),Z7697,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3463⟩,⟨⟨Z563,(R (R Z6110 u16 16) u80 80),Z563,Z563⟩,⟨(R Z1629 u16 16),(R (R Z6944 u16 16) u80 80),(R Z1629 u16 16),(R Z1629 u16 16)⟩,Z2773,Z3825⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R (R Z5086 u20 20) u62 62) u84 84) u126 126),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1119,Z6420,Z1119,Z1119⟩,⟨(R u36 Z2043 36),(R Z7382 u44 44),(R u36 Z2043 36),(R u36 Z2043 36)⟩,(R Z2970 u60 60)⟩,⟨⟨Z302,(R (R Z5372 u20 20) u84 84),Z302,Z302⟩,⟨(R u93 Z1287 93),Z6622,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2318 109),(R (R Z7486 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u124 Z3295 124)⟩,⟨⟨Z483,Z5954,Z483,Z483⟩,⟨(R u93 Z1487 93),(R (R Z6792 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2551 113),Z7743,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3531⟩,⟨⟨Z606,Z6178,Z606,Z606⟩,⟨(R (R Z1759 u97 97) u100 100),Z7110,(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩,(R u103 Z2816 103),Z3880⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R (R (R Z5206 u20 20) u62 62) u84 84) u126 126),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1154,Z6476,Z1154,Z1154⟩,⟨(R u109 Z2110 109),(R (R Z7425 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u124 Z3030 124)⟩,⟨⟨(R u103 Z346 103),Z5460,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1347,Z6690,Z1347,Z1347⟩,⟨(R u109 Z2409 109),(R Z7615 u44 44),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3327⟩,⟨⟨Z507,Z5996,Z507,Z507⟩,⟨(R u29 Z1505 29),Z6839,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2588 49),(R Z7781 u44 44),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3618⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z6260,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u36 Z1825 36),(R (R Z7194 u16 16) u80 80),(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2842,(R (R Z4784 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4857 u62 62) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z930 u81 81) u84 84),(R (R (R Z6322 u16 16) u44 44) u80 80),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1963,(R (R Z7296 u16 16) u80 80),Z1963,Z1963⟩,Z2868⟩,⟨⟨Z261,(R (R Z5316 u20 20) u84 84),Z261,Z261⟩,⟨Z1203,Z6552,Z1203,Z1203⟩,⟨Z2209,(R (R Z7448 u16 16) u80 80),Z2209,Z2209⟩,(R u124 Z3095 124)⟩,⟨⟨Z385,Z5618,Z385,Z385⟩,⟨Z1407,Z6758,Z1407,Z1407⟩,⟨(R (R Z2485 u80 80) u110 110),Z7673,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,Z3399⟩,⟨⟨Z545,Z6056,Z545,Z545⟩,⟨(R u93 Z1583 93),Z6877,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2713 113),Z7845,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R (R Z4950 u20 20) u62 62) u84 84) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1042,Z6368,Z1042,Z1042⟩,⟨(R u103 Z2015 103),Z7354,(R u103 Z2015 103),(R u103 Z2015 103)⟩,Z2891⟩,⟨⟨Z289,(R (R Z5345 u20 20) u84 84),Z289,Z289⟩,⟨Z1242,Z6588,Z1242,Z1242⟩,⟨Z2240,(R (R (R Z7468 u16 16) u44 44) u80 80),Z2240,Z2240⟩,(R (R Z3235 u47 47) u61 61)⟩,⟨⟨(R u65 Z441 65),Z5724,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u124 Z1446 124),(R (R Z6780 u16 16) u80 80),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u49 Z2523 49),Z7706,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3489⟩,⟨⟨Z568,Z6132,Z568,Z568⟩,⟨Z1639,(R Z6975 u44 44),Z1639,Z1639⟩,Z2783,Z3842⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5116,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1133,Z6432,Z1133,Z1133⟩,⟨Z2050,Z7387,Z2050,Z2050⟩,(R u124 Z2986 124)⟩,⟨⟨Z329,(R (R Z5399 u20 20) u84 84),Z329,Z329⟩,⟨(R Z1304 u81 81),(R Z6632 u44 44),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u109 Z2322 109),(R Z7524 u44 44),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3300⟩,⟨⟨Z491,Z5964,Z491,Z491⟩,⟨(R u93 Z1491 93),Z6818,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2555 113),(R Z7750 u44 44),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3547⟩,⟨⟨(R Z613 u80 80),Z6196,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1763 u97 97),(R Z7153 u44 44),(R Z1763 u97 97),(R Z1763 u97 97)⟩,Z2820,Z3884⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z5233 u62 62) u126 126),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1169,Z6496,Z1169,Z1169⟩,⟨(R Z2133 u97 97),(R (R Z7429 u16 16) u80 80),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u124 Z3034 124)⟩,⟨⟨Z356,(R (R Z5501 u62 62) u126 126),Z356,Z356⟩,⟨Z1355,Z6713,Z1355,Z1355⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7636 u44 44),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3339⟩,⟨⟨Z511,(R Z6004 u44 44),Z511,Z511⟩,⟨(R u93 Z1531 93),Z6843,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2603 113),(R Z7802 u44 44),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3641⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),Z6272,(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨(R u36 Z1834 36),(R (R Z7200 u16 16) u80 80),(R u36 Z1834 36),(R u36 Z1834 36)⟩,Z2846,(R (R Z4790 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4888,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z936,(R (R Z6330 u16 16) u80 80),Z936,Z936⟩,⟨(R Z1972 u110 110),(R (R (R Z7300 u16 16) u44 44) u80 80),(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z2873⟩,⟨⟨Z268,(R (R (R (R Z5325 u20 20) u62 62) u84 84) u126 126),Z268,Z268⟩,⟨Z1210,Z6562,Z1210,Z1210⟩,⟨Z2219,(R (R Z7453 u16 16) u80 80),Z2219,Z2219⟩,(R u124 Z3100 124)⟩,⟨⟨Z392,(R (R Z5645 u62 62) u126 126),Z392,Z392⟩,⟨Z1411,Z6763,Z1411,Z1411⟩,⟨(R u49 Z2495 49),Z7681,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3422⟩,⟨⟨Z550,(R Z6074 u44 44),Z550,Z550⟩,⟨(R u93 Z1593 93),Z6893,(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2750,Z3811⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5061,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1077 93),Z6386,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2024 103),Z7371,(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u113 Z2927 113)⟩,⟨⟨Z293,(R (R Z5358 u20 20) u84 84),Z293,Z293⟩,⟨(R Z1250 u84 84),(R Z6604 u44 44),(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨Z2272,(R (R (R Z7472 u16 16) u44 44) u80 80),Z2272,Z2272⟩,Z3260⟩,⟨⟨Z459,(R (R Z5752 u62 62) u126 126),Z459,Z459⟩,⟨(R u124 Z1455 124),(R (R Z6784 u16 16) u80 80),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u49 Z2527 49),(R Z7714 u44 44),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3496⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z6142 u44 44),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R Z1655 u80 80),(R Z7009 u44 44),(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2787,Z3849⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5161,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1140,Z6454,Z1140,Z1140⟩,⟨(R u103 Z2064 103),(R (R (R Z7404 u16 16) u44 44) u80 80),(R u103 Z2064 103),(R u103 Z2064 103)⟩,Z2999⟩,⟨⟨(R u103 Z335 103),(R (R (R (R Z5413 u20 20) u62 62) u84 84) u126 126),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1322,Z6656,Z1322,Z1322⟩,⟨(R u109 Z2326 109),(R Z7551 u44 44),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3310⟩,⟨⟨Z497,Z5974,Z497,Z497⟩,⟨(R u93 Z1495 93),(R Z6822 u44 44),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2574,(R Z7769 u44 44),Z2574,Z2574⟩,Z3582⟩,⟨⟨(R Z617 u80 80),Z6216,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u103 Z1808 103),Z7180,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u103 Z2827 103),(R (R Z4752 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R (R Z5256 u62 62) u126 126),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1181,(R Z6508 u44 44),Z1181,Z1181⟩,⟨Z2166,(R (R Z7434 u16 16) u80 80),Z2166,Z2166⟩,(R u124 Z3082 124)⟩,⟨⟨Z363,(R (R Z5519 u62 62) u126 126),Z363,Z363⟩,⟨Z1359,Z6720,Z1359,Z1359⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z7645 u44 44),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3355⟩,⟨⟨Z519,Z6014,Z519,Z519⟩,⟨(R u29 Z1554 29),Z6850,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2613 113),Z7809,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3722⟩,⟨⟨(R Z774 u80 80),(R (R Z6296 u16 16) u80 80),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z7240,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2851,Z4799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z4903 u62 62) u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z962 u17 17),(R (R Z6342 u16 16) u80 80),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u103 Z2004 103),(R (R Z7305 u16 16) u80 80),(R u103 Z2004 103),(R u103 Z2004 103)⟩,Z2878⟩,⟨⟨Z277,(R (R Z5334 u20 20) u84 84),Z277,Z277⟩,⟨Z1217,Z6570,Z1217,Z1217⟩,⟨Z2224,(R (R Z7457 u16 16) u80 80),Z2224,Z2224⟩,(R u124 Z3104 124)⟩,⟨⟨(R Z401 u80 80),(R (R Z5678 u62 62) u126 126),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1416,Z6770,Z1416,Z1416⟩,⟨(R u113 Z2506 113),(R Z7690 u44 44),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3434⟩,⟨⟨Z557,Z6084,Z557,Z557⟩,⟨Z1606,(R (R Z6936 u16 16) u80 80),Z1606,Z1606⟩,(R Z2760 u62 62),Z3818⟩⟩,⟨⟨⟨Z88,(R (R Z5077 u20 20) u84 84),Z88,Z88⟩,⟨Z1107,Z6410,Z1107,Z1107⟩,⟨(R u103 Z2028 103),Z7375,(R u103 Z2028 103),(R u103 Z2028 103)⟩,Z2942⟩,⟨⟨Z297,(R (R Z5366 u20 20) u84 84),Z297,Z297⟩,⟨Z1254,Z6614,Z1254,Z1254⟩,⟨(R u124 Z2280 124),(R (R Z7477 u16 16) u80 80),(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3272⟩,⟨⟨Z475,(R (R Z5848 u62 62) u126 126),Z475,Z475⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z6788 u16 16) u80 80),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u49 Z2531 49),Z7735,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3503⟩,⟨⟨Z599,Z6152,Z599,Z599⟩,⟨Z1712,(R (R Z7071 u16 16) u80 80),Z1712,Z1712⟩,(R Z2810 u39 39),Z3861⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5194 u20 20) u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1145,Z6464,Z1145,Z1145⟩,⟨Z2071,(R (R (R Z7416 u16 16) u44 44) u80 80),Z2071,Z2071⟩,(R Z3023 u60 60)⟩,⟨⟨(R u103 Z342 103),Z5420,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1329,Z6668,Z1329,Z1329⟩,⟨(R u46 (R u45 Z2333 45) 46),(R Z7605 u44 44),(R u46 (R u45 Z2333 45) 46),(R u46 (R u45 Z2333 45) 46)⟩,Z3319⟩,⟨⟨Z501,Z5986,Z501,Z501⟩,⟨(R u93 Z1499 93),(R Z6832 u44 44),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2578 49),(R Z7776 u44 44),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3613⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z6234 u16 16) u80 80),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u36 Z1819 36),(R (R Z7190 u16 16) u80 80),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u103 Z2833 103),(R (R Z4768 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5283 u62 62) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1194,Z6534,Z1194,Z1194⟩,⟨Z2177,(R (R Z7438 u16 16) u80 80),Z2177,Z2177⟩,(R u124 Z3086 124)⟩,⟨⟨Z372,(R (R Z5540 u62 62) u126 126),Z372,Z372⟩,⟨Z1370,(R (R Z6733 u16 16) u80 80),Z1370,Z1370⟩,⟨(R (R (R Z2460 u16 16) u44 44) u47 47),Z7661,(R (R (R Z2460 u16 16) u44 44) u47 47),(R (R (R Z2460 u16 16) u44 44) u47 47)⟩,Z3373⟩,⟨⟨Z530,Z6024,Z530,Z530⟩,⟨(R u29 Z1565 29),Z6862,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2617 113),(R Z7826 u44 44),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3763⟩,⟨⟨Z901,(R (R Z6304 u16 16) u80 80),Z901,Z901⟩,⟨Z1940,Z7249,Z1940,Z1940⟩,Z2855,(R (R Z4811 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4836 u62 62) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z908 u17 17),(R (R Z6314 u16 16) u80 80),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1956,Z7267,Z1956,Z1956⟩,Z2864⟩,⟨⟨Z244,(R (R Z5312 u62 62) u126 126),Z244,Z244⟩,⟨Z1199,(R Z6544 u44 44),Z1199,Z1199⟩,⟨(R Z2187 u110 110),(R (R Z7445 u16 16) u80 80),(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R u124 Z3091 124)⟩,⟨⟨Z380,(R (R Z5596 u62 62) u126 126),Z380,Z380⟩,⟨Z1395,Z6754,Z1395,Z1395⟩,⟨(R Z2482 u110 110),(R Z7669 u44 44),(R Z2482 u110 110),(R Z2482 u110 110)⟩,Z3385⟩,⟨⟨Z542,(R (R Z6042 u16 16) u80 80),Z542,Z542⟩,⟨(R u93 Z1580 93),(R Z6868 u44 44),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2677 u84 84) u100 100),Z7834,(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4940 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z985 u81 81) u84 84),Z6360,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R u103 Z2010 103),Z7347,(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z2888⟩,⟨⟨Z286,(R (R Z5340 u20 20) u84 84),Z286,Z286⟩,⟨Z1231,Z6580,Z1231,Z1231⟩,⟨Z2237,(R (R Z7463 u16 16) u80 80),Z2237,Z2237⟩,Z3216⟩,⟨⟨Z406,(R (R Z5703 u62 62) u126 126),Z406,Z406⟩,⟨Z1442,Z6777,Z1442,Z1442⟩,⟨(R u113 Z2515 113),(R Z7698 u44 44),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3464⟩,⟨⟨Z564,Z6114,Z564,Z564⟩,⟨(R Z1630 u16 16),Z6951,(R Z1630 u16 16),(R Z1630 u16 16)⟩,Z2776,Z3826⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5098,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1122,(R Z6424 u44 44),Z1122,Z1122⟩,⟨(R u36 Z2047 36),Z7383,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R (R Z2972 u60 60) u62 62)⟩,⟨⟨Z308,(R (R Z5385 u20 20) u84 84),Z308,Z308⟩,⟨(R u93 Z1292 93),Z6624,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2319 109),(R (R Z7488 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u124 Z3296 124)⟩,⟨⟨Z486,Z5956,Z486,Z486⟩,⟨(R u93 Z1488 93),(R Z6799 u44 44),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2552 113),Z7747,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3540⟩,⟨⟨Z607,Z6180,Z607,Z607⟩,⟨(R (R Z1760 u97 97) u100 100),Z7113,(R (R Z1760 u97 97) u100 100),(R (R Z1760 u97 97) u100 100)⟩,Z2817,Z3881⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5207 u20 20) u84 84),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1155,Z6480,Z1155,Z1155⟩,⟨(R u109 Z2116 109),(R (R Z7426 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u124 Z3031 124)⟩,⟨⟨Z347,(R (R Z5462 u62 62) u126 126),Z347,Z347⟩,⟨Z1348,Z6692,Z1348,Z1348⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z7617 u44 44),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3328⟩,⟨⟨Z508,Z5998,Z508,Z508⟩,⟨(R u93 Z1527 93),Z6840,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2590 49),(R Z7797 u44 44),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3619⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z6262,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u36 Z1828 36),(R (R (R Z7195 u16 16) u44 44) u80 80),(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z2843,(R (R Z4785 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4858,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z932 u81 81) u84 84),(R (R (R Z6324 u16 16) u44 44) u80 80),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1966,(R (R Z7297 u16 16) u80 80),Z1966,Z1966⟩,Z2869⟩,⟨⟨Z262,(R (R Z5318 u20 20) u84 84),Z262,Z262⟩,⟨Z1204,Z6554,Z1204,Z1204⟩,⟨(R (R (R Z2212 u41 41) u44 44) u47 47),(R (R Z7449 u16 16) u80 80),(R (R (R Z2212 u41 41) u44 44) u47 47),(R (R (R Z2212 u41 41) u44 44) u47 47)⟩,(R u124 Z3096 124)⟩,⟨⟨Z386,(R (R Z5623 u62 62) u126 126),Z386,Z386⟩,⟨Z1408,Z6759,Z1408,Z1408⟩,⟨(R (R Z2487 u80 80) u110 110),Z7674,(R (R Z2487 u80 80) u110 110),(R (R Z2487 u80 80) u110 110)⟩,Z3413⟩,⟨⟨Z546,Z6062,Z546,Z546⟩,⟨(R u93 Z1590 93),Z6880,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2720 113),Z3795⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4951 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1044 29),(R Z6374 u44 44),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z2016 103),Z7356,(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z2892⟩,⟨⟨Z290,(R (R Z5347 u20 20) u84 84),Z290,Z290⟩,⟨Z1243,Z6592,Z1243,Z1243⟩,⟨Z2241,(R (R (R Z7469 u16 16) u44 44) u80 80),Z2241,Z2241⟩,(R (R Z3237 u47 47) u61 61)⟩,⟨⟨(R u65 Z446 65),(R (R Z5736 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u124 Z1449 124),(R (R Z6781 u16 16) u80 80),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u49 Z2524 49),Z7707,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3491⟩,⟨⟨Z573,Z6136,Z573,Z573⟩,⟨Z1641,Z6984,Z1641,Z1641⟩,(R Z2784 u126 126),Z3843⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5118,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1134,Z6434,Z1134,Z1134⟩,⟨(R u103 Z2058 103),(R (R Z7399 u16 16) u80 80),(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u124 Z2987 124)⟩,⟨⟨(R u103 Z330 103),(R (R (R (R Z5401 u20 20) u62 62) u84 84) u126 126),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1307,(R Z6636 u44 44),Z1307,Z1307⟩,⟨(R u109 Z2323 109),(R Z7532 u44 44),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u124 Z3307 124)⟩,⟨⟨Z492,Z5968,Z492,Z492⟩,⟨(R u93 Z1492 93),Z6819,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2556 113),(R Z7751 u44 44),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3564⟩,⟨⟨(R Z614 u80 80),Z6200,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1765,(R Z7157 u44 44),Z1765,Z1765⟩,(R u103 Z2821 103),Z3885⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z5245 u62 62) u126 126),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1178,Z6500,Z1178,Z1178⟩,⟨Z2136,(R (R Z7431 u16 16) u80 80),Z2136,Z2136⟩,(R u124 Z3035 124)⟩,⟨⟨Z357,(R (R Z5504 u62 62) u126 126),Z357,Z357⟩,⟨Z1356,Z6714,Z1356,Z1356⟩,⟨(R u109 Z2420 109),Z7642,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3351⟩,⟨⟨Z512,Z6006,Z512,Z512⟩,⟨(R u93 Z1532 93),Z6847,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2604 113),Z7803,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3642⟩,⟨⟨(R Z771 u80 80),Z6278,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u36 Z1837 36),(R (R Z7201 u16 16) u80 80),(R u36 Z1837 36),(R u36 Z1837 36)⟩,Z2847,(R (R Z4795 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4892 u62 62) u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z957 u17 17) u20 20),(R (R Z6332 u16 16) u80 80),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R Z1974 u110 110),(R (R Z7301 u16 16) u80 80),(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z2874⟩,⟨⟨Z270,(R (R Z5328 u20 20) u84 84),Z270,Z270⟩,⟨Z1211,Z6564,Z1211,Z1211⟩,⟨Z2220,(R (R (R Z7454 u16 16) u44 44) u80 80),Z2220,Z2220⟩,(R u124 Z3101 124)⟩,⟨⟨Z395,(R (R Z5648 u62 62) u126 126),Z395,Z395⟩,⟨Z1412,(R (R Z6764 u16 16) u80 80),Z1412,Z1412⟩,⟨(R u49 Z2496 49),Z7684,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3424⟩,⟨⟨Z551,(R Z6076 u44 44),Z551,Z551⟩,⟨(R u93 Z1594 93),(R (R Z6932 u16 16) u80 80),(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2757,Z3813⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5073 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1082 93),Z6392,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2025 103),Z7372,(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R u113 Z2933 113)⟩,⟨⟨Z294,(R (R Z5359 u20 20) u84 84),Z294,Z294⟩,⟨Z1251,Z6606,Z1251,Z1251⟩,⟨(R u124 Z2274 124),(R (R (R Z7473 u16 16) u44 44) u80 80),(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3261⟩,⟨⟨Z465,(R (R Z5800 u62 62) u126 126),Z465,Z465⟩,⟨(R u124 Z1458 124),(R (R Z6785 u16 16) u80 80),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u49 Z2528 49),(R Z7717 u44 44),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3498⟩,⟨⟨Z593,(R Z6144 u44 44),Z593,Z593⟩,⟨(R Z1656 u80 80),(R Z7017 u44 44),(R Z1656 u80 80),(R Z1656 u80 80)⟩,Z2789,Z3853⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5163 u62 62) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1142,Z6456,Z1142,Z1142⟩,⟨(R u103 Z2065 103),(R (R Z7406 u16 16) u80 80),(R u103 Z2065 103),(R u103 Z2065 103)⟩,Z3012⟩,⟨⟨(R u103 Z336 103),(R (R Z5414 u20 20) u84 84),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1323,Z6658,Z1323,Z1323⟩,⟨(R (R u109 Z2328 109) u110 110),Z7552,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,(R Z3314 u126 126)⟩,⟨⟨Z498,Z5980,Z498,Z498⟩,⟨(R u93 Z1496 93),Z6829,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2575,Z7770,Z2575,Z2575⟩,Z3585⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6218,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u103 Z1809 103),Z7183,(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u103 Z2829 103),Z4754⟩⟩,⟨⟨⟨(R (R Z193 u84 84) u100 100),Z5257,(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨Z1184,Z6512,Z1184,Z1184⟩,⟨Z2170,(R (R Z7435 u16 16) u80 80),Z2170,Z2170⟩,(R u124 Z3083 124)⟩,⟨⟨Z365,Z5528,Z365,Z365⟩,⟨Z1360,Z6723,Z1360,Z1360⟩,⟨(R u109 Z2424 109),Z7652,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3357⟩,⟨⟨Z522,Z6016,Z522,Z522⟩,⟨(R u29 Z1555 29),Z6855,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2614 113),(R Z7818 u44 44),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3756⟩,⟨⟨Z776,(R (R Z6298 u16 16) u80 80),Z776,Z776⟩,⟨Z1924,Z7243,Z1924,Z1924⟩,Z2852,Z4802⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4910,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z979,(R (R Z6344 u16 16) u80 80),Z979,Z979⟩,⟨(R u103 Z2006 103),Z7324,(R u103 Z2006 103),(R u103 Z2006 103)⟩,Z2879⟩,⟨⟨Z281,(R (R Z5335 u20 20) u84 84),Z281,Z281⟩,⟨Z1221,Z6572,Z1221,Z1221⟩,⟨Z2230,(R (R Z7459 u16 16) u80 80),Z2230,Z2230⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z402,Z5679,Z402,Z402⟩,⟨Z1419,Z6771,Z1419,Z1419⟩,⟨(R u113 Z2507 113),Z7691,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3436⟩,⟨⟨Z560,Z6090,Z560,Z560⟩,⟨Z1624,(R (R Z6938 u16 16) u80 80),Z1624,Z1624⟩,Z2763,Z3820⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5079 u20 20) u84 84),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1108,Z6412,Z1108,Z1108⟩,⟨(R u103 Z2029 103),Z7376,(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z2966⟩,⟨⟨Z298,(R (R Z5368 u20 20) u84 84),Z298,Z298⟩,⟨(R u29 Z1255 29),Z6616,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2281,(R (R Z7481 u16 16) u80 80),Z2281,Z2281⟩,Z3273⟩,⟨⟨Z476,(R (R Z5852 u62 62) u126 126),Z476,Z476⟩,⟨(R u93 Z1484 93),(R (R Z6789 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2532 49),Z7740,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3505⟩,⟨⟨Z600,Z6154,Z600,Z600⟩,⟨(R u36 Z1723 36),(R (R Z7074 u16 16) u80 80),(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R Z2811 u39 39),Z3866⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5196 u20 20) u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1146,(R Z6468 u44 44),Z1146,Z1146⟩,⟨Z2072,(R (R Z7421 u16 16) u80 80),Z2072,Z2072⟩,(R u124 Z3026 124)⟩,⟨⟨Z343,Z5427,Z343,Z343⟩,⟨Z1336,Z6676,Z1336,Z1336⟩,⟨(R u46 (R u45 Z2334 45) 46),Z7607,(R u46 (R u45 Z2334 45) 46),(R u46 (R u45 Z2334 45) 46)⟩,Z3320⟩,⟨⟨Z502,Z5990,Z502,Z502⟩,⟨(R u29 Z1501 29),Z6833,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2579 49),(R Z7777 u44 44),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3614⟩,⟨⟨Z671,Z6238,Z671,Z671⟩,⟨(R u36 Z1821 36),(R (R Z7191 u16 16) u80 80),(R u36 Z1821 36),(R u36 Z1821 36)⟩,Z2835,Z4769⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5284,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1195,Z6536,Z1195,Z1195⟩,⟨Z2182,(R (R Z7439 u16 16) u80 80),Z2182,Z2182⟩,(R u124 Z3087 124)⟩,⟨⟨(R Z374 u16 16),(R (R Z5557 u62 62) u126 126),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1376,Z6736,Z1376,Z1376⟩,⟨Z2466,Z7662,Z2466,Z2466⟩,Z3375⟩,⟨⟨Z531,Z6026,Z531,Z531⟩,⟨(R u29 Z1566 29),(R Z6863 u44 44),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2628,(R Z7827 u44 44),Z2628,Z2628⟩,Z3764⟩,⟨⟨(R (R Z904 u17 17) u20 20),(R (R Z6306 u16 16) u80 80),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨Z1943,Z7251,Z1943,Z1943⟩,Z2856,Z4812⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4847 u62 62) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z927,(R (R Z6316 u16 16) u80 80),Z927,Z927⟩,⟨Z1957,(R Z7273 u44 44),Z1957,Z1957⟩,Z2866⟩,⟨⟨Z247,(R (R Z5313 u20 20) u84 84),Z247,Z247⟩,⟨Z1200,Z6546,Z1200,Z1200⟩,⟨(R Z2188 u110 110),(R (R (R Z7446 u16 16) u44 44) u80 80),(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R u124 Z3092 124)⟩,⟨⟨Z382,Z5601,Z382,Z382⟩,⟨Z1396,Z6755,Z1396,Z1396⟩,⟨(R (R Z2483 u80 80) u110 110),(R Z7670 u44 44),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,Z3394⟩,⟨⟨Z543,Z6046,Z543,Z543⟩,⟨(R u93 Z1581 93),Z6874,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2682 49),Z7836,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4941 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z986 u81 81) u84 84),Z6362,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R u103 Z2012 103),Z7348,(R u103 Z2012 103),(R u103 Z2012 103)⟩,Z2889⟩,⟨⟨Z287,(R (R Z5341 u20 20) u84 84),Z287,Z287⟩,⟨Z1236,Z6584,Z1236,Z1236⟩,⟨Z2238,(R (R Z7466 u16 16) u80 80),Z2238,Z2238⟩,(R Z3233 u61 61)⟩,⟨⟨(R u1 Z408 1),(R (R Z5707 u62 62) u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u124 Z1443 124),Z6778,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7699,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3465⟩,⟨⟨Z565,Z6118,Z565,Z565⟩,⟨(R Z1631 u16 16),Z6971,(R Z1631 u16 16),(R Z1631 u16 16)⟩,(R Z2781 u126 126),Z3829⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5100 u62 62) u126 126),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1124,Z6426,Z1124,Z1124⟩,⟨(R u36 Z2048 36),Z7384,(R u36 Z2048 36),(R u36 Z2048 36)⟩,(R u124 Z2975 124)⟩,⟨⟨(R Z323 u39 39),(R (R (R (R Z5388 u20 20) u62 62) u84 84) u126 126),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1293 93),Z6626,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2320 109),(R Z7494 u44 44),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u124 Z3297 124)⟩,⟨⟨Z488,Z5958,Z488,Z488⟩,⟨(R u93 Z1489 93),Z6801,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2553 113),(R Z7748 u44 44),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3545⟩,⟨⟨Z611,Z6192,Z611,Z611⟩,⟨(R (R Z1761 u97 97) u100 100),(R Z7130 u44 44),(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩,Z2818,Z3882⟩⟩,⟨⟨⟨Z172,Z5218,Z172,Z172⟩,⟨Z1158,Z6484,Z1158,Z1158⟩,⟨(R u109 Z2122 109),(R (R (R Z7427 u16 16) u44 44) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 Z3032 124)⟩,⟨⟨Z353,(R (R Z5479 u62 62) u126 126),Z353,Z353⟩,⟨Z1349,Z6696,Z1349,Z1349⟩,⟨(R u109 Z2411 109),Z7618,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3333⟩,⟨⟨Z509,Z6000,Z509,Z509⟩,⟨(R u93 Z1528 93),(R Z6841 u44 44),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2591 49),(R Z7798 u44 44),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3620⟩,⟨⟨(R Z722 u110 110),Z6264,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u36 Z1830 36),(R (R Z7196 u16 16) u80 80),(R u36 Z1830 36),(R u36 Z1830 36)⟩,Z2844,(R (R Z4787 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4874 u62 62) u126 126),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R Z933 u81 81) u84 84),(R (R Z6326 u16 16) u80 80),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1969,(R (R Z7298 u16 16) u80 80),Z1969,Z1969⟩,Z2871⟩,⟨⟨Z263,(R (R Z5320 u20 20) u84 84),Z263,Z263⟩,⟨Z1205,Z6556,Z1205,Z1205⟩,⟨Z2217,(R (R Z7451 u16 16) u80 80),Z2217,Z2217⟩,(R u124 Z3097 124)⟩,⟨⟨Z389,(R (R Z5636 u62 62) u126 126),Z389,Z389⟩,⟨Z1409,Z6760,Z1409,Z1409⟩,⟨(R u49 Z2491 49),Z7677,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3415⟩,⟨⟨Z547,Z6066,Z547,Z547⟩,⟨(R u93 Z1591 93),(R (R Z6886 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2731,Z3797⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4980,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1070 93),Z6378,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2021 103),Z7357,(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z2893⟩,⟨⟨Z291,(R (R (R (R Z5350 u20 20) u62 62) u84 84) u126 126),Z291,Z291⟩,⟨(R Z1248 u84 84),Z6596,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z2269,(R (R (R Z7470 u16 16) u44 44) u80 80),Z2269,Z2269⟩,Z3258⟩,⟨⟨(R u65 Z447 65),(R (R Z5745 u62 62) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1451,(R (R Z6782 u16 16) u80 80),Z1451,Z1451⟩,⟨(R u49 Z2525 49),Z7711,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3493⟩,⟨⟨Z579,Z6138,Z579,Z579⟩,⟨(R Z1653 u80 80),Z6991,(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R Z2785 u126 126),Z3845⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5141,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1135,Z6436,Z1135,Z1135⟩,⟨(R u103 Z2059 103),(R (R Z7400 u16 16) u80 80),(R u103 Z2059 103),(R u103 Z2059 103)⟩,(R u124 Z2988 124)⟩,⟨⟨Z331,(R (R (R (R Z5406 u20 20) u62 62) u84 84) u126 126),Z331,Z331⟩,⟨Z1316,(R Z6638 u44 44),Z1316,Z1316⟩,⟨(R u109 Z2324 109),(R Z7547 u44 44),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u124 Z3308 124)⟩,⟨⟨Z495,(R (R Z5970 u16 16) u80 80),Z495,Z495⟩,⟨(R u93 Z1493 93),Z6820,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2557 113),(R Z7753 u44 44),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3575⟩,⟨⟨Z615,Z6202,Z615,Z615⟩,⟨(R u36 Z1774 36),Z7158,(R u36 Z1774 36),(R u36 Z1774 36)⟩,Z2822,Z3886⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z5249,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1179,Z6502,Z1179,Z1179⟩,⟨Z2156,(R (R Z7432 u16 16) u80 80),Z2156,Z2156⟩,Z3051⟩,⟨⟨Z359,(R (R Z5508 u62 62) u126 126),Z359,Z359⟩,⟨Z1357,(R (R Z6716 u16 16) u80 80),Z1357,Z1357⟩,⟨(R u109 Z2421 109),Z7643,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3352⟩,⟨⟨Z513,Z6008,Z513,Z513⟩,⟨(R u93 Z1534 93),Z6848,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2605 113),Z7804,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3672⟩,⟨⟨(R Z772 u80 80),Z6286,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z7238,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2849,(R (R (R (R Z4797 u20 20) u62 62) u84 84) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4896 u62 62) u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z959 u17 17) u20 20),(R (R Z6334 u16 16) u80 80),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R Z1975 u110 110),(R (R Z7302 u16 16) u80 80),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z2876⟩,⟨⟨Z275,(R (R Z5329 u20 20) u84 84),Z275,Z275⟩,⟨Z1215,Z6566,Z1215,Z1215⟩,⟨Z2222,(R (R Z7455 u16 16) u80 80),Z2222,Z2222⟩,(R u124 Z3102 124)⟩,⟨⟨Z398,(R (R Z5652 u62 62) u126 126),Z398,Z398⟩,⟨Z1413,Z6768,Z1413,Z1413⟩,⟨(R u49 Z2499 49),Z7688,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3427⟩,⟨⟨Z555,Z6078,Z555,Z555⟩,⟨(R u93 Z1595 93),(R (R Z6934 u16 16) u80 80),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R Z2758 u62 62),Z3814⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5074 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1091 u81 81),Z6394,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u103 Z2026 103),Z7373,(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u113 Z2934 113)⟩,⟨⟨Z295,(R (R (R (R Z5361 u20 20) u62 62) u84 84) u126 126),Z295,Z295⟩,⟨(R Z1252 u84 84),Z6608,(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨Z2275,(R (R Z7474 u16 16) u80 80),Z2275,Z2275⟩,Z3263⟩,⟨⟨Z471,(R (R Z5812 u62 62) u126 126),Z471,Z471⟩,⟨(R Z1460 u84 84),(R (R (R Z6786 u16 16) u44 44) u80 80),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u49 Z2529 49),Z7733,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3500⟩,⟨⟨Z594,Z6146,Z594,Z594⟩,⟨(R Z1657 u80 80),(R Z7021 u44 44),(R Z1657 u80 80),(R Z1657 u80 80)⟩,Z2796,Z3854⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5174,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1143,Z6458,Z1143,Z1143⟩,⟨(R u103 Z2066 103),(R (R Z7409 u16 16) u80 80),(R u103 Z2066 103),(R u103 Z2066 103)⟩,Z3018⟩,⟨⟨Z340,(R (R (R (R Z5417 u20 20) u62 62) u84 84) u126 126),Z340,Z340⟩,⟨Z1327,Z6660,Z1327,Z1327⟩,⟨(R u46 (R u45 Z2330 45) 46),(R Z7581 u44 44),(R u46 (R u45 Z2330 45) 46),(R u46 (R u45 Z2330 45) 46)⟩,Z3317⟩,⟨⟨Z499,Z5982,Z499,Z499⟩,⟨(R u93 Z1497 93),Z6830,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2576 49),Z7771,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3589⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6220,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u103 Z1810 103),Z7187,(R u103 Z1810 103),(R u103 Z1810 103)⟩,(R u103 Z2830 103),(R (R Z4766 u62 62) u126 126)⟩⟩,⟨⟨⟨Z194,(R (R Z5266 u62 62) u126 126),Z194,Z194⟩,⟨Z1190,Z6516,Z1190,Z1190⟩,⟨Z2171,(R (R Z7436 u16 16) u80 80),Z2171,Z2171⟩,(R u124 Z3084 124)⟩,⟨⟨Z366,(R (R Z5530 u62 62) u126 126),Z366,Z366⟩,⟨Z1368,(R Z6724 u44 44),Z1368,Z1368⟩,⟨Z2435,(R Z7653 u44 44),Z2435,Z2435⟩,Z3359⟩,⟨⟨Z524,Z6020,Z524,Z524⟩,⟨(R u29 Z1556 29),(R Z6856 u44 44),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2615 113),(R Z7823 u44 44),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3758⟩,⟨⟨Z883,(R (R Z6300 u16 16) u80 80),Z883,Z883⟩,⟨Z1936,Z7247,Z1936,Z1936⟩,Z2853,Z4804⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z4921 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z980,(R (R Z6346 u16 16) u80 80),Z980,Z980⟩,⟨(R u103 Z2007 103),Z7326,(R u103 Z2007 103),(R u103 Z2007 103)⟩,Z2880⟩,⟨⟨Z282,(R (R Z5336 u20 20) u84 84),Z282,Z282⟩,⟨(R Z1224 u20 20),(R Z6574 u44 44),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2231,(R (R Z7460 u16 16) u80 80),Z2231,Z2231⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z403 u80 80),(R (R Z5691 u62 62) u126 126),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1425,(R Z6772 u44 44),Z1425,Z1425⟩,⟨(R u113 Z2508 113),Z7692,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3460⟩,⟨⟨Z561,Z6102,Z561,Z561⟩,⟨(R Z1627 u16 16),(R (R (R Z6939 u16 16) u44 44) u80 80),(R Z1627 u16 16),(R Z1627 u16 16)⟩,Z2764,Z3821⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5081 u20 20) u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1111,Z6416,Z1111,Z1111⟩,⟨Z2030,(R Z7378 u44 44),Z2030,Z2030⟩,(R (R Z2968 u60 60) u62 62)⟩,⟨⟨Z299,(R (R Z5369 u20 20) u84 84),Z299,Z299⟩,⟨(R u93 Z1281 93),Z6618,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u124 Z2284 124),(R (R Z7482 u16 16) u80 80),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3274⟩,⟨⟨Z478,(R (R Z5868 u62 62) u126 126),Z478,Z478⟩,⟨(R u93 Z1485 93),(R (R Z6790 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2549 113),(R Z7741 u44 44),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3506⟩,⟨⟨Z601,Z6156,Z601,Z601⟩,⟨(R Z1737 u33 33),(R (R (R Z7075 u16 16) u44 44) u80 80),(R Z1737 u33 33),(R Z1737 u33 33)⟩,(R Z2812 u39 39),Z3868⟩⟩,⟨⟨⟨Z139,(R (R Z5197 u20 20) u84 84),Z139,Z139⟩,⟨Z1147,Z6470,Z1147,Z1147⟩,⟨Z2076,(R (R Z7423 u16 16) u80 80),Z2076,Z2076⟩,(R u124 Z3028 124)⟩,⟨⟨(R u103 Z344 103),(R (R Z5441 u62 62) u126 126),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1344,Z6680,Z1344,Z1344⟩,⟨(R u46 (R u45 Z2336 45) 46),(R Z7613 u44 44),(R u46 (R u45 Z2336 45) 46),(R u46 (R u45 Z2336 45) 46)⟩,Z3321⟩,⟨⟨Z503,Z5992,Z503,Z503⟩,⟨(R u29 Z1502 29),Z6834,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2586 49),(R Z7778 u44 44),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3615⟩,⟨⟨Z714,Z6254,Z714,Z714⟩,⟨(R u36 Z1822 36),(R (R Z7192 u16 16) u80 80),(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2840,Z4772⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5296 u62 62) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1196,Z6538,Z1196,Z1196⟩,⟨(R Z2183 u110 110),(R (R Z7440 u16 16) u80 80),(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R u124 Z3088 124)⟩,⟨⟨(R Z377 u16 16),(R (R Z5579 u62 62) u126 126),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1380,Z6740,Z1380,Z1380⟩,⟨Z2467,Z7663,Z2467,Z2467⟩,Z3378⟩,⟨⟨Z536,Z6030,Z536,Z536⟩,⟨(R u29 Z1567 29),(R Z6864 u44 44),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2650 u20 20) u60 60),(R Z7829 u44 44),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,Z3765⟩,⟨⟨(R (R Z905 u17 17) u20 20),(R (R Z6308 u16 16) u80 80),(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R Z1947 u37 37),Z7257,(R Z1947 u37 37),(R Z1947 u37 37)⟩,Z2858,Z4815⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21977 ok21977)
