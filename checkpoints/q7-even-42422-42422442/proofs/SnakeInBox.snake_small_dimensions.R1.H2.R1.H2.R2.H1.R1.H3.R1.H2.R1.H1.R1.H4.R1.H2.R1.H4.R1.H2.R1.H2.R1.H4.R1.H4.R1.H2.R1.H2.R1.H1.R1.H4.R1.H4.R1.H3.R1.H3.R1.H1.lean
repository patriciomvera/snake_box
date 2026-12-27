import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1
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
private def s33755 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2089087) (lf 936825694213242892) (lf 57349)) (node (lf 303139) (lf 116553870237726) (lf 303139) (lf 303139)) (node (lf 1564735) (lf 900812289282998302) (lf 1564735) (lf 1564735)) (node (lf 6510321693) (lf 1130484879860072462) (lf 6510321693) (lf 6510321693))) (node (node (lf 13356032135) (lf 3391789) (lf 9002758786880050085908) (lf 13356032135)) (node (lf 12416524425) (lf 864791188510081078) (lf 12416524425) (lf 12416524425)) (node (lf 57729259987013) (lf 1008923970718318622) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990819) (lf 101165472350264) (lf 1990819) (lf 1990819))) (node (node (lf 663561) (lf 3424599) (lf 8560181053094384680996) (lf 663561)) (node (lf 31339638579237) (lf 774702701744472088) (lf 31339638579237) (lf 31339638579237)) (node (lf 8707800064226900869260) (lf 9371756733043346669614) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726059) (lf 6051162634893771505672) (lf 15906726059) (lf 15906726059))) (node (node (lf 48929945346069) (lf 83567380250648) (lf 1062950675720011832) (lf 48929945346069)) (node (lf 31339772715033) (lf 783712100156686364) (lf 31339772715033) (lf 31339772715033)) (node (lf 48934106587159) (lf 9371864829330008408128) (lf 48934106587159) (lf 48934106587159)) (node (lf 16980549861) (lf 8560172030501967134728) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1597575) (lf 3162371) (lf 6789140487533087719438) (lf 1597575)) (node (lf 6641602578041397330052) (lf 900827139132686376) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114325167) (lf 1135001672419213342) (lf 17114325167) (lf 17114325167)) (node (lf 16980353181) (lf 1130485979774369812) (lf 16980353181) (lf 16980353181))) (node (node (lf 900812293645844612) (lf 3424567) (lf 891794098670321684) (lf 900812293645844612)) (node (lf 11068532865973856059428) (lf 1008911876090232867) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57729796874249) (lf 7896026211044618059816) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443613413) (lf 1130533261996294212) (lf 16443613413) (lf 16443613413))) (node (node (lf 83418980840616371656237074) (lf 3408225) (lf 9003056033251550101540) (lf 83418980840616371656237074)) (node (lf 103916265447589) (lf 7527028270378879615000) (lf 103916265447589) (lf 103916265447589)) (node (lf 1712209) (lf 8265105211006091182126) (lf 1712209) (lf 1712209)) (node (lf 15906676909) (lf 7674485120582419595272) (lf 15906676909) (lf 15906676909))) (node (node (lf 48932092846089) (lf 963853888912908312) (lf 936857580050448454) (lf 48932092846089)) (node (lf 12416622761) (lf 9371702679952213475356) (lf 12416622761) (lf 12416622761)) (node (lf 135804116066455) (lf 9371954905720602493000) (lf 135804116066455) (lf 135804116066455)) (node (lf 13798700558169410289718) (lf 1062924286098604040) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 4630683653) (lf 3375377) (lf 828740402667782158) (lf 4630683653)) (node (lf 8486322024707362447522) (lf 900814488306475052) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1613893) (lf 963869282075574302) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 1130512368188047382) (lf 1843297) (lf 1843297))) (node (node (lf 5167620109) (lf 3195205) (lf 7305793441184017317910) (lf 5167620109)) (node (lf 25841409253391) (lf 963882476215304259) (lf 25841409253391) (lf 25841409253391)) (node (lf 1044945627757707400) (lf 9371900844932887904296) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7986798631) (lf 138002668650576) (lf 7986798631) (lf 7986798631))) (node (node (lf 6641530511650192507012) (lf 3162479) (lf 891803994274971686) (lf 6641530511650192507012)) (node (lf 65424767508503) (lf 9297942723055982067736) (lf 65424767508503) (lf 65424767508503)) (node (lf 1728595) (lf 8265060178308352278580) (lf 1728595) (lf 1728595)) (node (lf 17114718439) (lf 9002677715489687502856) (lf 17114718439) (lf 17114718439))) (node (node (lf 1269899) (lf 864780749122306076) (lf 1098992666878574672) (lf 1269899)) (node (lf 1564861) (lf 8264925057125391384604) (lf 1564861) (lf 1564861)) (node (lf 103971162662587912732344344) (lf 747672307484549128) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16577896681) (lf 639588118806249484) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 4764803079) (lf 3440927) (lf 1044913185855569934) (lf 4764803079)) (node (lf 11342766245) (lf 1135002771931029550) (lf 11342766245) (lf 11342766245)) (node (lf 8412670170696942895236) (lf 1144019866924613662) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 942183) (lf 828753599156125734) (lf 942183) (lf 942183))) (node (node (lf 3154370575) (lf 3457357) (lf 8560036937906308562980) (lf 3154370575)) (node (lf 1581231) (lf 1135030264486920288) (lf 1581231) (lf 1581231)) (node (lf 100344827939109294114947140) (lf 7896071249239915102252) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13282128667113555558440) (lf 1130533264412213352) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 84023517546408279848181766) (lf 3375485) (lf 9076680890955053170744) (lf 84023517546408279848181766)) (node (lf 135802102669479) (lf 7896107267041817853976) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726248130400632900) (lf 8265096208204882935862) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986913395) (lf 9002749773083725561864) (lf 7986913395) (lf 7986913395))) (node (node (lf 4362330141) (lf 107213926793246) (lf 4362330141) (lf 4362330141)) (node (lf 8389140541) (lf 8265042150715703230492) (lf 8389140541) (lf 8389140541)) (node (lf 1810643) (lf 1130481581190922252) (lf 1810643) (lf 1810643)) (node (lf 2056435) (lf 747674509863337996) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 548871) (lf 115457138711704186634616894) (lf 936825696897597452) (lf 548871)) (node (lf 1351843) (lf 123156241842206) (lf 1351843) (lf 1351843)) (node (lf 8523358271) (lf 1008898681950502942) (lf 8523358271) (lf 8523358271)) (node (lf 8389369933) (lf 828747553117241358) (lf 8389369933) (lf 8389369933))) (node (node (lf 2751668233) (lf 3522861) (lf 828743701202665492) (lf 2751668233)) (node (lf 3154485291) (lf 1008906383028650038) (lf 3154485291) (lf 3154485291)) (node (lf 44535120453641) (lf 1144037459110920222) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852597349) (lf 1130534360702631992) (lf 7852597349) (lf 7852597349))) (node (node (lf 82814444134824463330082835) (lf 3211609) (lf 936838888352776228) (lf 82814444134824463330082835)) (node (lf 64324987412501) (lf 864774695634059288) (lf 64324987412501) (lf 64324987412501)) (node (lf 7449747527) (lf 7527136368864564609070) (lf 7449747527) (lf 7449747527)) (node (lf 1941613) (lf 7305541231908302716936) (lf 1941613) (lf 1941613))) (node (node (lf 31337759301641) (lf 783715955561054232) (lf 891820484265033796) (lf 31337759301641)) (node (lf 11511056563710617518104) (lf 900805692213149724) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 65426915254295) (lf 9371900858127027437632) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443547829) (lf 7674737322161552801800) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1335443) (lf 3285391) (lf 8560027918612425900046) (lf 1335443)) (node (lf 8412526040113556504708) (lf 963862685005709347) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8657575993) (lf 864786790262095902) (lf 8657575993) (lf 8657575993)) (node (lf 8523620447) (lf 1130512368053829652) (lf 8523620447) (lf 8523620447))) (node (node (lf 1138699) (lf 3277113) (lf 9076861015148939018260) (lf 1138699)) (node (lf 11611234469) (lf 1135012670153392192) (lf 11611234469) (lf 11611234469)) (node (lf 128106595147973) (lf 8265006128515753967656) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547813) (lf 107760730013723) (lf 16443547813) (lf 16443547813))) (node (node (lf 99516071190675) (lf 3162467) (lf 7305739406784581795878) (lf 99516071190675)) (node (lf 134702322458773) (lf 7379472332187444281368) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510223433) (lf 9372080992216517935150) (lf 6510223433) (lf 6510223433)) (node (lf 139104127590605) (lf 8781289765007005958152) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 101715094446217) (lf 1134990677303123992) (lf 1098987168514900038) (lf 101715094446217)) (node (lf 12953526425) (lf 7379472334386467536924) (lf 12953526425) (lf 12953526425)) (node (lf 1108003719927611542) (lf 9372081008709192351820) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17114783975) (lf 9076842994153359736840) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 11074084997) (lf 3522833) (lf 7305793436785970806798) (lf 11074084997)) (node (lf 1384489) (lf 1008900880973979692) (lf 1384489) (lf 1384489)) (node (lf 97926681115943860034904130) (lf 864791188308672542) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 8657838161) (lf 1130533258909286422) (lf 8657838161) (lf 8657838161))) (node (node (lf 112710479093899) (lf 3342661) (lf 891795195497594902) (lf 112710479093899)) (node (lf 11142328850567594852366) (lf 963886874261880899) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 630859) (lf 9371954888128416448552) (lf 630859) (lf 630859)) (node (lf 15638257863) (lf 1130537660848177232) (lf 15638257863) (lf 15638257863))) (node (node (lf 7822230220957683957892) (lf 3195253) (lf 1044926379995103270) (lf 7822230220957683957892)) (node (lf 65424633159703) (lf 7084369463003828371480) (lf 65424633159703) (lf 65424633159703)) (node (lf 16309199059) (lf 9298167918430513791028) (lf 16309199059) (lf 16309199059)) (node (lf 140203773452463) (lf 7305586267904576503816) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 6241361941) (lf 954852741669879836) (lf 127551939608664) (lf 6241361941)) (node (lf 1564851) (lf 7379517370382741323804) (lf 1564851) (lf 1564851)) (node (lf 12691792317210304249880) (lf 1130511267736879112) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 16510779624) (lf 7231790286609372577804) (lf 16510779624) (lf 16510779624)))) (node (node (node (lf 2617434119) (lf 3178789) (lf 8781695092272004923406) (lf 2617434119)) (node (lf 12416524455) (lf 900818892459933748) (lf 12416524455) (lf 12416524455)) (node (lf 98531217821732469624815622) (lf 1008916274136809502) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925349) (lf 1130517866820010022) (lf 1925349) (lf 1925349))) (node (node (lf 11678113930) (lf 3408207) (lf 7305739405685070168100) (lf 11678113930)) (node (lf 105564794618024) (lf 6198808653873847435288) (lf 105564794618024) (lf 105564794618024)) (node (lf 100344827939107644646129676) (lf 8265042159511796252716) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1908967) (lf 138004279591016) (lf 1908967) (lf 1908967))) (node (node (lf 118207768879239) (lf 3473789) (lf 8560181064089500958776) (lf 118207768879239)) (node (lf 135801968320663) (lf 9298077831044803428376) (lf 135801968320663) (lf 135801968320663)) (node (lf 102762974726246480931749908) (lf 9371954895824997842998) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577880275) (lf 7674593206973476683784) (lf 16577880275) (lf 16577880275))) (node (node (lf 6509813785) (lf 98960543219742) (lf 6509813785) (lf 6509813785)) (node (lf 8389107757) (lf 8265060165114212745244) (lf 8389107757) (lf 8389107757)) (node (lf 1827027) (lf 1130494775330652172) (lf 1827027) (lf 1827027)) (node (lf 68727329366077) (lf 8560117989505461846028) (lf 68727329366077) (lf 68727329366077))))) (node (node (node (node (lf 1106053) (lf 1148555360443678910) (lf 1062926486464200716) (lf 1106053)) (node (lf 1351717) (lf 138551552344094) (lf 1351717) (lf 1351717)) (node (lf 4228243487) (lf 810742494416699422) (lf 4228243487) (lf 4228243487)) (node (lf 15101305037) (lf 1130512367651176462) (lf 15101305037) (lf 15101305037))) (node (node (lf 79791760605869319544422404) (lf 3506479) (lf 7305793440084505690132) (lf 79791760605869319544422404)) (node (lf 11745452171) (lf 900825489529700416) (lf 11745452171) (lf 11745452171)) (node (lf 48933703852101) (lf 8264916056523206393896) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315693637) (lf 1130512371275055172) (lf 7315693637) (lf 7315693637))) (node (node (lf 1220629) (lf 3359067) (lf 9002947946860493013028) (lf 1220629)) (node (lf 64324987297813) (lf 963853888912605208) (lf 64324987297813) (lf 64324987297813)) (node (lf 7449862215) (lf 9298023799943902789678) (lf 7449862215) (lf 7449862215)) (node (lf 13429720636300764741676) (lf 8781280757807751200776) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 3825410069) (lf 819738699561877528) (lf 8560226106682844512324) (lf 3825410069)) (node (lf 101717107974297) (lf 1008892084880654364) (lf 101717107974297) (lf 101717107974297)) (node (lf 103367511432038939215151174) (lf 9298167925027583557696) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104664330421) (lf 9076689871766028861448) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 872488965) (lf 3482023) (lf 738668412804562958) (lf 872488965)) (node (lf 88859811120685952419553314) (lf 1008898686447255592) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 565315) (lf 963865983540641822) (lf 565315) (lf 565315)) (node (lf 6376054815) (lf 1130533258775068692) (lf 6376054815) (lf 6376054815))) (node (node (lf 9597722763) (lf 3473723) (lf 738672808166719510) (lf 9597722763)) (node (lf 11611185293) (lf 918844288233209928) (lf 11611185293) (lf 11611185293)) (node (lf 128106595147913) (lf 8265042157312772997160) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449944167) (lf 138001997561926) (lf 7449944167) (lf 7449944167))) (node (node (lf 86321931657349) (lf 3178857) (lf 8707691956389057855526) (lf 86321931657349)) (node (lf 9002839869819446395028) (lf 9371720692151699734552) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5436448841) (lf 7379562419573154644020) (lf 5436448841) (lf 5436448841)) (node (lf 1957999) (lf 5534689829625983565832) (lf 1957999) (lf 1957999))) (node (node (lf 828746454143238280) (lf 107212852936732) (lf 9076843028238220197958) (lf 828746454143238280)) (node (lf 499755) (lf 8264916049926136627228) (lf 499755) (lf 499755)) (node (lf 48934106603545) (lf 9372081019704308629600) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577781943) (lf 1098953084459974664) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13221601413) (lf 3277077) (lf 891790797451083790) (lf 13221601413)) (node (lf 31338833174537) (lf 864786796906020910) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681115943859833552900) (lf 1135007169977434142) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15101313244) (lf 747687700647411739) (lf 15101313244) (lf 15101313244))) (node (node (lf 774704907278172292) (lf 3293511) (lf 1044917583902081046) (lf 774704907278172292)) (node (lf 11745419407) (lf 1135023665269669972) (lf 11745419407) (lf 11745419407)) (node (lf 1053954476615417994) (lf 7084360466799689891884) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040911015) (lf 127553751547992) (lf 16040911015) (lf 16040911015))) (node (node (lf 47830836387863) (lf 3211639) (lf 8707908129171172032550) (lf 47830836387863)) (node (lf 93696104703966975552176150) (lf 8264961083723387158552) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8929188018558074372242) (lf 7527136373262611120182) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16040927441) (lf 9076473698983914684424) (lf 16040927441) (lf 16040927441))) (node (node (lf 990878240020267148) (lf 1008892084880957468) (lf 9076861061328427384936) (lf 990878240020267148)) (node (lf 2056371) (lf 7379562406379015110684) (lf 2056371) (lf 2056371)) (node (lf 778323) (lf 137997836812296) (lf 778323) (lf 778323)) (node (lf 16510681272) (lf 6789140486433576091660) (lf 16510681272) (lf 16510681272)))) (node (node (node (lf 10134560903) (lf 3162407) (lf 1107963582249615374) (lf 10134560903)) (node (lf 128105521160359) (lf 963869287243235380) (lf 128105521160359) (lf 128105521160359)) (node (lf 1035945575462789314) (lf 963882476215304222) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1925351) (lf 1130534359494672422) (lf 1925351) (lf 1925351))) (node (node (lf 122893) (lf 3539279) (lf 8707691955289546227748) (lf 122893)) (node (lf 7717953587) (lf 7379400274593406222360) (lf 7717953587) (lf 7717953587)) (node (lf 130306155323589) (lf 9298122878036193493036) (lf 130306155323589) (lf 130306155323589)) (node (lf 1908965) (lf 1108015261108060268) (lf 1908965) (lf 1908965))) (node (node (lf 963870386017198226) (lf 3408255) (lf 8560226100085774745656) (lf 963870386017198226)) (node (lf 9076626847213796245654) (lf 8265105198911463276568) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704470204565) (lf 7896107289032050409536) (lf 134704470204565) (lf 134704470204565)) (node (lf 13724936101522781667380) (lf 747672313524437000) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 237593) (lf 105564055535646) (lf 237593) (lf 237593)) (node (lf 12953559197) (lf 9298122869240100470812) (lf 12953559197) (lf 12953559197)) (node (lf 1728715) (lf 1130517865075179532) (lf 1728715) (lf 1728715)) (node (lf 114852565098911132447113276) (lf 882782498684698636) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1597573) (lf 70927023841377) (lf 7305586271203111387150) (lf 1597573)) (node (lf 99517413531813) (lf 819747502097350696) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575599) (lf 918828887084204062) (lf 12953575599) (lf 12953575599)) (node (lf 16980353237) (lf 1071941932995690510) (lf 16980353237) (lf 16980353237))) (node (node (lf 110511187370117) (lf 3424565) (lf 7674737328758622568468) (lf 110511187370117)) (node (lf 59926403964965) (lf 918839882200670272) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933166948361) (lf 7822230227550390878248) (lf 48933166948361) (lf 48933166948361)) (node (lf 6778560549) (lf 107760394633284) (lf 6778560549) (lf 6778560549))) (node (node (lf 46732801155093) (lf 3490139) (lf 1071946878650351652) (lf 46732801155093)) (node (lf 93091568025196665124454420) (lf 6641584554839210524696) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12322920481182422974478) (lf 8265060175009817395246) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 139104127639725) (lf 6051171642093026263048) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 48932092846101) (lf 918823944382414872) (lf 107760730177604) (lf 48932092846101)) (node (lf 12416639145) (lf 7084306414808068325404) (lf 12416639145) (lf 12416639145)) (node (lf 135804116164807) (lf 8265060189303468556360) (lf 135804116164807) (lf 135804116164807)) (node (lf 69826975162423) (lf 8707800026287440527368) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 1409392645) (lf 3211529) (lf 8560036925811680657422) (lf 1409392645)) (node (lf 127005875314855) (lf 1144006675268616232) (lf 127005875314855) (lf 127005875314855)) (node (lf 1614019) (lf 864790088797028382) (lf 1614019) (lf 1614019)) (node (lf 15101321431) (lf 1130494776001740822) (lf 15101321431) (lf 15101321431))) (node (node (lf 7453250302387237781643) (lf 3408193) (lf 8560036930209727168534) (lf 7453250302387237781643)) (node (lf 103915460010125) (lf 1135017068199903304) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107132035209) (lf 8265060171711282511912) (lf 128107132035209) (lf 128107132035209)) (node (lf 7986864231) (lf 1130537660177088582) (lf 7986864231) (lf 7986864231))) (node (node (lf 117110136316053) (lf 3342697) (lf 9002893904764476096550) (lf 117110136316053)) (node (lf 31339772796951) (lf 7527055291976643887128) (lf 31339772796951) (lf 31339772796951)) (node (lf 14027432137) (lf 8265006135112823734324) (lf 14027432137) (lf 14027432137)) (node (lf 8523735087) (lf 7674512142180183867400) (lf 8523735087) (lf 8523735087))) (node (node (lf 253979) (lf 783715955829489692) (lf 1044949469739286608) (lf 253979)) (node (lf 417835) (lf 7379481341585722294300) (lf 417835) (lf 417835)) (node (lf 53332287332425) (lf 1130480481410842632) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204310323383) (lf 6789041407241773760524) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 1105927) (lf 3326231) (lf 936826793724870670) (lf 1105927)) (node (lf 57728185999397) (lf 963865983540813870) (lf 57728185999397) (lf 57728185999397)) (node (lf 117111747289221) (lf 954868679756480542) (lf 117111747289221) (lf 117111747289221)) (node (lf 843877) (lf 936838887815544859) (lf 843877) (lf 843877))) (node (node (lf 918828892453707908) (lf 3457353) (lf 6789149506826970382372) (lf 918828892453707908)) (node (lf 8781505959233624260750) (lf 1008923977362178134) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535388872717) (lf 9297978762848117375020) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076870068535266164902) (lf 134148203937819) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 47832447049751) (lf 3342711) (lf 7305793459875714990136) (lf 47832447049751)) (node (lf 101717107957911) (lf 8265006119719660945432) (lf 101717107957911) (lf 101717107957911)) (node (lf 48933972254741) (lf 7896107283534492270646) (lf 48933972254741) (lf 48933972254741)) (node (lf 1941737) (lf 7305649318299359805448) (lf 1941737) (lf 1941737))) (node (node (lf 2080563215) (lf 92369915805726) (lf 2080563215) (lf 2080563215)) (node (lf 9224227824150015983770) (lf 8265006121918684200988) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 679963) (lf 1130534357481406472) (lf 679963) (lf 679963)) (node (lf 1040507) (lf 9076536751577721241612) (lf 1040507) (lf 1040507)))) (node (node (node (lf 11208351879) (lf 3326247) (lf 7674584206371291693076) (lf 11208351879)) (node (lf 15637749925) (lf 1008913530995081268) (lf 15637749925) (lf 15637749925)) (node (lf 1035945575395639430) (lf 963886874261880862) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990891) (lf 882806690289319992) (lf 1990891) (lf 1990891))) (node (node (lf 663567) (lf 3473749) (lf 8560172045895129923620) (lf 663567)) (node (lf 12282388627) (lf 8264843990133075312664) (lf 12282388627) (lf 12282388627)) (node (lf 130306960629957) (lf 7527082325669036064814) (lf 130306960629957) (lf 130306960629957)) (node (lf 1908905) (lf 1130538762373087342) (lf 1908905) (lf 1908905))) (node (node (lf 1253401) (lf 3539327) (lf 101163660410936) (lf 1253401)) (node (lf 35737953558581) (lf 9371954879332323426328) (lf 35737953558581) (lf 35737953558581)) (node (lf 1098995421161226388) (lf 7822338327135587500096) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16443662549) (lf 828737106817253384) (lf 16443662549) (lf 16443662549))) (node (node (lf 532505) (lf 109955995164702) (lf 532505) (lf 532505)) (node (lf 16980091061) (lf 783718697226534942) (lf 16980091061) (lf 16980091061)) (node (lf 1810525) (lf 1130533258238197772) (lf 1810525) (lf 1810525)) (node (lf 1139548161054703804) (lf 891789697939456012) (lf 1139548161054703804) (lf 1139548161054703804)))))) (node (node (node (node (node (lf 155653) (lf 70927023792239) (lf 8560226075896518934540) (lf 155653)) (node (lf 319523) (lf 116561319460894) (lf 319523) (lf 319523)) (node (lf 4362592311) (lf 918826688060915742) (lf 4362592311) (lf 4362592311)) (node (lf 6241820749) (lf 1130485979371716622) (lf 6241820749) (lf 6241820749))) (node (node (lf 1122313) (lf 3440941) (lf 9076545763175022510100) (lf 1122313)) (node (lf 15637749897) (lf 918834384642531382) (lf 15637749897) (lf 15637749897)) (node (lf 40136939708425) (lf 1135024762163740702) (lf 40136939708425) (lf 40136939708425)) (node (lf 8929278100447367282850) (lf 138001058037816) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1225023080049508360) (lf 3473751) (lf 9002902910864219226148) (lf 1225023080049508360)) (node (lf 64325255864371) (lf 783709901133430808) (lf 64325255864371) (lf 64325255864371)) (node (lf 8707854109071898132620) (lf 8264961095818015064110) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943819) (lf 6124949611188743929864) (lf 16040943819) (lf 16040943819))) (node (node (lf 1677910025) (lf 107212584501272) (lf 1071957874974769208) (lf 1677910025)) (node (lf 35737953542185) (lf 810733698323562524) (lf 35737953542185) (lf 35737953542185)) (node (lf 52232775720983) (lf 7896161332227578953792) (lf 52232775720983) (lf 52232775720983)) (node (lf 16980549845) (lf 9002893888271801679880) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1204363) (lf 3187075) (lf 7305649321597894688782) (lf 1204363)) (node (lf 8412526040113757855906) (lf 918841537642201128) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1144019871287656622) (lf 1144008871808172062) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1826911) (lf 1130494775867523092) (lf 1826911) (lf 1826911))) (node (node (lf 7379454317793297612932) (lf 3506487) (lf 1044916484390453268) (lf 7379454317793297612932)) (node (lf 11068532857727317475340) (lf 1008911880586788928) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 57730333745161) (lf 8264961092519480180776) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906676933) (lf 1130534361507938372) (lf 15906676933) (lf 15906676933))) (node (node (lf 83418980840614172431630340) (lf 3473761) (lf 1044925282094219300) (lf 83418980840614172431630340)) (node (lf 101716973625493) (lf 7895963151853741735960) (lf 101716973625493) (lf 101716973625493)) (node (lf 5436448841) (lf 9298122879135705120814) (lf 5436448841) (lf 5436448841)) (node (lf 16980484301) (lf 639585919782993928) (lf 16980484301) (lf 16980484301))) (node (node (lf 84122774184073) (lf 1008889885857701912) (lf 8560226107782356140102) (lf 84122774184073)) (node (lf 12416622745) (lf 6420241642551826022428) (lf 12416622745) (lf 12416622745)) (node (lf 1108007568553951430) (lf 9372081006510169096264) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17114783987) (lf 1107960283043397640) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 4630814725) (lf 3408145) (lf 8560117990604973473806) (lf 4630814725)) (node (lf 8486285992611741450374) (lf 954857684640227372) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 46734412161093) (lf 1008905279020367902) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510338137) (lf 1130517865746268182) (lf 6510338137) (lf 6510338137))) (node (node (lf 5167751181) (lf 3227973) (lf 882787996242837526) (lf 5167751181)) (node (lf 61026049810471) (lf 1008918473160097859) (lf 61026049810471) (lf 61026049810471)) (node (lf 1044949476249747592) (lf 8265105207707556298792) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 6912794663) (lf 1130531063778312272) (lf 6912794663) (lf 6912794663))) (node (node (lf 7822122132367603810436) (lf 3285391) (lf 936839987864404006) (lf 7822122132367603810436)) (node (lf 30239992635415) (lf 9371729699350954491928) (lf 30239992635415) (lf 30239992635415)) (node (lf 5839167571) (lf 8265096207105371308084) (lf 5839167571) (lf 5839167571)) (node (lf 16040911023) (lf 666607520231620616) (lf 16040911023) (lf 16040911023))) (node (node (lf 1286173) (lf 864776894858919964) (lf 1062977062656868440) (lf 1286173)) (node (lf 1548467) (lf 7822230220953321111580) (lf 1548467) (lf 1548467)) (node (lf 12691792317210438565912) (lf 1130494775062216712) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 16577896633) (lf 8559928838321111941132) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 1543626759) (lf 3473695) (lf 1071934784022446094) (lf 1543626759)) (node (lf 101716168335525) (lf 819754099167117364) (lf 101716168335525) (lf 101716168335525)) (node (lf 8412670172895966150788) (lf 918844280247222302) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 942147) (lf 1130504672680280102) (lf 942147) (lf 942147))) (node (node (lf 95667109314694) (lf 3490125) (lf 8707610890496253411364) (lf 95667109314694)) (node (lf 1417385) (lf 1144037459110920259) (lf 1417385) (lf 1417385)) (node (lf 100344237589254090412032012) (lf 8265006130714777223212) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13282128667113555558440) (lf 1130534363923857512) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 100615582834835) (lf 3391869) (lf 882806690624864312) (lf 100615582834835)) (node (lf 135802102669463) (lf 8265042148516679974936) (lf 135802102669463) (lf 135802102669463)) (node (lf 102762089264516544363790356) (lf 8265105215404137693238) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 111830139851395719213236274) (lf 738665114269679624) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 6509813789) (lf 95668450738206) (lf 6509813789) (lf 6509813789)) (node (lf 4094074925) (lf 9371846795140289593372) (lf 4094074925) (lf 4094074925)) (node (lf 1810635) (lf 1130484879725854732) (lf 1810635) (lf 1810635)) (node (lf 2056427) (lf 7231952416195958210572) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 286739) (lf 115457138711704186097745982) (lf 1044912086343942156) (lf 286739)) (node (lf 1368227) (lf 123151745310750) (lf 1368227) (lf 1368227)) (node (lf 4228309039) (lf 1134999473395925022) (lf 4228309039) (lf 4228309039)) (node (lf 6241755165) (lf 828740405016592398) (lf 6241755165) (lf 6241755165))) (node (node (lf 4899151881) (lf 3359023) (lf 8560117993903508357140) (lf 4899151881)) (node (lf 11745468587) (lf 1008906378532118582) (lf 11745468587) (lf 11745468587)) (node (lf 57730333745223) (lf 1144052852273938462) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047258181) (lf 1130537659237564472) (lf 7047258181) (lf 7047258181))) (node (node (lf 10134659219) (lf 3277145) (lf 8560226089090658467876) (lf 10134659219)) (node (lf 31339638464533) (lf 900803493189894168) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436399631) (lf 7822284274044454305838) (lf 5436399631) (lf 5436399631)) (node (lf 68726792233005) (lf 7674476113383164837896) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 48929945346057) (lf 810737553325326360) (lf 8560181070686570725444) (lf 48929945346057)) (node (lf 11511056563710483300376) (lf 918820090991067164) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 47834326425623) (lf 8265105220901695832128) (lf 47834326425623) (lf 47834326425623)) (node (lf 16443416757) (lf 891787498916200456) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1597587) (lf 3293443) (lf 8781388847497343172622) (lf 1597587)) (node (lf 1368103) (lf 963862690173468712) (lf 1368103) (lf 1368103)) (node (lf 11806492703664705601592) (lf 900815587817930782) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6510338079) (lf 1130517865612050452) (lf 6510338079) (lf 6510338079))) (node (node (lf 1006739467) (lf 3359035) (lf 6789140491931134230550) (lf 1006739467)) (node (lf 95119232770189) (lf 1135012667535679552) (lf 95119232770189) (lf 95119232770189)) (node (lf 110514274869385) (lf 7527172394363048755240) (lf 110514274869385) (lf 110514274869385)) (node (lf 15369543845) (lf 138001863671876) (lf 15369543845) (lf 15369543845))) (node (node (lf 117108257235091) (lf 3195235) (lf 7674674288259443916838) (lf 117108257235091)) (node (lf 6936804533563976614036) (lf 7895981166252251250712) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 663625) (lf 7084369478396991160372) (lf 663625) (lf 663625)) (node (lf 139104127590573) (lf 9002650693891923230728) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 828746454143238280) (lf 1143997876692082712) (lf 108860241805382) (lf 828746454143238280)) (node (lf 12416524441) (lf 7527046286976412385308) (lf 12416524441) (lf 12416524441)) (node (lf 1108007568553853078) (lf 9372081013107238862932) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17114783959) (lf 1044909888931430408) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 13221568645) (lf 3522835) (lf 882783598196326414) (lf 13221568645)) (node (lf 31338833174565) (lf 1008913530458210348) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926090784102505085681668) (lf 900819985864507422) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 106390194929471084095537232) (lf 1130534358420930582) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 95118293049477) (lf 3162439) (lf 8560181045397803286550) (lf 95118293049477)) (node (lf 11142328850567594819598) (lf 963886881576763476) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7181279307) (lf 9372080988917983051816) (lf 7181279307) (lf 7181279307)) (node (lf 15638257831) (lf 1130538760359821392) (lf 15638257831) (lf 15638257831))) (node (node (lf 7822230220957885309060) (lf 3277173) (lf 1062940778773020710) (lf 7822230220957885309060)) (node (lf 93694038668630720082395158) (lf 7379517368183718068248) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14295916691) (lf 9371954894725486215220) (lf 14295916691) (lf 14295916691)) (node (lf 1144045712696983726) (lf 675614716802023432) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 85837127663780156267462668) (lf 954848888547205148) (lf 1108015258624950360) (lf 85837127663780156267462668)) (node (lf 1564843) (lf 7527091322972686172188) (lf 1564843) (lf 1564843)) (node (lf 761939) (lf 1130512367248523272) (lf 761939) (lf 761939)) (node (lf 135256306679992) (lf 8559955859918876213260) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 4764917767) (lf 3195173) (lf 8781713106670514438158) (lf 4764917767)) (node (lf 11342766217) (lf 918833290969448500) (lf 11342766217) (lf 11342766217)) (node (lf 127008023060679) (lf 1135017065582231582) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990885) (lf 137999850078246) (lf 1990885) (lf 1990885))) (node (node (lf 11678113926) (lf 3440975) (lf 7674674287159932289060) (lf 11678113926)) (node (lf 1466419) (lf 6346382606463792283672) (lf 1466419) (lf 1466419)) (node (lf 100344827939109294114897932) (lf 7896125292435443646508) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638257865) (lf 1130534364192292972) (lf 15638257865) (lf 15638257865))) (node (node (lf 118209782161559) (lf 3506557) (lf 9002902921859335503928) (lf 118209782161559)) (node (lf 7010591510958326464662) (lf 9371864807339775852568) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974726248130400518164) (lf 9372080996614564446262) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9224480056519836713138) (lf 747672310840082440) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 532511) (lf 107214463729694) (lf 532511) (lf 532511)) (node (lf 8389107741) (lf 9371864809538799108124) (lf 8389107741) (lf 8389107741)) (node (lf 1827019) (lf 1130504670935449612) (lf 1827019) (lf 1827019)) (node (lf 114852675792889672658419772) (lf 828739305840508940) (lf 114852675792889672658419772) (lf 114852675792889672658419772))))) (node (node (node (node (lf 1138821) (lf 1148555360443547838) (lf 6789068429939049660430) (lf 1138821)) (node (lf 29140078370853) (lf 139648916504606) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341871) (lf 819749693805658142) (lf 8523341871) (lf 8523341871)) (node (lf 16980386013) (lf 1130517865209397262) (lf 16980386013) (lf 16980386013))) (node (node (lf 92919001325703) (lf 3522863) (lf 7674728321559367811092) (lf 92919001325703)) (node (lf 15772016811) (lf 900825483422752832) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874309) (lf 8264925063722461151272) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693605) (lf 1130517868833275972) (lf 7315693605) (lf 7315693605))) (node (node (lf 46732801122323) (lf 3391835) (lf 9076734923155465437220) (lf 46732801122323)) (node (lf 93089501971846011145191444) (lf 1008889885857398808) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7449665551) (lf 9371810776238875213870) (lf 7449665551) (lf 7449665551)) (node (lf 16980484331) (lf 9002641686692668473352) (lf 16980484331) (lf 16980484331))) (node (node (lf 5972893717) (lf 864780748853870616) (lf 936856483223175236) (lf 5972893717)) (node (lf 12416639157) (lf 1134992876326076444) (lf 12416639157) (lf 12416639157)) (node (lf 103366625961301253300994070) (lf 9371954901322555981888) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9298262528114529304756) (lf 891787501600555016) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 1409359877) (lf 3514795) (lf 6789149494732342476814) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 1008898681950724136) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 581699) (lf 1008901980485435422) (lf 581699) (lf 581699)) (node (lf 1040479) (lf 1130534358286712852) (lf 1040479) (lf 1040479))) (node (node (lf 11476770955) (lf 3506491) (lf 8560027923010472411158) (lf 11476770955)) (node (lf 15906218149) (lf 954873083104755784) (lf 15906218149) (lf 15906218149)) (node (lf 128107132035269) (lf 9298059825442386935848) (lf 128107132035269) (lf 128107132035269)) (node (lf 7986815079) (lf 1130531063107223622) (lf 7986815079) (lf 7986815079))) (node (node (lf 99516339658901) (lf 3211625) (lf 828753599491670054) (lf 99516339658901)) (node (lf 9002857885867424645268) (lf 6715398552731947221016) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510223437) (lf 7527136372163099492404) (lf 6510223437) (lf 6510223437)) (node (lf 8523735147) (lf 6789068426640514777096) (lf 8523735147) (lf 8523735147))) (node (node (lf 101165338640520) (lf 756694358065217564) (lf 1044943973791891526) (lf 101165338640520)) (node (lf 499739) (lf 9297933718055750565916) (lf 499739) (lf 499739)) (node (lf 53332287348809) (lf 137997836312584) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577650871) (lf 5460875833932270125068) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 11074183301) (lf 3293461) (lf 8560181040999756775438) (lf 11074183301)) (node (lf 57728185999399) (lf 864786790463569966) (lf 57728185999399) (lf 57728185999399)) (node (lf 117111747322053) (lf 1144014369366392862) (lf 117111747322053) (lf 117111747322053)) (node (lf 123709958095056) (lf 747687706351681572) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 918820095354028164) (lf 3342663) (lf 82471962738710) (lf 918820095354028164)) (node (lf 16040452263) (lf 1135023662652096579) (lf 16040452263) (lf 16040452263)) (node (lf 1679437) (lf 8264952087519248678956) (lf 1679437) (lf 1679437)) (node (lf 16577781959) (lf 138004279394392) (lf 16577781959) (lf 16577781959))) (node (node (lf 47832447000599) (lf 3252619) (lf 9003056034351061729318) (lf 47832447000599)) (node (lf 93696104730989123407757334) (lf 7379562404179991855128) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1744981) (lf 7822284278442500816950) (lf 1744981) (lf 1744981)) (node (lf 1958121) (lf 675614719486377992) (lf 1958121) (lf 1958121))) (node (node (lf 990895282651873428) (lf 1008913529384468508) (lf 9076870070726705397868) (lf 990895282651873428)) (node (lf 1400987) (lf 7527136358968959959068) (lf 1400987) (lf 1400987)) (node (lf 778315) (lf 1044920334828765192) (lf 778315) (lf 778315)) (node (lf 16376463544) (lf 7674584201973245181964) (lf 16376463544) (lf 16376463544)))) (node (node (node (lf 11208302727) (lf 3211559) (lf 675621313871790100) (lf 11208302727)) (node (lf 128104447402121) (lf 963869282075697204) (lf 128104447402121) (lf 128104447402121)) (node (lf 963880284776317062) (lf 1008918473160097822) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1990887) (lf 1130537658029604902) (lf 1990887) (lf 1990887))) (node (node (lf 5435940877) (lf 3375445) (lf 828752499980042276) (lf 5435940877)) (node (lf 12282405043) (lf 7526974227183351070744) (lf 12282405043) (lf 12282405043)) (node (lf 114912724033677) (lf 9298167914032467279916) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638241481) (lf 1108015258960576620) (lf 15638241481) (lf 15638241481))) (node (node (lf 7896026202252887867526) (lf 3441023) (lf 936849886153408568) (lf 7896026202252887867526)) (node (lf 9076653869361651826838) (lf 9298122867041077215256) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098999269653364932) (lf 8265042170506912530496) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 13724904574675183108148) (lf 7674674271766769500168) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 6509797401) (lf 105557613084702) (lf 6509797401) (lf 6509797401)) (node (lf 16980123837) (lf 9298167905236374257692) (lf 16980123837) (lf 16980123837)) (node (lf 2056403) (lf 85221547114508) (lf 2056403) (lf 2056403)) (node (lf 139104664527037) (lf 8560172032700990390284) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 1138823) (lf 70927023841345) (lf 675618015336906766) (lf 1138823)) (node (lf 99517145063557) (lf 819747495654899752) (lf 99517145063557) (lf 99517145063557)) (node (lf 17114341567) (lf 954857684640038942) (lf 17114341567) (lf 17114341567)) (node (lf 14832803997) (lf 1130534357884059662) (lf 14832803997) (lf 14832803997))) (node (node (lf 110512261243017) (lf 3473717) (lf 891794095985967124) (lf 110512261243017)) (node (lf 59926403964941) (lf 954868685058244672) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729259970569) (lf 8264952085320225423400) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443580645) (lf 138001863344196) (lf 16443580645) (lf 16443580645))) (node (node (lf 46732801187861) (lf 3539291) (lf 1107975676206186532) (lf 46732801187861)) (node (lf 101716973740197) (lf 6715371531134182948888) (lf 101716973740197) (lf 101716973740197)) (node (lf 12322920488879407054862) (lf 9298077843139431333934) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 130307900154029) (lf 6124958618387998687240) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3825410057) (lf 918817891968114712) (lf 9003056050843736145988) (lf 3825410057)) (node (lf 12416639129) (lf 7379454319987958022172) (lf 12416639129) (lf 12416639129)) (node (lf 118211661586583) (lf 9371864833728054919240) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826975031351) (lf 9076734907762302648328) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 2483134469) (lf 3260681) (lf 8781397854696597929998) (lf 2483134469)) (node (lf 100617059360903) (lf 810742495423397932) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630403) (lf 900818886352863262) (lf 1630403) (lf 1630403)) (node (lf 17114603743) (lf 1130504671606538262) (lf 17114603743) (lf 17114603743))) (node (node (lf 1155085) (lf 3522881) (lf 828744800714293270) (lf 1155085)) (node (lf 130303739076749) (lf 1135017065582231619) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044949476249747652) (lf 7896161319033439420456) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7449927751) (lf 1130538759688732742) (lf 7449927751) (lf 7449927751))) (node (node (lf 99516339626117) (lf 3195245) (lf 7674737338654227218470) (lf 99516339626117)) (node (lf 65424767508531) (lf 7822203197156533583896) (lf 65424767508531) (lf 65424767508531)) (node (lf 15101206733) (lf 9298023803242437673012) (lf 15101206733) (lf 15101206733)) (node (lf 13503584176538450182190) (lf 666607517547266056) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 221203) (lf 783712101566103580) (lf 114357799944272) (lf 221203)) (node (lf 417819) (lf 7527055294175667142684) (lf 417819) (lf 417819)) (node (lf 53332287332377) (lf 1130481580922486792) (lf 53332287332377) (lf 53332287332377)) (node (lf 140204310192311) (lf 7231763265011608305676) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1006706695) (lf 3391773) (lf 8560226076996030562318) (lf 1006706695)) (node (lf 57727112224777) (lf 1008901984982138926) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412670172896167502018) (lf 963875879145439262) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 942181) (lf 936838892849070116) (lf 942181) (lf 942181))) (node (node (lf 3154370575) (lf 3375437) (lf 7305658340891777351716) (lf 3154370575)) (node (lf 12953444525) (lf 1135024762163740739) (lf 12953444525) (lf 12953444525)) (node (lf 59928820162573) (lf 7379562415175108132908) (lf 59928820162573) (lf 59928820162573)) (node (lf 1908841) (lf 138005084799064) (lf 1908841) (lf 1908841))) (node (node (lf 84022336846697872777953286) (lf 3449251) (lf 7674728341350577111096) (lf 84022336846697872777953286)) (node (lf 105015777091751) (lf 9298023787849274884120) (lf 105015777091751) (lf 105015777091751)) (node (lf 64327403610133) (lf 8265042165009354391606) (lf 64327403610133) (lf 64327403610133)) (node (lf 1941713) (lf 7674584199774221926408) (lf 1941713) (lf 1941713))) (node (node (lf 86441664369572064459407374) (lf 107213658325022) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1548349) (lf 9298023790048298139676) (lf 1548349) (lf 1548349)) (node (lf 614427) (lf 1130537656016338952) (lf 614427) (lf 614427)) (node (lf 1007731) (lf 738667313292935180) (lf 1007731) (lf 1007731)))) (node (node (node (lf 13355835527) (lf 3408169) (lf 9002749779680795328532) (lf 13355835527)) (node (lf 101716168319113) (lf 1135006070465912884) (lf 101716168319113) (lf 101716168319113)) (node (lf 1646665) (lf 1008922871206674462) (lf 1646665) (lf 1646665)) (node (lf 1925315) (lf 1130511270958104632) (lf 1925315) (lf 1925315))) (node (node (lf 106505) (lf 3539285) (lf 9002893903664964468772) (lf 106505)) (node (lf 16308953267) (lf 9297861658262689251352) (lf 16308953267) (lf 16308953267)) (node (lf 130305886822541) (lf 7822230230848925761582) (lf 130305886822541) (lf 130305886822541)) (node (lf 15638012073) (lf 1130538762775740532) (lf 15638012073) (lf 15638012073))) (node (node (lf 1677910037) (lf 734172511369134104) (lf 8707908139066776682552) (lf 1677910037)) (node (lf 31339772813353) (lf 9372080980121890029592) (lf 31339772813353) (lf 31339772813353)) (node (lf 9003002017000365523092) (lf 7896125303430559924288) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662517) (lf 7305793433487435923464) (lf 16443662517) (lf 16443662517))) (node (node (lf 794649) (lf 109964249595934) (lf 794649) (lf 794649)) (node (lf 12684992669) (lf 810740295393411102) (lf 12684992669) (lf 12684992669)) (node (lf 6510321749) (lf 1130534357749841932) (lf 6510321749) (lf 6510321749)) (node (lf 1139548161054572732) (lf 8560181039900245147660) (lf 1139548161054572732) (lf 1139548161054572732)))))) (node (node (node (node (node (lf 286725) (lf 69826975227999) (lf 8781587004781436207116) (lf 286725)) (node (lf 352291) (lf 117658683621406) (lf 352291) (lf 352291)) (node (lf 4362592303) (lf 954855485616750622) (lf 4362592303) (lf 4362592303)) (node (lf 8389369941) (lf 738668412469018638) (lf 8389369941) (lf 8389369941))) (node (node (lf 2751537159) (lf 3457325) (lf 7231952420594004721684) (lf 2751537159)) (node (lf 128105521160329) (lf 954863182198366262) (lf 128105521160329) (lf 128105521160329)) (node (lf 48933703852103) (lf 1144031961552699422) (lf 48933703852103) (lf 48933703852103)) (node (lf 1876069) (lf 1130531062167699512) (lf 1876069) (lf 1876069))) (node (node (lf 1204243) (lf 3490135) (lf 9076689887159191650340) (lf 1204243)) (node (lf 29140480991253) (lf 810731499300306968) (lf 29140480991253) (lf 29140480991253)) (node (lf 8707854107422429315212) (lf 9297978763947629002798) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943787) (lf 6789032397843495747592) (lf 16040943787) (lf 16040943787))) (node (node (lf 3825410071) (lf 756694357796782104) (lf 1098979472739041336) (lf 3825410071)) (node (lf 11511056563710617616408) (lf 819740897712521244) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 65426915254343) (lf 8265096213702441074752) (lf 65426915254343) (lf 65426915254343)) (node (lf 16980549813) (lf 9076680864566774104072) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1335435) (lf 3195139) (lf 7674584203072756809742) (lf 1335435)) (node (lf 8412490009117514285188) (lf 954855490918711336) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1581121) (lf 810743593928343582) (lf 1581121) (lf 1581121)) (node (lf 6510338135) (lf 1130504671472320532) (lf 6510338135) (lf 6510338135))) (node (node (lf 900812294652502150) (lf 3178809) (lf 81372451110932) (lf 900812294652502150)) (node (lf 11068532865973856059404) (lf 1008911876090257472) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 99135164195684672269221896) (lf 7379562412976084877352) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906676901) (lf 1130537660042870852) (lf 15906676901) (lf 15906676901))) (node (node (lf 83418980840616371656237060) (lf 3490145) (lf 9076861023945032040484) (lf 83418980840616371656237060)) (node (lf 134702591025317) (lf 8264898033328603856920) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510223437) (lf 9298167915131978907694) (lf 6510223437) (lf 6510223437)) (node (lf 16980484269) (lf 8559928836122088685576) (lf 16980484269) (lf 16980484269))) (node (node (lf 101715094462613) (lf 1008913529116033048) (lf 936857582734803014) (lf 101715094462613)) (node (lf 106115288604825) (lf 6715389547731715719196) (lf 106115288604825) (lf 106115288604825)) (node (lf 999917328870719638) (lf 8265096220299510841420) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577880279) (lf 74775381344264) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 9463472261) (lf 3457297) (lf 8781478919489890746382) (lf 9463472261)) (node (lf 8486322021408760414342) (lf 963864884029186092) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 55531042086981) (lf 1135006070465789982) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510288977) (lf 137998776336406) (lf 6510288977) (lf 6510288977))) (node (node (lf 42334217805837) (lf 3260741) (lf 8560172038198548529174) (lf 42334217805837)) (node (lf 61026049777679) (lf 1135019264605519939) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044949476249731208) (lf 9371909852132142661672) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040927463) (lf 1130533262801600592) (lf 16040927463) (lf 16040927463))) (node (node (lf 7822230220957885309074) (lf 3482023) (lf 8560226090190170095654) (lf 7822230220957885309074)) (node (lf 65424633258007) (lf 7822230218754297856024) (lf 65424633258007) (lf 65424633258007)) (node (lf 7718232147) (lf 8265105214304626065460) (lf 7718232147) (lf 7718232147)) (node (lf 17114718383) (lf 6124994647185017716744) (lf 17114718383) (lf 17114718383))) (node (node (lf 1946329101) (lf 900805692213452828) (lf 1071984262045827160) (lf 1946329101)) (node (lf 1548459) (lf 8264952078723155656732) (lf 1548459) (lf 1548459)) (node (lf 12691760790363645214744) (lf 1130504670667014152) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16577798329) (lf 8707502790911056789516) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 2617368583) (lf 3490079) (lf 1107963581578280974) (lf 2617368583)) (node (lf 92919941079177) (lf 864790095440904244) (lf 92919941079177) (lf 92919941079177)) (node (lf 1630279) (lf 954873077803057182) (lf 1630279) (lf 1630279)) (node (lf 106994141370981130044981282) (lf 1130511269750145062) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9597698182) (lf 3539277) (lf 9002758795676143108132) (lf 9597698182)) (node (lf 1581229) (lf 1144052852273938499) (lf 1581229) (lf 1581229)) (node (lf 100344827885064449117683724) (lf 9298023798844391161900) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1621353597059530792) (lf 1130537662458789992) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 118207768879251) (lf 3416479) (lf 7674737348549831868472) (lf 118207768879251)) (node (lf 135801968418983) (lf 7896125281440327368728) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762974726248130400632852) (lf 9298122883533751631926) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577896691) (lf 6789149491433807593480) (lf 16577896691) (lf 16577896691))) (node (node (lf 253977) (lf 95662008287262) (lf 253977) (lf 253977)) (node (lf 8389107765) (lf 7822338307344378200092) (lf 8389107765) (lf 8389107765)) (node (lf 2056413) (lf 1130485979237498892) (lf 2056413) (lf 2056413)) (node (lf 2072701) (lf 7305739392490930634764) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 548883) (lf 115457101795695841518534718) (lf 8781695091172493295628) (lf 548883)) (node (lf 1400995) (lf 123158389325854) (lf 1400995) (lf 1400995)) (node (lf 4228309023) (lf 1144006672784883742) (lf 4228309023) (lf 4228309023)) (node (lf 8389369885) (lf 1130504671069667342) (lf 8389369885) (lf 8389369885))) (node (node (lf 4899282953) (lf 3408175) (lf 9076626827968315326484) (lf 4899282953)) (node (lf 11611234443) (lf 1008913531129298998) (lf 11611234443) (lf 11611234443)) (node (lf 48933166964745) (lf 7379472340983537303592) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047258149) (lf 1130538758749208632) (lf 7047258149) (lf 7047258149))) (node (node (lf 12013707411) (lf 3293529) (lf 8707800041680603316260) (lf 12013707411)) (node (lf 64325255864357) (lf 918817891967811608) (lf 64325255864357) (lf 64325255864357)) (node (lf 7449747471) (lf 7896071250339426730030) (lf 7449747471) (lf 7449747471)) (node (lf 13429788191944845590604) (lf 8559919828922833928200) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 48932092846103) (lf 810731500307120152) (lf 891820486949388356) (lf 48932092846103)) (node (lf 106115288719541) (lf 954848888546902044) (lf 106115288719541) (lf 106115288719541)) (node (lf 65426781003799) (lf 9298122889031309770816) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104664461525) (lf 8560181037701221892104) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 9002749776382260445198) (lf 7158066364012550996100)) (node (lf 30239724216359) (lf 963862685005930536) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953575609) (lf 918829986595848222) (lf 12953575609) (lf 12953575609)) (node (lf 778327) (lf 137998642118676) (lf 778327) (lf 778327))) (node (node (lf 2885804043) (lf 3391803) (lf 7305649325995941199894) (lf 2885804043)) (node (lf 130303739125901) (lf 1144019866924638272) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107132035271) (lf 7822320299542938452008) (lf 128107132035271) (lf 128107132035271)) (node (lf 9003074085041038983332) (lf 1130517868967493702) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 99516339626131) (lf 3228003) (lf 828753596807315494) (lf 99516339626131)) (node (lf 9002857885867424759972) (lf 8264916047727113371672) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 794705) (lf 8264961099116549947444) (lf 794705) (lf 794705)) (node (lf 139104127393965) (lf 9076437670186895654920) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 84122707067016) (lf 89620666892316) (lf 8707908146763358076998) (lf 84122707067016)) (node (lf 7084382990303170461848) (lf 7822194192156302082076) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 53332287348821) (lf 9298167937122211463254) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114783927) (lf 9076861008551869251592) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 10000375941) (lf 3178773) (lf 8560172033800502018062) (lf 10000375941)) (node (lf 22542605918217) (lf 1135001672419401772) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681079912863791333380) (lf 954863182198259742) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709958095056) (lf 1130537656955863062) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 112710479093893) (lf 3211591) (lf 891795198181949462) (lf 112710479093893)) (node (lf 11745452199) (lf 1008922871206674499) (lf 11745452199) (lf 11745452199)) (node (lf 15772262603) (lf 7084333445201925619756) (lf 15772262603) (lf 15772262603)) (node (lf 16577847527) (lf 114359612211280) (lf 16577847527) (lf 16577847527))) (node (node (lf 1237015) (lf 3309941) (lf 1071947978161979430) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 7527091320773662916632) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16309215443) (lf 9372080995515052818484) (lf 16309215443) (lf 16309215443)) (node (lf 16040960233) (lf 8559964864919107715080) (lf 16040960233) (lf 16040960233))) (node (node (lf 103914386137229) (lf 963856087936163868) (lf 130850474541144) (lf 103914386137229)) (node (lf 2056383) (lf 7822239228152575868956) (lf 2056383) (lf 2056383)) (node (lf 761931) (lf 1130517864806744072) (lf 761931) (lf 761931)) (node (lf 16510779576) (lf 7305586270103599759372) (lf 16510779576) (lf 16510779576)))) (node (node (node (lf 4765048839) (lf 3260709) (lf 9076861011850404134926) (lf 4765048839)) (node (lf 15637749927) (lf 918833285130903604) (lf 15637749927) (lf 15637749927)) (node (lf 118210990497927) (lf 1144024264971190302) (lf 118210990497927) (lf 118210990497927)) (node (lf 1876163) (lf 1130531060959739942) (lf 1876163) (lf 1876163))) (node (node (lf 95667109314694) (lf 3457359) (lf 828752497295687716) (lf 95667109314694)) (node (lf 3691421747) (lf 6420169582758764707864) (lf 3691421747) (lf 3691421747)) (node (lf 114912724082829) (lf 8265060173910305767468) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638257865) (lf 1130537662727225452) (lf 15638257865) (lf 15638257865))) (node (node (lf 819738705199775878) (lf 3359103) (lf 891813889879621688) (lf 819738705199775878)) (node (lf 9076653869361651925158) (lf 8265096191712208519192) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704470319301) (lf 7527172407557188288576) (lf 134704470319301) (lf 134704470319301)) (node (lf 2007157) (lf 8560036922513145774088) (lf 2007157) (lf 2007157))) (node (node (lf 794655) (lf 100066497314846) (lf 794655) (lf 794655)) (node (lf 12953559221) (lf 8265096193911231774748) (lf 12953559221) (lf 12953559221)) (node (lf 2056415) (lf 1130511268005314572) (lf 2056415) (lf 2056415)) (node (lf 114852675792889672658288700) (lf 7305793435686459179020) (lf 114852675792889672658288700) (lf 114852675792889672658288700))))) (node (node (node (node (lf 1204357) (lf 1148555359906676926) (lf 6051207674188580175886) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 139646432993310) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341855) (lf 864785690750451742) (lf 8523341855) (lf 8523341855)) (node (lf 15101304989) (lf 1130531059349127182) (lf 15101304989) (lf 15101304989))) (node (node (lf 110511187370119) (lf 3375413) (lf 882786896731209748) (lf 110511187370119)) (node (lf 8633859947400709554314) (lf 900827140743299136) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120437257) (lf 7379508369780556333096) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564549) (lf 107758045659163) (lf 7852564549) (lf 7852564549))) (node (node (lf 29139004497941) (lf 3440987) (lf 936838891037130788) (lf 29139004497941)) (node (lf 93091568025198314593337380) (lf 1134990677302820888) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12322920488879407054918) (lf 7896107279136445759534) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 15906726093) (lf 630578723212591112) (lf 15906726093) (lf 15906726093))) (node (node (lf 31337759285257) (lf 864774695835664408) (lf 1044942872669519940) (lf 31337759285257)) (node (lf 106115288719513) (lf 1144000075715035164) (lf 106115288719513) (lf 106115288719513)) (node (lf 103367511432038939215151126) (lf 9372081002112122585152) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023543) (lf 936823495189987336) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 7305658328797149446158) (lf 2483101701)) (node (lf 88859811120682653817520134) (lf 1008913530189774888) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 614467) (lf 1135002771930857502) (lf 614467) (lf 614467)) (node (lf 778271) (lf 1130537656821645332) (lf 778271) (lf 778271))) (node (node (lf 13624254603) (lf 3350935) (lf 9076536757075279380502) (lf 13624254603)) (node (lf 12684992653) (lf 954873077803057219) (lf 12684992653) (lf 12684992653)) (node (lf 114912455598217) (lf 9371846801737359360040) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047274567) (lf 1130533262130511942) (lf 7047274567) (lf 7047274567))) (node (node (lf 117108525703317) (lf 3260777) (lf 7305793449980110340134) (lf 117108525703317)) (node (lf 1499191) (lf 7084333434206809341976) (lf 1499191) (lf 1499191)) (node (lf 6510223433) (lf 7822284277342989189172) (lf 6510223433) (lf 6510223433)) (node (lf 7449960495) (lf 7231790284410349322248) (lf 7449960495) (lf 7449960495))) (node (node (lf 101165338624136) (lf 774708756574732316) (lf 9076861042636729712710) (lf 101165338624136)) (node (lf 1007677) (lf 9371720694350722990108) (lf 1007677) (lf 1007677)) (node (lf 53332287348761) (lf 137998775836694) (lf 53332287348761) (lf 53332287348761)) (node (lf 140204310421687) (lf 5534662810227242549260) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 13221666949) (lf 3162391) (lf 9076689875064563744782) (lf 13221666949)) (node (lf 57727112241161) (lf 918829986596020270) (lf 57727112241161) (lf 57727112241161)) (node (lf 125907840344261) (lf 900825483422728222) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101313232) (lf 828752495148040219) (lf 15101313232) (lf 15101313232))) (node (node (lf 918828891447050372) (lf 3375433) (lf 9076843001849941131286) (lf 918828891447050372)) (node (lf 12819226767) (lf 1144030862041055299) (lf 12819226767) (lf 12819226767)) (node (lf 59928551710789) (lf 7527091331768779194412) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577781927) (lf 138004547862616) (lf 16577781927) (lf 16577781927))) (node (node (lf 47832446984211) (lf 3277175) (lf 1044926381605847078) (lf 47832446984211)) (node (lf 93696104730988573316399126) (lf 7527136356769936703512) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 46734814781461) (lf 8265006136212335362102) (lf 46734814781461) (lf 46734814781461)) (node (lf 1958097) (lf 6125057697579801018376) (lf 1958097) (lf 1958097))) (node (node (lf 990895282651873420) (lf 1134992876326379548) (lf 9076897092324469669996) (lf 990895282651873420)) (node (lf 2056363) (lf 7822284264148849655836) (lf 2056363) (lf 2056363)) (node (lf 778267) (lf 1130531058946473992) (lf 778267) (lf 778267)) (node (lf 2056315) (lf 8560027917512914272268) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13355786375) (lf 3260711) (lf 6789140490831622602772) (lf 13355786375)) (node (lf 12416524453) (lf 1008905283517022260) (lf 12416524453) (lf 12416524453)) (node (lf 1035937878814244998) (lf 1135019264605519902) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1892547) (lf 1130538757541249062) (lf 1892547) (lf 1892547))) (node (node (lf 122889) (lf 3391829) (lf 7305793448880598712356) (lf 122889)) (node (lf 12148170899) (lf 7822122132363240767512) (lf 12148170899) (lf 12148170899)) (node (lf 121510062301325) (lf 6715425586424339398702) (lf 121510062301325) (lf 121510062301325)) (node (lf 15638241449) (lf 1130538762238869612) (lf 15638241449) (lf 15638241449))) (node (node (lf 963870386017198214) (lf 3473791) (lf 1044936275599753272) (lf 963870386017198214)) (node (lf 9076653868811560468630) (lf 9371909843336049639448) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 990909030104334484) (lf 9298059838636526469184) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 13724936101521842143284) (lf 828737104132898824) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 532509) (lf 107215269134366) (lf 532509) (lf 532509)) (node (lf 12685058221) (lf 9371954881531346681884) (lf 12685058221) (lf 12685058221)) (node (lf 2056395) (lf 137998105247756) (lf 2056395) (lf 2056395)) (node (lf 139104664395965) (lf 8707745985290935238668) (lf 139104664395965) (lf 139104664395965))))) (node (node (node (node (lf 1204359) (lf 70927023611969) (lf 9076473702282449567758) (lf 1204359)) (node (lf 125906229469349) (lf 864783498371137576) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819292335) (lf 963864884028997662) (lf 12819292335) (lf 12819292335)) (node (lf 16980353229) (lf 1130537656418992142) (lf 16980353229) (lf 16980353229))) (node (node (lf 756688309476966532) (lf 3522869) (lf 8560181044298291658772) (lf 756688309476966532)) (node (lf 59926403915789) (lf 954868679756505152) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333810761) (lf 7379517376979811090472) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638241477) (lf 1044942876092203076) (lf 15638241477) (lf 15638241477))) (node (node (lf 46732801122309) (lf 3318163) (lf 90168544133156) (lf 46732801122309)) (node (lf 99517816152213) (lf 7084306412609045069848) (lf 99517816152213) (lf 99517816152213)) (node (lf 12322920488879407022094) (lf 8265096203806836424750) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 16980484325) (lf 6789041405042750504968) (lf 16980484325) (lf 16980484325))) (node (node (lf 5972893705) (lf 954852741401444376) (lf 1044942874280263748) (lf 5972893705)) (node (lf 106115288703129) (lf 7527028272577902870556) (lf 106115288703129) (lf 106115288703129)) (node (lf 135804653068487) (lf 9298113886230101524552) (lf 135804653068487) (lf 135804653068487)) (node (lf 13798732086116386390102) (lf 936823497874341896) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 4630618117) (lf 3293449) (lf 9002758783581515202574) (lf 4630618117)) (node (lf 127005875364007) (lf 864785697394393132) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663171) (lf 918833285130780702) (lf 1663171) (lf 1663171)) (node (lf 17114587351) (lf 882787998591647766) (lf 17114587351) (lf 17114587351))) (node (node (lf 42334217674763) (lf 3547567) (lf 8560117995003019984918) (lf 42334217674763)) (node (lf 8707709974640019669132) (lf 1144024264971190339) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 936859236700815496) (lf 8265096200508301541416) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7449927719) (lf 138001997889606) (lf 7449927719) (lf 7449927719))) (node (node (lf 117108525670533) (lf 3244397) (lf 891803991590617126) (lf 117108525670533)) (node (lf 31339772698647) (lf 7895990173451506008088) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101206729) (lf 9371810779537410097204) (lf 15101206729) (lf 15101206729)) (node (lf 17114718443) (lf 8559955857719852957704) (lf 17114718443) (lf 17114718443))) (node (node (lf 1286299) (lf 810737553593761820) (lf 1044949471350030416) (lf 1286299)) (node (lf 352283) (lf 7822203199355556839452) (lf 352283) (lf 352283)) (node (lf 48933972287513) (lf 1130484879457419272) (lf 48933972287513) (lf 48933972287513)) (node (lf 135805189939383) (lf 7305550241306580729868) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1543577607) (lf 3359007) (lf 9076734911060837531662) (lf 1543577607)) (node (lf 57728185999369) (lf 1008901980485607470) (lf 57728185999369) (lf 57728185999369)) (node (lf 7822338331541218279556) (lf 1008911876090232862) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 827459) (lf 936838890701586468) (lf 827459) (lf 827459))) (node (node (lf 253967) (lf 3391821) (lf 7674593222366639472676) (lf 253967)) (node (lf 1433773) (lf 1144031961552699459) (lf 1433773) (lf 1433773)) (node (lf 59929625468997) (lf 7527136367765052981292) (lf 59929625468997) (lf 59929625468997)) (node (lf 1621353597059760200) (lf 138005219033176) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 84023517438318590189256710) (lf 3187075) (lf 882806687940509752) (lf 84023517438318590189256710)) (node (lf 105015777091735) (lf 9371810764144247308312) (lf 105015777091735) (lf 105015777091735)) (node (lf 51132995510293) (lf 8265060179407863906358) (lf 51132995510293) (lf 51132995510293)) (node (lf 1908945) (lf 738665111585325064) (lf 1908945) (lf 1908945))) (node (node (lf 2080612377) (lf 94568939094046) (lf 2080612377) (lf 2080612377)) (node (lf 4362575925) (lf 9371810766343270563868) (lf 4362575925) (lf 4362575925)) (node (lf 104576584825608356753915930) (lf 1130538755527983112) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2072827) (lf 7305658327697637818380) (lf 2072827) (lf 2072827)))) (node (node (node (lf 11208417415) (lf 3424553) (lf 9076536755975767752724) (lf 11208417415)) (node (lf 128105521160357) (lf 1144013272338382900) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535120453701) (lf 1135023662652096542) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925283) (lf 1130512370469748792) (lf 1925283) (lf 1925283))) (node (node (lf 5435924489) (lf 3359063) (lf 7674737337554715590692) (lf 5435924489)) (node (lf 8929043885775664726162) (lf 9371648634557661675544) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854109071898132676) (lf 8264952088618760306734) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449976939) (lf 138005084897396) (lf 7449976939) (lf 7449976939))) (node (node (lf 13745439023113) (lf 702645109250031640) (lf 1044936277210497080) (lf 13745439023113)) (node (lf 31339772813337) (lf 756690501989810204) (lf 31339772813337) (lf 31339772813337)) (node (lf 1098999269653250196) (lf 8265060184905422045248) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 139104664576213) (lf 7674728314962298044424) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 6510092313) (lf 112155286855710) (lf 6510092313) (lf 6510092313)) (node (lf 16980091053) (lf 819747494782369822) (lf 16980091053) (lf 16980091053)) (node (lf 6510321741) (lf 1130537656284774412) (lf 6510321741) (lf 6510321741)) (node (lf 1139548160517701820) (lf 9076689873965052117004) (lf 1139548160517701820) (lf 1139548160517701820)))))) (node (node (node (node (node (lf 155655) (lf 69826975227967) (lf 9076734909961325903884) (lf 155655)) (node (lf 417827) (lf 117653516083230) (lf 417827) (lf 417827)) (node (lf 4362592287) (lf 963862685005709342) (lf 4362592287) (lf 4362592287)) (node (lf 6241820701) (lf 1130494775464869902) (lf 6241820701) (lf 6241820701))) (node (node (lf 2751537157) (lf 3506477) (lf 7305739396888977145876) (lf 2751537157)) (node (lf 8560118005452542083208) (lf 963870381587324982) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729796874311) (lf 1135030259721961502) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315726437) (lf 1130533261190987832) (lf 7315726437) (lf 7315726437))) (node (node (lf 1543675923) (lf 3178841) (lf 891802894763343908) (lf 1543675923)) (node (lf 64324987412517) (lf 819738698689265688) (lf 64324987412517) (lf 64324987412517)) (node (lf 8707854109071898083468) (lf 7379562416274619760686) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9224444023324234301610) (lf 7231754255613330292744) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5972893719) (lf 774708756306296856) (lf 7674737355146901635140) (lf 5972893719)) (node (lf 11511025036863824265240) (lf 864776894657314844) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 48934106488855) (lf 9298113881832055013440) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443547861) (lf 882780302345797640) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1597579) (lf 3260675) (lf 738668410120208398) (lf 1597579)) (node (lf 8412526037914533249156) (lf 954870334661230632) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362592313) (lf 819750793317302302) (lf 4362592313) (lf 4362592313)) (node (lf 794719) (lf 1130511268542185492) (lf 794719) (lf 794719))) (node (node (lf 900812294652502148) (lf 3211577) (lf 9076843000750429503508) (lf 900812294652502148)) (node (lf 11068532865973856010252) (lf 1008913531800387648) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 114912455614661) (lf 7527136365566029725736) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443547845) (lf 1130538759554515012) (lf 16443547845) (lf 16443547845))) (node (node (lf 86321931657363) (lf 3514795) (lf 1098968477622763556) (lf 86321931657363)) (node (lf 134702591025301) (lf 7084324427007554584600) (lf 134702591025301) (lf 134702591025301)) (node (lf 663629) (lf 9371954891426951331886) (lf 663629) (lf 663629)) (node (lf 15906480301) (lf 8707502788712033533960) (lf 15906480301) (lf 15906480301))) (node (node (lf 101715094462601) (lf 1134996726496591896) (lf 1044943972181147718) (lf 101715094462601)) (node (lf 12953526441) (lf 7084324429206577840156) (lf 12953526441) (lf 12953526441)) (node (lf 1108007568553951382) (lf 9298113888429124780108) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577880247) (lf 9003056017858387312648) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 10000343173) (lf 3490065) (lf 828740405352136718) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 1008900885470511148) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 46734412128261) (lf 1144013269854748702) (lf 46734412128261) (lf 46734412128261)) (node (lf 8657838169) (lf 1130531059885998102) (lf 8657838169) (lf 8657838169))) (node (node (lf 95118293049483) (lf 3293509) (lf 882787998927192086) (lf 95118293049483)) (node (lf 11142112669538808283150) (lf 1144026463994478659) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1663051) (lf 9298167911833444024360) (lf 1663051) (lf 1663051)) (node (lf 16577798375) (lf 1130534362313244752) (lf 16577798375) (lf 16577798375))) (node (node (lf 7822230218758660702340) (lf 3424627) (lf 936839990548758566) (lf 7822230218758660702340)) (node (lf 34638307581975) (lf 8264952076524132401176) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430150867) (lf 9298122882434240004148) (lf 14430150867) (lf 14430150867)) (node (lf 140203773485231) (lf 7231799291609604079624) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 4093878293) (lf 918820090991370268) (lf 1108013059601662040) (lf 4093878293)) (node (lf 2056381) (lf 9371756723147742019612) (lf 2056381) (lf 2056381)) (node (lf 12691792317210438467608) (lf 882790748243132424) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16443580601) (lf 8781289767206029213708) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 4764852231) (lf 3522847) (lf 78073916227598) (lf 4764852231)) (node (lf 128104447402149) (lf 864790088998453300) (lf 128104447402149) (lf 128104447402149)) (node (lf 5839069255) (lf 963880277192015902) (lf 5839069255) (lf 5839069255)) (node (lf 1892581) (lf 1130512369261789222) (lf 1892581) (lf 1892581))) (node (node (lf 95667109314694) (lf 3359055) (lf 747687706687225892) (lf 95667109314694)) (node (lf 1581225) (lf 702645106767003672) (lf 1581225) (lf 1581225)) (node (lf 100344827939109294114947084) (lf 9371810775139363586092) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1621353596925313064) (lf 1130538761970434152) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 100615582834823) (lf 3441021) (lf 891813887195267128) (lf 100615582834823)) (node (lf 135802505322647) (lf 8265060162915189489688) (lf 135802505322647) (lf 135802505322647)) (node (lf 102762974708232082422267924) (lf 9298167919530025418806) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16443662515) (lf 7305658325498614562824) (lf 16443662515) (lf 16443662515))) (node (node (lf 4362330137) (lf 98966985670686) (lf 4362330137) (lf 4362330137)) (node (lf 4094009373) (lf 7896125283639350624284) (lf 4094009373) (lf 4094009373)) (node (lf 1810587) (lf 738667312957390860) (lf 1810587) (lf 1810587)) (node (lf 70926889558125) (lf 7674674273965792755724) (lf 70926889558125) (lf 70926889558125))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1148555360443678942) (lf 9076861010750892507148) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 138546787147806) (lf 1466531) (lf 1466531)) (node (lf 8523341879) (lf 783720896249823262) (lf 8523341879) (lf 8523341879)) (node (lf 15101305045) (lf 1130511268139532302) (lf 15101305045) (lf 15101305045))) (node (node (lf 40134926082057) (lf 3457327) (lf 828743703887020052) (lf 40134926082057)) (node (lf 15772000427) (lf 1144014369366499382) (lf 15772000427) (lf 15772000427)) (node (lf 57729259986953) (lf 7822194198753371848744) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852630117) (lf 891820486613844036) (lf 7852630117) (lf 7852630117))) (node (node (lf 7748434236364146507923) (lf 3342681) (lf 8781587017975575740452) (lf 7748434236364146507923)) (node (lf 64325255864341) (lf 954846689523646488) (lf 64325255864341) (lf 64325255864341)) (node (lf 7449698375) (lf 8265006131814288850990) (lf 7449698375) (lf 7449698375)) (node (lf 13429788191944845590572) (lf 8707493781512778776584) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1677893641) (lf 819744752580083736) (lf 936856480538820676) (lf 1677893641)) (node (lf 101717107974313) (lf 963856087935860764) (lf 101717107974313) (lf 101717107974313)) (node (lf 65426780905495) (lf 9371909865326282195008) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664461493) (lf 9002902895471056437256) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1089541) (lf 3449251) (lf 9076536752677232869390) (lf 1089541)) (node (lf 88858040197222780681601030) (lf 963877533915988008) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 106115624304824) (lf 954858784151683102) (lf 106115624304824) (lf 106115624304824)) (node (lf 8523604055) (lf 1130531059751780372) (lf 8523604055) (lf 8523604055))) (node (node (lf 5033287691) (lf 3440955) (lf 7674584207470803320854) (lf 5033287691)) (node (lf 12684992677) (lf 918844280247222339) (lf 12684992677) (lf 12684992677)) (node (lf 114912455614601) (lf 7896107275837910876200) (lf 114912455614601) (lf 114912455614601)) (node (lf 1892455) (lf 108857557303323) (lf 1892455) (lf 1892455))) (node (node (lf 117108525670547) (lf 3309923) (lf 8560118003799113007142) (lf 117108525670547)) (node (lf 9002857885867424759956) (lf 9297933715856727310360) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53331750395977) (lf 9297978767246163886132) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298226494919463764140) (lf 639585922467348488) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 101165338640532) (lf 85766403506204) (lf 9003056051943247773766) (lf 101165338640532)) (node (lf 499763) (lf 7895981168451274506268) (lf 499763) (lf 499763)) (node (lf 48934106603593) (lf 9372081014206750490710) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577781975) (lf 1071931486695702536) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 11074117765) (lf 3195157) (lf 8781532962685419290638) (lf 11074117765)) (node (lf 57727112241189) (lf 1144008871808360492) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681115941660810297348) (lf 1008906378532012062) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709958095056) (lf 1130538756467507222) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 112711552966797) (lf 3260743) (lf 936831194455736342) (lf 112711552966797)) (node (lf 12819226791) (lf 1008922877850550356) (lf 12819226791) (lf 12819226791)) (node (lf 13758980235) (lf 8264925065921484406828) (lf 13758980235) (lf 13758980235)) (node (lf 16040911047) (lf 138002668978256) (lf 16040911047) (lf 16040911047))) (node (node (lf 30238650343447) (lf 3162487) (lf 91268055760934) (lf 30238650343447)) (node (lf 93696104730989123407855638) (lf 7896026202248525037592) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430134419) (lf 7379562420672666271798) (lf 14430134419) (lf 14430134419)) (node (lf 1958125) (lf 8781325793804024987656) (lf 1958125) (lf 1958125))) (node (node (lf 846763051944411276) (lf 1008895937198424092) (lf 134149009473624) (lf 846763051944411276)) (node (lf 1466539) (lf 8264961085922410414108) (lf 1466539) (lf 1466539)) (node (lf 761883) (lf 85221278679048) (lf 761883) (lf 761883)) (node (lf 135256306679992) (lf 6125057699778824273932) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 9597689991) (lf 3309861) (lf 1071934785230585870) (lf 9597689991)) (node (lf 101716168335497) (lf 954862087988478004) (lf 101716168335497) (lf 101716168335497)) (node (lf 127008023044231) (lf 954875276826345502) (lf 127008023044231) (lf 127008023044231)) (node (lf 1876131) (lf 1130533259983028262) (lf 1876131) (lf 1876131))) (node (node (lf 1006739465) (lf 3490127) (lf 8560118002699601379364) (lf 1006739465)) (node (lf 3557187603) (lf 7084252369413516525592) (lf 3557187603) (lf 3557187603)) (node (lf 130305886871749) (lf 8265105209906579554348) (lf 130305886871749) (lf 130305886871749)) (node (lf 15638257833) (lf 1108015258624950299) (lf 15638257833) (lf 15638257833))) (node (node (lf 963853893275631750) (lf 3383707) (lf 936849883469054008) (lf 963853893275631750)) (node (lf 9076653869361651925142) (lf 9298113859841822457880) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134705007206597) (lf 7822320312737077985344) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727329169461) (lf 9002758780282980319240) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 6510092319) (lf 100060054863902) (lf 6510092319) (lf 6510092319)) (node (lf 12953559213) (lf 8265105201110486532124) (lf 12953559213) (lf 12953559213)) (node (lf 1826971) (lf 1130512367516958732) (lf 1826971) (lf 1826971)) (node (lf 114852675792889672121417788) (lf 7674728317161321299980) (lf 114852675792889672121417788) (lf 114852675792889672121417788))))) (node (node (node (node (lf 1335429) (lf 9408965512754617893054) (lf 6124994650483552600078) (lf 1335429)) (node (lf 88255274414891845003001860) (lf 139651063988254) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575607) (lf 900814488306286622) (lf 12953575607) (lf 12953575607)) (node (lf 14832804045) (lf 1130533258372415502) (lf 14832804045) (lf 14832804045))) (node (node (lf 92919001325701) (lf 3391797) (lf 8560172037099036901396) (lf 92919001325701)) (node (lf 1417261) (lf 918839888039215168) (lf 1417261) (lf 1417261)) (node (lf 57730333745221) (lf 7527082322370501181480) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852564517) (lf 107762542116932) (lf 7852564517) (lf 7852564517))) (node (node (lf 46731190542357) (lf 3473755) (lf 1044925280483475492) (lf 46731190542357)) (node (lf 93091568025198314593337364) (lf 1143997876691779608) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12322848423588385046542) (lf 8265042160611307880494) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 15906726061) (lf 5534662808028219293704) (lf 15906726061) (lf 15906726061))) (node (node (lf 48929945329673) (lf 900809545872900120) (lf 1071964470836396100) (lf 48929945329673)) (node (lf 12953526455) (lf 6641584557038233780252) (lf 12953526455) (lf 12953526455)) (node (lf 103367511432038389123694614) (lf 7822338331533634011208) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 69826975260727) (lf 8560226073697495678984) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 4630585349) (lf 3178761) (lf 747675609374965774) (lf 4630585349)) (node (lf 100617059377319) (lf 1134999476013858856) (lf 100617059377319) (lf 100617059377319)) (node (lf 680003) (lf 1144009971319816222) (lf 680003) (lf 680003)) (node (lf 8523603999) (lf 1130538756333289492) (lf 8523603999) (lf 8523603999))) (node (node (lf 13624270987) (lf 3375425) (lf 7305658333195195957270) (lf 13624270987)) (node (lf 15906218125) (lf 963880284506996808) (lf 15906218125) (lf 15906218125)) (node (lf 128106595131529) (lf 7822338313941447966760) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047274535) (lf 1130534361642156102) (lf 7047274535) (lf 7047274535))) (node (node (lf 117108257235077) (lf 3309929) (lf 882796792335859750) (lf 117108257235077)) (node (lf 31339772796967) (lf 7379481339386699038744) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709085556937) (lf 7896071253637961613364) (lf 123709085556937) (lf 123709085556937)) (node (lf 69826438291503) (lf 7305577260705321746440) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 237595) (lf 774704902311346204) (lf 1098987169320435782) (lf 237595)) (node (lf 516147) (lf 7084333436405832597532) (lf 516147) (lf 516147)) (node (lf 48934106505241) (lf 138002668584987) (lf 48934106505241) (lf 48934106505241)) (node (lf 135805995245751) (lf 6051171644292049518604) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 13221798021) (lf 3277079) (lf 891790800135438350) (lf 13221798021)) (node (lf 31338833158153) (lf 954858784151855150) (lf 31338833158153) (lf 31338833158153)) (node (lf 125908377247941) (lf 918839882200645662) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101296848) (lf 828752499644497956) (lf 15101296848) (lf 15101296848))) (node (node (lf 918828892453707914) (lf 3408201) (lf 9076861016248450646038) (lf 918828892453707914)) (node (lf 16040452239) (lf 1008923970718318659) (lf 16040452239) (lf 16040452239)) (node (lf 59928820162629) (lf 8264961094718503436332) (lf 59928820162629) (lf 59928820162629)) (node (lf 15503777959) (lf 138004682096728) (lf 15503777959) (lf 15503777959))) (node (node (lf 47830836371463) (lf 3309943) (lf 9076861025044543668262) (lf 47830836371463)) (node (lf 101717107957927) (lf 7896071238244798824472) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327403610181) (lf 9298023804341949300790) (lf 64327403610181) (lf 64327403610181)) (node (lf 15906709713) (lf 6789140484234552836104) (lf 15906709713) (lf 15906709713))) (node (node (lf 8117414155484147122316) (lf 1144000075715338268) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2056347) (lf 7896071240443822080028) (lf 2056347) (lf 2056347)) (node (lf 680011) (lf 1130533257969762312) (lf 680011) (lf 680011)) (node (lf 1024123) (lf 8781388846397831544844) (lf 1024123) (lf 1024123)))) (node (node (node (lf 10134610055) (lf 3309863) (lf 7305649324896429572116) (lf 10134610055)) (node (lf 11342749833) (lf 1008905279020490804) (lf 11342749833) (lf 11342749833)) (node (lf 8486466154191170060422) (lf 1144026463994478622) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892515) (lf 137999850405926) (lf 1892515) (lf 1892515))) (node (node (lf 5435940873) (lf 3424597) (lf 7674728330355460833316) (lf 5435940873)) (node (lf 16308936883) (lf 7895909108658213191704) (lf 16308936883) (lf 16308936883)) (node (lf 130306155323533) (lf 7084360467899201519662) (lf 130306155323533) (lf 130306155323533)) (node (lf 1908937) (lf 1130537662861443182) (lf 1908937) (lf 1908937))) (node (node (lf 963870385950048390) (lf 3506559) (lf 1107986671322464312) (lf 963870385950048390)) (node (lf 1515577) (lf 9298167903037351002136) (lf 1515577) (lf 1515577)) (node (lf 1098999269653364884) (lf 9371846814931498893376) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16980549875) (lf 8560117987306438590472) (lf 16980549875) (lf 16980549875))) (node (node (lf 794653) (lf 109962102112286) (lf 794653) (lf 794653)) (node (lf 12685058205) (lf 774711497837576222) (lf 12685058205) (lf 12685058205)) (node (lf 9224371956932425629850) (lf 1130531059214909452) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1139548161054703836) (lf 8781532961585907662860) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 1335431) (lf 70926889394241) (lf 6125057700878335901710) (lf 1335431)) (node (lf 125905424130181) (lf 900812295390167080) (lf 125905424130181) (lf 125905424130181)) (node (lf 17114325175) (lf 1008900880973791262) (lf 17114325175) (lf 17114325175)) (node (lf 14832738461) (lf 1130538755930636302) (lf 14832738461) (lf 14832738461))) (node (node (lf 900803497552822404) (lf 3359031) (lf 8781541973183208931348) (lf 900803497552822404)) (node (lf 11068316684945203691532) (lf 963875879145463872) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 48933703852041) (lf 7527091329569755938856) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638241445) (lf 1130531062973005892) (lf 15638241445) (lf 15638241445))) (node (node (lf 83418980732527781374738436) (lf 3375457) (lf 8707908128071660404772) (lf 83418980732527781374738436)) (node (lf 134702322573461) (lf 7379454317788934766616) (lf 134702322573461) (lf 134702322573461)) (node (lf 12322920488879004368910) (lf 9298113871936450363438) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 15906676941) (lf 7305550239107557474312) (lf 15906676941) (lf 15906676941))) (node (node (lf 5973155865) (lf 954846689523949592) (lf 9076861041537218084932) (lf 5973155865)) (node (lf 12953526453) (lf 8264898035527627112476) (lf 12953526453) (lf 12953526453)) (node (lf 122609976533143) (lf 9298167929425630068808) (lf 122609976533143) (lf 122609976533143)) (node (lf 13798732086116386390070) (lf 1044909887320686600) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 2483200005) (lf 3326217) (lf 7305739393590442262542) (lf 2483200005)) (node (lf 6715398561535624495238) (lf 864785690951942188) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1728707) (lf 954862082686615582) (lf 1728707) (lf 1728707)) (node (lf 139653010940118) (lf 1130511268676403222) (lf 139653010940118) (lf 139653010940118))) (node (node (lf 3020136461) (lf 3178821) (lf 828744803398647830) (lf 3020136461)) (node (lf 1433647) (lf 954875276826345539) (lf 1433647) (lf 1433647)) (node (lf 8560226109437932765320) (lf 9298113868637915480104) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7986798663) (lf 114355115524123) (lf 7986798663) (lf 7986798663))) (node (node (lf 117110136348821) (lf 3260781) (lf 8560181054193896308774) (lf 117110136348821)) (node (lf 65424767508519) (lf 8264925054926368129048) (lf 65424767508519) (lf 65424767508519)) (node (lf 123159329734856) (lf 8265042163909842763828) (lf 123159329734856) (lf 123159329734856)) (node (lf 16040943791) (lf 8707529810309797806088) (lf 16040943791) (lf 16040943791))) (node (node (lf 1269907) (lf 819744752848519196) (lf 9076861048134287851600) (lf 1269907)) (node (lf 94905178124558540946620442) (lf 7895990175650529263644) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 12691792317210438565960) (lf 1130485978969063432) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 9372058511608756486326) (lf 7674485122781442850828) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 2617319431) (lf 3408159) (lf 936826796409225230) (lf 2617319431)) (node (lf 10920724715757726105608) (lf 1008913530592428078) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 8412634141899923931268) (lf 1135012667535654942) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 827427) (lf 1130517866685792292) (lf 827427) (lf 827427))) (node (node (lf 385039) (lf 3440973) (lf 747687704002871332) (lf 385039)) (node (lf 1433769) (lf 1135030259721961539) (lf 1433769) (lf 1433769)) (node (lf 59928551661581) (lf 7822284272944942678060) (lf 59928551661581) (lf 59928551661581)) (node (lf 1621353597059760168) (lf 16845373528) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 84023517546404981246148614) (lf 3219847) (lf 8560172056890246201400) (lf 84023517546404981246148614)) (node (lf 101717107859607) (lf 7822320290746845429784) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327135043605) (lf 9298077847537477845046) (lf 64327135043605) (lf 64327135043605)) (node (lf 130857723298000) (lf 8560027915313891016712) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 253981) (lf 94562496643102) (lf 253981) (lf 253981)) (node (lf 4362575917) (lf 7896107269240841109532) (lf 4362575917) (lf 4362575917)) (node (lf 1827037) (lf 137997837139976) (lf 1827037) (lf 1827037)) (node (lf 2089211) (lf 7674593209172499939340) (lf 2089211) (lf 2089211)))) (node (node (node (lf 13355901063) (lf 3375405) (lf 7305658332095684329492) (lf 13355901063)) (node (lf 128104447385737) (lf 1144013269854871604) (lf 128104447385737) (lf 128104447385737)) (node (lf 48933166964805) (lf 1144030862041055262) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990851) (lf 1130517868027969592) (lf 1990851) (lf 1990851))) (node (node (lf 663565) (lf 3408215) (lf 891802892078989348) (lf 663565)) (node (lf 1482805) (lf 756688302966554648) (lf 1482805) (lf 1482805)) (node (lf 8117504253868195217548) (lf 9297969756748374245422) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040960235) (lf 5239505895649074839560) (lf 16040960235) (lf 16040960235))) (node (node (lf 31337759301653) (lf 89620398456856) (lf 9076861034940148318264) (lf 31337759301653)) (node (lf 35737953558569) (lf 774704900767727644) (lf 35737953558569) (lf 35737953558569)) (node (lf 1761367) (lf 9298077853035035983936) (lf 1761367) (lf 1761367)) (node (lf 139104664576181) (lf 882780299661443080) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 794689) (lf 116559171977246) (lf 794689) (lf 794689)) (node (lf 16980091037) (lf 864783491727163422) (lf 16980091037) (lf 16980091037)) (node (lf 8389402717) (lf 1130538755796418572) (lf 8389402717) (lf 8389402717)) (node (lf 9335178535360133824700) (lf 891789700623810572) (lf 9335178535360133824700) (lf 9335178535360133824700)))))))
set_option maxRecDepth 524288 in
private def p33755 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c5649b80912627247441e43738da601d423b437186e20f241b95311808a4b42987c06303b20572949c20125254c361019304a617080c19f8253046a4c2695586e4a60f00440b753058d6e01a411a5303887611c20bfc203020e05fc19e823502be4c0643a83339286215a198c33307860cc297fc60f25fb18e432752278102489a97dc1350c3615da97cc5e50bbe107c4094175808a027400d80d482e305d400e8170a5ef1eb441652f58d661a243b086dd126225744a7879ea5e708240278220a5e314f432a52ef8fae1824061928b0e160a94976c969110b25144424889917a2222975c2df01cd4ba635a86e2a5cf0a2416452e58d5608a2971c0b101a104b621c86ab045204b409f802d0192118a96cc4b50caa4b624c9d2e3132607ac4bf52e383ca07e44f852e1821605ba96cc09b25b14b7e906802ca5bb21c406f8232a5b723744b288e8a5b30b9c94051e385921f648f152d7916a24e289dc6b50d6e44ea10ac20100760a7410a52d58216051a969c0b101c54b4605880d4a59f04bc96342478daa091a965c4390c1e18442314657a5064b2a32ac6570bbe19524b9c9731143256c45052cd88721a9c231861b0ae24762965d2c915f2077c58952c983ca07c45c852c78c36476292fc4390d56497c0978462a5034a0496381ff03da2c22963d281162607ac5ac528183ca07ec0fc8c5c83ab06f40ea4aefa50207fc0fd81f715dd2b9e96381f903d607d457352c7a58e2bbc0ef8b08a58f07940f88b86a58b02c406952c38a921daa960c8cd1293257c4a452bf8162039295ec20d051a00b295dc33f04694ae600f8682a56f02a407352b5886601b4234494b9286252a959c2f307b14ac607c8f24a55f082c3688682a55b257c41c52aba3da24c2954c8cb12ba20da953c01d00460392952c5612547259c47bc95b11ed4a8602584608ed31a0c3f087690bed4a7e02a8460a53b1014215529b8862113294cc95d11954a5e10082148fd71f5c3f5529588621a2c249844ca5270c2c346803f042d4a4634584970dc54a3e1c3928d90e2257445247918f221fea06cc4c90bfa138a06bc0d7002603623ddc61708a613fa3c6c7df0c7a1eec409477d8f1a1df4341528b87d21c2c3f747fd8fbe106c31d88130d9a0fcc30987fd0dfe052a275c63b250d139627285cd09d54a263ee86190f061ffa943c7df08362052942c82f10c14a0e0fd81f703da2b9a940d28115f207d45ac528183e207e45ec527f8c3a1ff20a5c7dd0ff61ff43b286a10d0505160a28015029509ee10480490d520c9413d8226814f029c00880a4a4fb01c4052527b80aa117293bc07f24ed49e63ef87a3102617a43b5524b92da247a004c0090002492a93bc43b0b421b4c23c48178842205a93ac69d08b509c6105835f04e20912939c68d042949c6105826906be0912429c39b0fa120b620f88108adf20b4429456d8ada15bc2fb526f8d960912136c20b0d9609b412148298d621b92411c8a51152208c414894f126a49b63d0865b0dc549360048001249949ae17d83d8a4d301542b88146a4cf21ac453526592ba24c292ec82912161712003c007000249741c35245837a4912931c10b02e5205e3ef8816a4c3250c454525f8872082402b802ca4bb048c42788a6a4b7154c2e2525989520b3a27cc6a309f2118a92bd2570dc5227600380011139213e4af884e928325744a0494d905a253270cce1b1c3217da92bc86b12654956355805708bd494e48e88c6913b048c44e85c4a4a32424435c95f10d5493e2bf85c4895b12b4167c6c9248107062ac8b5e8173070405c42cd859e0b341ec524d8d161b8c90d844ea497171490f844ea49324d4923c943121549162fb83c703ad490e21d8472a48310ec23a523f887648fa8f5c5171062218a476d1eb11d948fe36b8474a47b1b54122523b8416091a0b6c10b02d948e629b864ea3b718548ed523787f6074a09ec13d025e00b291ac12b026e00b20e9c61b03a548ce30b8574a46310ec23c522f88761b5c23c5225837a4892916c20b0dae091a911c1bd2445239e4b788e6a43b23144a9c94310a124f64a9893c913b48744274835906a2272915c7dd0ff948a64af88c0a44f1b5c1224905927a254c46148fd92de23f2418c83111d922064b28880905f20bc48048a3920a249c4515219837a4862912c61f24470fc40ea52218b8a487e460921d92be2422067c61f019d4866310921890231f7c408521b9182257c499521987fe075290bc89912b6259a90ac1df18d9484e1ba9211879e0b62907c0cd03a94836106820f07b1482e26785f6a3e71f5c8f9520980de028400980e490b7259442d4847a3f610aa419c833108d225e4b28896a40f06f40e881ad0176020c08152058a861592901c5430b29480621d86cf23ff01fc23a51fd85e60a2c1fa83d8a3f7258c45c51f997122c2c61d91f787ee04cc8ec51f583aa07441fb8146a3e718343f651f18d4e11828f7c86923db257443840e981d2006c075497992f210ac45dc8351175224e41a88929253208c4948664a3c7478c40551eb928a25d28f4c09323cf059c0d951e58592478e4ba888f928a223a445c96f111547862a3857692c725944b1485d92de21728efc97710cb249c432496d92de25b28eec3c306d9033e0de80cf23b70fec0ea41d3837a04d40e951d9837a074a8ebc09b0369) (ReplayFast.packedGroup 6 0xc3c6a153958866082c3658245066a0da488986bf0b0a4e8a99fd0fd221205e4857806b0b0e4e5435d910f267e1b0c86e539588664e54234526f866a0cf4937538f82f24e3c85781a322124eb405080451fa603c4812826d21ba4e5c9d053ada71e42bc88481a321d6092413990dd04e24e5c889538f82f201ac14180a1002e012c02390f720f24e3c88490dd0b0e1b2c122833527254eae21d86c9096211d29d4c20b244d4dee95087610f424dec43c53a78f660dc29d2c02f00964ccc87b526fa1ba082c9374b45808e02722bed0f7221243ac83c8559274a444c3e0911106620c3c5a285798af217842be53a58d8610cc2c2833f2747156402085c5121224344af891d1182255c227865b0f414e869cd911284e301b4138539b80da4e662c2939526a94e5e83c910921d61f0488a865522220cc4323830f1a7d4e56465895d120e4e0e9c19114a727041c2ac815f0b8a216445a890ea71f43ac19e86c300d610cc884858708d22344467891d128621dc42b935b02be09240839079271b011c05053878f6616a29bbc19320f14d960c99108a66f15fc2c2933702e54d7e01e81070ab24d360e2811ea66310e423052e3833e442295dd34d08d14a7e30d81d08cbf4b4c81244a980821564083844f02be22fc043c95d10a902168858085010e10ec36484a9274243ac3e391110d2a4d92254c08509521f1c9c344a9a1d6021c9cc86c90876021432f865901ea409494f826d21ba0944048883d123a21dc950823522264da43e08477222212a434a90f68cbb0cf411a4087a66243f40309109010e1f1488a92bb2225021e87e90eb010e3f4c99092e2810f43ac88490fd00c2021432e90af01ea4cd4812826d010d1976342865d0cb2161c4a784692226232c3e0895d2222241c34786950b8a443487b85530872014427d8462a5c74e5c043d0dd04a2021a927c43900a24e324a7c65d0cb619642c7931906820b5646893770f41021e0428659010e4d7c86e4271a6aa4d34950408780c2024441b895d25ba40949c980b12735021616a8089010e493c88487c72222021496f90fd0f8a444c12486c904e24374360843b222a253c32a80f50c8e4094971822d26fa191c3b09383121224344af891d1182255c999879d21ee200c254910f05ae345a971c6f71ab5253e3e2911322121f1c888827121ba1b04364843b066a253c2bf86f708ed09c6364820b04e24cfc12290af221e0cd42c486b9129d4b7e3e29113222a442495dd3550b0a232c4ae89072705493e16a90eb04a24aea4a7c7610f4225444a7895f12ba2304483924e85ab4a7c16a90eb0f8a1f1c8849115222644443b092df21fa06749cc8091107220fc4af88b51182243c92752dfa6aa161435f88d1123a255c3ce88030ea6443a94fc05f00b64e5486e42d585aa43f49cc93a1012220f448e8877253e444c95092bba71e4372950c20325754a7e41f88b5121e20e44af88c127321f048849111249f493c999929e85ab4d7c86e939b22124d0436181a100c2397c72d80b125a64e4c16a8091005e000c01b8033254243dc83c90af0872042c97192dea6d30cfc19e936922254e860d09108a73f23042ac895f121217229cec6fd0e214e6e07d8fd2a7331b2421d803726c94e5e0779395a04a09b6168826ca727080c41e891d10ee08cc9c8c2bf01cd4d369a688d0a71f09b41689340a71b13ec22f538b8b3217da950c1a10d86017c19e858702be4c7c42b894325414e260cd8090a70f1d64888868f22194e160ce93838c8e171a277c4ef0bed4e063d18682a6ff01849aa537d8afe11e29bdc8b512b14de64af892b0cc94dde48e8956a6eb082c122494d929a231a9b9c95d129d4dc63d98478a6630674884529f8d3a43da927c6c9249e12a487b8431006e4cc2927c43b08ee493c2a9929ea6df080c02f92bb8d824aea9b6c36104894dae2188037089d498e0d29262a6bf4d7c13653698b4242ba94fc5570ab643dc94f9078a6cf0a4c1ec5365a1ee12a423a52ada55a23029b1c03726654d860ec9024a6bf4cfc168935da21e144c812535b84061b0c11a53598d9609c29abc10b20f12c8e1cd8b22a6ab10cc35f858508d14cfe169826ca27744ec99f8f5b00ea43f42459108a67f03d4247902500f643f289dc059267e3d6c03a807100e643f4857913b086644242c39353a69611a299fc05901ea409403c807b00ee437489d90fd215e095499f9108a5bb080c96e533f8866161c99f8468a6474c8c43c53518d6e0cf498692ab26894d3e1938146a603080c0c2833d04a6056c9808234a69b247443b534b91a24cf699e86dca69317ac27e53478022006c343910d0d160adc87b84fb01a94d1634386e2a68701dc9a0c0f5204919e636687bf0cf21d2a99fd33b0dc54cf648e8936a6774a6449853398a26443a99bc36322254cd60199079021600dc87b8439264200bc72f8e5b01ea4094058802d041e083497183d905aa4b4a971c2b5039a4b8a999c4310d2a4cc62ab844ea54320ec04880dd26424afc81245ab887612ac95045a98b5217a42d5532f810248fa996c5470b4d4cae3b286a70d054ca62ac844ea63b4c6498e815ea3e310e48f8532780ba057c0018090a64b0d249865323916a24e436f5321806a00c47e9531f886611a40ae931d8666233a98dc18b0b0e2d8298cc6bf0b1e11a298bd2e900c2)) (q (ReplayFast.packedGroup 6 0x2adc03f913b24c6437419a820300be08d443c88b5127249a255bc3630016021488986b3164634548848f5b0db643f4261806126aa16144688ab7195e24741cc893724c64a4437186b9002243dc342859922210d8e0429113164634548848f5b20f20d8c87e913b21ba017c5918f5b22120214889907906c643f403f843b00164ce49d6513b84d247fa1b1c06126aa4aa49d64085964634547ad8363010a41e49a19262810b345459191091eb6002c89d90fd0da601fc3e192712222437434486b700be1b8c04293aca277065c019800b262e1a2496b4b23a2123d6c00590af00ba2c8c86e913b222616241a493b6a27742bc7ad91090316345402e8b2321ba4d1c04893212276002c857931b0da62c8c86e86b71eb6442402e818b0ada43dc21c8478a63734548848f5b00161b6c87e84c30b0e4c6c1d58caea68f002c35b883f107a22d448e893910ee1b8c99286892613444c96bc7c322212c8e8848f5b0316345400586db04d22c8c87e84c30b0e32ba917c43325ad34568848f5b00161b6c87581a11a2a10ec984807f245e437414386b700be4db488986d3268d4db67ad805f00164c2e35b930aa68f002c884856d21ee4d1c49b891d107a4db29a3d10924de445432a8647146115b601b93152521001e72f8e5b0aa6001c187856d22214c267ad90eb001642bc02e922f21ba1adc984865c90b3162442c5335a6423d6c07a902526570b44969522f9a2a0204917526f80161b8c9a28689221a444499586ff1052443a68ad1091eb643ac0d090fd00c2345485793b924db02449a193349a2b3d6c87e806100161b6c2619109034249bc2c390dd277a4d1c68a48598682062493688b510b149b6359926ca78310c422753bf840608d232ec2030d6e19729dec2bf00161ad42198f5b00c211a4465895d106e02440019321263e197e89d80db0cbd4eee9a3823ea773002c35a910aa6bb01f41058369048d4d1e16882d326b944ee005934722754ede35b8203046a21e445a926d9272256493653af8016128c105922723fe0cd49d790af116a062c42cc83f10b24c9a9dad1130d661b929d9c6590dcd4ec6372800aa75f256449c800b066a0d8488986b324d90b5602e93ad05aa4e92934d2910dc643dc3449111064e49a28ffc20b23fd2c8e105922706c2444c2c48b22a75b00cc0cb8090a6db4cd40485339907e22d449c8829221e1b3c23c52d78b0e11a2956c5dd120324044ad8914a3ff0d7c913510b907e22d449c86e48d731a2497444718daa4db2042d2d7107d0036956809080174ce4042847b22161b2421d91ff08e2442c3e391110f8a444c3b086b90d8244241019339010a11ec034858906921e844aa8959128622d443a8859046a09249d2907900163d6c03a92de801711c488587c522261ae41a486c100d21f1c8888761221216243d08959116a21640c5815f001a1d4c3ac910f221a1a3c00553a5820e06040af52df83524b7a9c5c59d27154e8e23d9240a3ff47fc85753a1887601fc2d084768d73442c99c86c90876021423d86b921b94e6e034817ea72f185c2bb538fa51a0e224a8c6c9125710ec4954471a672442c364808508f610ec238892b80ea11d2238c92b21ba43ac99c843b010a11ec8858f5b00be09444a8801100fe42bc19e847122261b04884858909324dec0bf90f7222241e434e85998ae21182238c951003e00447ad910b26721b2421d808508f6397c72d9109093243dc34e846108be185c23885990b3a1e942fb84cd0d0511c699c843b2216021423d8470a6f7094402f86c126f5254699c808508f60b3c885492ba2164ce4364843b010a11ec35cc08108e9002e35c86fd0f4225444ac895f116a24ac42c86650016057a99cd38f272e3d6c87e806f204a4ce48855397a1fa02142469108a72b0654187933e9277257c49d538fa1fa021423d910b2212123423f8f5b21ee012c14180a0a6731d4c99c53858d2a157c3b9533f84a20cfc94792a081db008c07652df808e028a455c63b0ca520ee4b788ab077d0b5642b89431075021604282d500ea3d6c03d934088e31b2423842d5810a016488590fd25be4cfc0388073215e437436187c50f8e442488991110b0e4d543b0834905a94d6608381810ab20104091533fa216021496f90fd1eb61f14884911522264dfc2c288cb12ba241c9c252dfa1fa10cc02c90eb25be01c4039806f215e4374812833d0d8644240c6858708d2233c4a1885703b2058296fd0eb21fa01647ad910925be43749379343215d49be2c3926ea5bf4b7c7ad526f886649ba98ec58f06824c72937c25124dd4b7e03c9340a4df1b0c95d80a5867a4d6a042d10b010a3d6c9d580a48afb48749af4285808e027a052c0851eb6442c87e8433014a0a142be809d221200549379359266e437403686c308d223344af88c1274a1f1c888526f810a3d6c88580a5050a15f404e804720f2442487e90af00d6060496f457da1fa02147ad910b014a069c857806b02f24b7a052d0fd21d64cfc93790af0506029404e84b7008e442487b907903324e542be90dca4df01ac9c780a5013a49bc25b8047221243dc83c818d0b0e4e4a9c7c06b0866092413990dd0d860cf49ad8879116a234c234858722114cfe87590fd02f24e3c25b809b221243dc99f81a320f215649ca90dd2736444c3e091150caa444419885790c8e) (ReplayFast.packedGroup 6 0x231c857810b010a01c400590fd2212122c122811302f21ad4219883d04a643ac99b9352907b1ad441e926525d1231e88481870225205e20e91fc8cbb249c4594245a1ba09140429079008e01cc089817908c109169b2811282ff01cc13784708227044c00590fd0d6a10cc0429109091605fc0d481a321d642bc2c3846911a2247443b824521ba0e86129865c848b0214039820b001643f435a84332212122c089817f034642bc2c38469119e250c42b826b07421b541228243066a0b449b0816087430214884800b21fa122c089817f034642bc2c386b5086611a4468891d126e06a48759113129e1b720bfc00b21fa442424580850226011c35a8433102e0e84857858708d22344465891d12ba24dc48385c50aa60a0404e801d028e0c9c0bf43a1902e002c87e91090916021408980470d6a10cc038810b266e11a4465895d120e17142a981470742027242cc5e10b45205e40b800b21fa442424586b5086643ac1298859215e161c95d865c90b343ac87e91090016122c40b8253010a044c35a8071021620f44ae89310dc920f6101843310e2232c11a8469066a15fc0b94817a1ba02140398817022520961ab83d8902f011c230c26b0139113601e80c30899044e884846121ba044c83c90fd010a209485781a7102d2096005848b0d6a10cc2c384691196233c4ae8943120e215c2e293a50ab60d249844817801643f4884848b022641e404286db00e2205c88987c32222156c140882500960272412c4bb0af22d7a40bc00b09164e623cec4330082157c227855da67a231a230c11320f2002c87e86b5010a01cc137847122264424245858526aa2344467891d128624dc4ab885708c20cd41af93a5215d1186042826f00e611c4889820b00160914368910f222a200c36e865b0f3905fe88886890db9047631e8816822741e400590fd0d6a43ac884846121ba094c0bf90eb00161ad4884848b04a61b940059109091624d44a1890b010a01c483c910b00161ad4219893112ba094c101887104660afc49a8943115224cc4af8825222a10a41c592dd0226047481292b7001d118687e855d001643ac884848b20f21ad42198085041601cc42c90af020e161c41e84692226232c46786d512ba250c48388570b8a4e942a9855b0ab20cd488890f7048a1a9c21c804b0136118242cc08500e643f4005910909161ad442c824906d2444c2c2935511a2247449b895712020cd43d0865b0db92406042824900e6082c9dd90fc90b30214039800b2212122c35a885906d2444c9aa88d1123a24dc372455da21243ac83c800b0d6a240486e82530aba05fe857858702fd1576005910921d6240486e82530aba445432a86471649157600586b520f2122c875890121ba094c68a90f71eb6257448389310dc61a142ae85532217172432391148abb021402584390aba11827adc20300161ad42198871119608d423483350afe05c2480c00b091641e435a8433010a082c039890122261b547ad90af0b0e11a446888cf123a250c49b8857274a0cd4122824927613d6e83c890122260214039826b06d13456020929124360d8a480c00b091602142c293551196257448385c50aa6156c2ac911121ee1a9c21c804b08c202140258073013a157696c80848aab010421989331262257c4ae88c11196113422784690aba155431684c90bba24042ca4b2384a64a8455bd2ab0dc5286604e88f58026039a1b4c20b06d248f242cc26b010920f6219931c810b3d6c005808504aa43749a0865f85a203a22ccc20b06c21b54120456d841609141218357059911c61058470810b3d6c005808509464422277c95905ab1e8432d86de848f24840aec96511e902167ad824721ba017c005824721ba1adc16a843b010a44247ad859920f20574857859b0b3e15b487b84ef126e247441e819d24d915b6005819d0ad9057612390dd00161adc372800b1eb64424042824721ba1adc0c582030afe24c449b895d123a2154438883d0466024415f80032642197c0ae45999eb6442412390dd00161adc88593ac848f0b5412380850afe44247ad8269275d0d8e218868b26510b56042857f22123d6c00586db21fa130c21986b500c211a446888cb123a257449b88370d724eb4888907925d24a4434290f7087201542cc42479eb6091c02c805f00b6437481282d101f64b4c7e94247a1d60d8c21d91091eb606840058085048e0b542cd85a10b3e444c359856d21ee13bc49b891d107a49b2277c0550016397c72d86e3268a1a14344910d222215c423184f909dd0b568758363001644240428f5b0db642bc42c911305aa11b404090dd050e4da43d98c9c85ab0214005910921d60d8c7ad90af10b2444c16a86d30876068450c93b3001615b493790f69433002c7ad9109215e0684498893712ba2474438883d0cba024499a90dc85ab43ac00586db0416437414393690f662862123d0eb06c644247ad800b010a41e49d6883f116a24e412385a12769091e042857f22123d6c87581a1001641e49d6883712ba215441e891d10ee0d8c85788590cba0b54083911321ba0cd40ae820b0102091c168936086c744247ad81a1001602142bf86db21fa130c21986b500c211a42b688d1119643dc48e895d126e20dc371934501221a14886924f264102168848f5b00163454591808522261acc1b181a50216))) (q (q (ReplayFast.packedGroup 6 0x73e0de81ce83a306f40e841d7837a075a114c2090451089e10482268447082411142258412089211fc20b047d117621c845c88c710e423144738fc61c1a22fc7dd0ff5116e3ee87f8889f1f743fb443f887611da17ec20f05f90da621f85508443082411042858fba1ffa137c3eb23e509b621c845e839310e422d416d80fa0da20b0c6d32741056e03c826c823f107c3c64113810248b2056c43924a90216279845e800f001c87e811300da4374056808500ce409403882d101d5002e13580a0800f001c04280ad001609bc97190ea801702b40058249010a4424003817900e2064c0b0400b8016021408f84ab21ee442423d90dd0d6e001c0bc80ad00e2345483c804702da056c875416da212067c003411fa1ba001c21d8085015a01c423984750b36167c33b86670d9e4424887819f21d6047c12492df26ed047e00586b7000e05e421d8085015a01c408f902502da43dc24b92911a2a24cc83c895f008e042c46081c9005905b6003843b010a02b40388e5b1cbe012c22f85ab0c2e17dc267819326ae00b2003c16d010a02b4038923f02da021405680710016437435b9109000e43ac0d38479089e43dc24b8d15050a41e2227c085015a069c038804b02b5047e04280ad034e002c35b820300e20194162823310f222d449c929121ee012c14080a2800f02b40b6808500e2442400590dd0d6e094c22784ef21ba05b421d8085015a01c423993690016094c884811f015a02140d1907902da10ec038847302ca11d433386770b3e012c2d5845f005a133c00344efa1ba05b421d8085015a01c423993690016094c2bf927722261adc9508879116a24e42774479810a02b40d380711cb6002c12480a325be012c022907921ee3f4c2ac8497038a2d7c94f8af0889f027c025804721ee41e41c7c4971a29047e87b8497023d08d60d3828124f905b604280ad221208d486e826f21d60e3c0d1810b008e1b5c0b6800b095643dc345847b087601c493b8479222615fc359844f0dc6208c49a838712860bfc485925b028d113e042838f015a01c402381a30b0109be13791fe871f0214884823521ba1b5c00584ab21ee11ec21d80ad00e241e42ac82451182257c48484f8846b002c35b816d010a12ac87b868b221211ec056811f24ee444c11a80470216113c1c7857f0012154c2ab814722220bfc19390eb04a6208c1c3438f815a042c042804702da002c25590f70d1611ec0388173013a0924371924d126a154c4a1814711520bfc1c7838721d5113e0428047015a047c005868b00e216040e3423580161adc04284ab21ee1a2c884847b068e41e20e3c6b704062adc11a416d8016021425590f7221211ec0568071066a071c86e93a90492026c93b91130d6634540b69078838f11ec0429109095643dc00580ad24ee444c08f833f21d61adc19a868b00e2113c83c80470216498c2bf85830dc624d44a1890b0b8a154c2ab81c68b0702140568071008e1606124809c889f11ec0429109095643dc00586b706c71a2c1a3c55d0489047e00586b7015a02140d181a720f243ac1298d14815b021405690af023e018c812806b21fa1b5c1a1c073041609ac1688242823f047c04280ad00e6044c46386d727450b563d987ce823f44248578187001642bc08f80ad010a01cc03590fd0dae05fc88985890d66490423d84ab21ee1a2c36e89351286242c9c1411fa15e061c8578085015a05fc889858904de082c0899227066a01cc08f890f08f612ac87b939302c32d1483c411f815a0214137820b0226489c19a80730dae05fc88990af0b12002c0d4907910e243dc2559240815b42bc8848187010a42bc86e8161023e41e402380ad00d2044c03a815a83930214023800b0d1610c401180b11fa600f422793330aa6071e9a7911082b70a0404e411f80d2044c0429109015a01d4042828106c60272056c00b00d2044c04282d5095643dc218847b221201d41018e5d1cb206a483c81070ab2091402088bf118a25744a1882110aa2144007811f015207240e380ad01ca4092057c075246102b603481d9261e02bc056815b0b0616041a183470afb17741df865d12310b56884808505aa06a483c836300d2044c03a828101410d8e042804b008a0d8c87b857d1fa50d8e042800b005e012c87b849706c50b560428069022601d416a834922261b4c92042d580d2044c88488cb010a01d400586b7121e09249868879116a24e44ac924100161b4c16a9112921f044c465808500ea002c96f80a320f2012c87b887188621a2c24b84a890af10ec2bf847282c342bc86e80690226002c87588c704a60cf423d930d10e221d44ae8943114a215c884818d0712232c0f58160919710ec465808492034c8c98648c7a21242bc089843b010a002c875818d118e437410186b704a60cf49828879116a243c49c92910dc643dc34284ab0b56154c2e288cb8afe16241b99112918f021408980750dae4904005820b02261b5c042807504d6090c169910f0d620b448129227066a442485790eb031a12ac87b868b118e444c2c481d902c2215c4a189350db9231e10581130dae021403a826b244e10ec9b844f9a6fa1712122c04106c5050e36792408227044c8849377010a231c857800b022605e472d80470216091434286890d0e1a2c888910d21ee15c421c814308c613e427d91f4848b) (ReplayFast.packedGroup 6 0x41493491be820b23848da806f095e04140aa80a091c349f435a9105253248bc93990d6820b0ad4807803d24fa05e408288e1215209142ac88c512a64d32470c68b24fa06a4085917f21ae1b8c4989299245e46d425788e124da455a93ec06f013a027c141826b23a2455c15a81550d6e403c011926f126624c49148f5b12ae46d425791bea4e33d6c45f4155856a403c13591570d6e05548df8957245224cc9374155856a403c135828104ee449401d868d22ae45fc0379271095e026c8da806d220a055441e90d6a4e31a3435b809f24da42a492b8582a4db068c86b806921ef0cf487b444d80761a348ab86b712b224cc914886b089a4a5a15ac04501620ad48df927124da09ac140827722ae449435b927d233e124c93f527da4fa12748e5527d8d1a1adc8bf806f0dc224cc498893510d63d6c9308583236a42a42558b23013e47540bc81a3061a0e1c19e90d6a4db49c4058804500de028423d927d224a1a34936919f095646d435a86e112623d6c8ab929385a2038a936d27d224a01bc02280a108f649c415a91bf24da49fc8ab86af068549f60378045014211ec93882b5237e02c415880d5044a199c22a8343233e49b48ab527181620114037824924e2027489282b125e60354068927b82660fdc30f91d8856b02c4022806f056a092404e9271224a0ac497980d501a204cc1fb84f523b149c6037824f24f50ad6058806f24e2474c358804524fa028413b91252526467c21c808509e619bc98892c508ba00b415a92cea52749fc945c497239549fe021868d0dc224cc914886b25364a5c2698297262149f6058806f08f612bc25a91b5233e44147ad927ba656455a882c68b220949d60d4917ea4e7068c1c790a8a4e30b5c073526f84ee449434686e2a4db1adc936809d12b224cc498922923da472c12290a90352068c8bf913b21ad49b6022926992ba403a932d06d01f246fa931c959233d48fe35b82550465141e02f82552759140628085e30a0d43768f68f5b0f1a008c86e41558d8601b4101843323da4a647ad878d08d202a40aa87fea42701049094f5b8d8601b48f693910465397e72f85871eb525764ae8956a3b71a2c8ed522f80d648ba380c76126661e8442a88c4855b0ab4380923ea4bf0bcc195525b8daa090a92ac2930d05493e2b88462a49b1c1491fc0b305291b9e37390aca47b17a42ba522d8c3e3f4a913c4d72529487e2ac81810b89484e2ac844aa41f107c1ec51fd8d161b728fac613089d47ce34386dca3b715744ab513b80d20e8288dc9330db9445620c842ea2274e7c12251118d9e48c2887c60f0ae9443691489330cb1442e19a81c6a213487c224510592624ba287ec9370cb143de34581c6a1d748a44999290a1bb0cd40b950b58d121b8a4abc03d12ad42c634a93c09ab342c4633814f1ab142c60a98151189542be1e08374a0f31a7413646538bd6194a812c6b70d8644027e9c3f123b13d6e2c7911a9cbf42c42c290b49cbb09cc72dc0730141396630f81d097c315d42f884fe96bf09ac03989388dcf161c2c491048dcb01ac2c386b508d2233c92386450b8d196637386590dc92d1649886dc801701cc0054b238ae247c24b7c075248515b603a856c92cb133c05c400f8666003a4afc41d2425257690d895892b725643458041126648a49e049598d161b824abc4d925291d963e987650fa12556351826c929f0cd43df49478c2a07424a2c0f901fe3eda48dc007123643fc2439116928717a42bb493985a624be3688242925b1a2c97449278d0e1b7a492c953001d24760ef8be092371274242910092331b5c21f456d8d9210fa254c181095103ae03b80ea84d309a42b6491780d64c7a48ac6b72601244e2479316825b0824096444d88621132488c6b71645243e02f933e921b064c9af490b84a64d42477c3e925dd238e02b925e810b10e404248e180f2002a35cc48b0d71237619f937a91b3017c9ca48d188664c62052c06d0149232e1009272918f07ec96448c18fae4a2a3c8c7dd0f211ff63fe84ea81b3149406c48bd8c3e483a3f8c7d70fe1085e1008216839706dc0e5444988621122225c43108951146218845083b706e40ed422f840608ba234c43308d108ce10182328463080c118480d8fb22032404c7d910111fb63eb87ec8fdf1f5c3f7480b8fb2202a122c4970489042645e810890cf22f44334849917a2122411c927104522d649389249167249c47748b1924e238a41fc8b5107d1fee48e87fa915f247448648ad923a2342454c94511c1227e4a288d8908b2514422476392b61d8a44cc95b113121f64ad887c90432594410480f92ca203a43cc96511b9209e4b7882690e325bc44f4855928625523ffc95d0ffd1d8e4a387628ccb24bc3324851925a19922eec91b0bb9212e48a85dc9057245c2ee482792221772411c9190bb9208648985dc877f22cc1df4815915e0efa409c8b1077d203e45683be8213212c084400f904e003a3ffc821001d1fee415800e8ff306f494f47f78d9e4c0a3c6c06d26b50dce21d83728ed712349bf470784124b9232ec7e12585085634982148b571f7493f458384b24a4a2c0c43924f5154621c927489f301f493844ef837a476a087c1bf021d13463f0876a852b083414a44798fbe203a23bc7df102511d63ef88148487082c12142418416090221ec43d09a1)) (q (ReplayFast.packedGroup 6 0x403c0078fad06ae46d448a891781de41b248ac00f1f5a24348e8875d01fa46fa486c07b0492003c7d6825522ae0b441adc6d704850d5e124800f1f5a3bd47788509237e144c836875d23a2095412e825b22ae45fc892807905a208fc121835706b6199c113822506420aa41ec40bd801e3eb405e9125049a455c12d91d1001e3eb4166c15b01ea41b205ec249001e3eb4486917f017a455c12a82cc921b09240078fad04ba0b368e882b1057102f61248ef51de202f2134c51320d902f605e82b1044a4bcc3338669063609a4166801b04820a541ad83d8817b0c8405e481780820c2c10b47ff80d20cf49df46e58aca197e47b884a8adf1aa411344a98bbe169a230c165021d028e03881a70145019e13f804900e6019a15cc69f044908d62f4864e840315649e041558616160c933838a817b0ae411040678d961a7c9ba8243044e205c11240638d56089a007c0bd20da019c854815522ae01cc135800f08f608d422580a1014e467c0248045224a403c10080ab239611fc8da93a9123205ac1cd90d722fe018c185865e801f05548ab8b5f23a602f4836800f0add112e02584b501410b063558224801f05548ab8b5f23a609ac03980672152003c8078045014212ac258919f239647443588362801f05548ab826b27520cd40398067215202f483680ab007208d425789190142029c2bf804b009205e40b5919f224a435c218820100c6041c007815e846b02f483691bf046a055605e906d058247440aa84b909621b920c0c2b1044905560aa807108c202f483680a1008a1ffa0aac2c123a2435c22580672152472c0c0810702aa02f483686c30b0e076448b42c188c2472c0aa8067215202f435b82c104a6093c8bf912504f601248ea855b095246d442690d703022386917858710d34974467484d80e2069c04e44a980ea12a405042c18d6e11848e58155017a41b403390a905824494024838f233e1aac11282b10ffd0b0635b80651dde3bcc01f868d109a232c10b83e3060a1b8c49891ed277e08cc20582c50582474c41d875510fe46fc07f82a4909b1adc92b46e58dca46d241ec04904411ffe078900e82ab11ec05e906d00ca019c85491cb02aa474424586b7092e46d48cf807500960284124828104ee45fc892858310d247b411982c50286474a0aac1550eba46fa32fc0410862041c49293588adf144c8da446180ce42a41248283050209dc8e8917f224a1adc346856e80cf019c8e543a180e61182033c047017a41b41d090d700e2068c085865f236a019c04f809d08f60924141826b04ee47448ab91250d1a20f2372c50b237d197e03880bd013e12a62579264874305548df83a10eba47421d0c3a1236a161c0a685a902aa46fc05e906d03b2122c35a922f115a24dc63384b523fa467a1d0c155237e02f483681d900c6011c03a84af01420924141826b050209dc8e8915722fe44941d0833d122a1a344398003038e21ac24b8217233e0c3459191d4889b01d425880a0889746d415ac075275508d68ab8b5f0a1a474a0aac0bd01f241b205ec06f017a09240aa919f24d2474415a8ca1201d03ae16880ea82ab02f4124806f02aa11ec226917f0952455c32f809d0352069c85491cb21ae112c4668235118a254c486900f056a474425891b50d8648ba11ac44d22fe01bc05e82490cbe02740d490a923961564020815508f609149e091d10d3208d4892444b889a45fc03780bd0492197c04e81a721ae472c0d490a902aa11ec914884f08962434807465f8952455c0aa80bd00de004c0249125049e474425884b9236a46fc28480e705ae474a254c44d22fe055423d80bd049201bc0ad834305a2474436b823f0d1646d419a835f21ae28640358431035242a48e585870951113605e844d224a08d48e882530cbe455a11ac0bd049201240aa84b90d3e46fc11282b111c1055605e824900de02840178049008e011489290a9201e1a640aa823522fe113612c824b23a2056c8ab4235846a472c86b8559121a48749e0415580de4a2c8e891cb092211fc8df84ad236902f605e828323a205548cf928b02aa467c05e8277224a0a0c8e882b5201e09ac2264155817a09dc892828323a21a340aa828122fe09ac8ab806f0dca11ec04d84ab236a49bc03681c712620cf47ad90d7004620f2372c04b017a09dc892828323a20ad4807803b0d1a0a048bf826b22ae01bc04f86e521522c8c0d191d521ae0c34034821723de0e82372c0bd050245fc14191d104ee449434681550adf160c082c86b12661b7a05ec06f23961b94854910523a2056c8ab9269233e01042ac8105002601240229125201e1a6493680a702f202f48bf830b042e21b44a981c5024902f634c8559008210c4101823521ae041c034890d109a15bc4a987ff10de231494b80bd08a149b6037847b09624f0493891b4820b01bc050847b020949a602584b70141441615a900f02aa472c37290a900de0e3c8cf8ca18096028425a80ff237d1b9603780470142027423d81790346041486b919f096a12ac25b91bf236a1b948e8410580de49f408291d102b60a0c8ab80a1096212e48da91cb220a02c47ad88bf089642a40d190d70b52161c93a837706e20cf4650444b8082156422593c109a61a6498882b1224944168df88e181fe403a082c155020a472a0aac6af0d6e0d0c8ab4105856a) (q (ReplayFast.packedGroup 6 0xffc915871302954e4638586090fe14e1e1ff922a917722ec60b48c18c12230245dc61507be4aac32a865118ce148429d86230c76318c63680c309921f64204938718d61824385881b09ce10ac45d88e4a70f18541ff91d903a6117c9bf811118ca1db4301854309ce236c46f882711320eec18b538387fe074a9bfc70924554df6152831726c32264441506f9102225c837535f8e8a4bda9a8c4c909cd4cf61448c2aa0df0a941dc83168e4323dc2b247178e421c5c3414d4f8812202254acd4f152a41bc0ff8c68a0df2a548378c6d1a9e18ec328861503ea2e22837cd4f152a41bc40e881b18d24d1c635506f952a4cf463482dd185619543aa80e901be1ce4837533d83fe353e54a82e518a932961f2876f0fd90fbe1f79328952b0794172933d03d62d4c9a7935f246e35bc06783fb152a2a4430a935323b204440998d3126c235d49be8d7102d206cc03a8093194a1dbc9c38d4f06f64d429bec76f0fae4dee2a186311ada180c0dc86550ca2148431d8d7701ba132420a88270bba20ac4798867106215940ed85870a2d4d1e1fe9346a6ef17ac28153718d464cc29b6c3e1108e1fb299ec1eb26794da621591fb0fdd4d861fd9346a6b71e6c1a7533da67a0b940f28b53074634c49a793610eda4da46ba876f26b54da61fe861308bd4d9693f84e0a6c34d841fd935ea6c34d3c9b093471ae94d861bb83a31a624d3c9a8935b9ade48dc9af535187ca0bb49a88317112a21749ad935f83be2f429adc40d0c2a4aac3288d710c46056406e81daa6b304e42bb53538c2a4d4a9abc63b0ca14d4e27791d9009a031c093802ca6a3044408d8bd107f6476430a934f83da35ca9a6c8a110c14d1e3099316a6871a9c13653418da2090299ec2e503ca07ac99e8b52a67f152c087533d8736353a99cc34b03b20b1a986c63526194cde20d863b085e1f0c23b5335875210ba48ec1ed12394ca690c8621056e48aa990c133065d4c7e2a385a4869b08b41a6531d8c264aaa98dc4c90a354c6609c832ea62f1c94915530f92d622d4325530d81c2076a984c1eb03f22c2a982c417072e10ba980c413082a30aa977c6d32605163607086350fb21ce428d88e911e220c4410886712ea076c2c6880ca5cb18cc26492e290171ce440551eb8c6a056423391eb03b54b7696e8514a5c7202c476851aa5bb23b440652d7827e4762967c78508bd4b2647b8560a5871e0c22f52bf8c2a3f4a95dc79b10114ade176883aa55718e432852a987c6180c062811b03954a7e3078650a5271b2c1204893912623c2945c6d3125549fe458896aa4fb1aa4111527592d222a4273495580aa2552939c1c5212949c60298220a4df10540ed8809029a1e541b750118e164042936c69f0445499e30a9222a4cb499c12e825904a63c649328f1aa4cf3c7412d8255204240cc932c2230442199c0088242a4c718540ea525d80fe490a85bc417072a10ba412c41d104a0b627a2d0b724ba01b40358f44a4bb42dc7b380691e9142de02e805f00c242da92cc05f091a1b0c04892a908d148762ac85c9248e01044628200a3ff06642ac804124424f028eac69f23a70124112456d896215b248bcef1061a245a8e8c6c3046515f62a1857ca397043417e47058e0a0f62076c07701da05da8dfc289236b203c44682c886af18ec23b400f86ae003a006c0370342003499950b18abe42c28cfc0371225455e418882aa24b1adc37150fd8afe4c0a86bc83b10fe0a92854c03309320802836c04f0449003e8df8755001d1446355851084fb014c13e500f8022089a3b3c76705f93eb603e835f26e93bce02986a90652089a777c8ff0b212456028845c921b1aac02b84628e0b1c1414a48e3806e0242469d31321f9232e0858323028d098e13191fe8aab09d419282268a23015c99840bda4364a6a007c00f121a403a007c91523a2003c7d680bd0946472a05ec0bd236a1444836807b257d144600780f51f590b36162923e825b04b40684269894e021205ec00f1f5a01848e9891523a21ac405e8eef1de609a40178051009a467c854868b0dc2256c49b8559262615540bec17d012109a68e9826923a624548e886b1001e3eb405882cd237e234c2888035006e00cc892919f215213cc96288e3239601dc91790d68a23474c0078fad00c224548e886b111a614442878469059a46fc05d80bd1dde3bcc8ab90a9031e024441c922910d647548cf84f3258a4b4414b83fb11964764892861b0d56118a8abc8d30162455c8e551d58d1648728abc00f1f5a01848e9891523a21ac405e819d245e024486b8837262601dc08589371eb6455c105802d0872498a469c2cd237e003c7d68061017a234c456883f126e4754048819d2395475648a91d1017a003c7d68035006e00cc892919f21521aac27984630ae2472c35c91d4a4af1a74259808496470154591408580a2021290ed3c12536180c2a191fd89ce47be454882a84fb09f434f917f8646089a882c08124b13bc61868ef09deb01fc1674ef18d2e085a650c4cd08e5254e179836e922b1d7448a4917a4ce0e1a48ad1bf06af003c0808fac859b14248e940bda3a6003c7d680bd06ae4744486900f009e449412682cd22ad243600780fb1f590d5e0088013001e3eb412a825b22ae4494027900f06ae46d4289929320d90d5e0078fad121a245a05ed1d3017a) (ReplayFast.packedGroup 6 0x35dc31b84150fb2336c0dc8521255635c429d92651ada236c45480dd0992182442e88e70a2e20ac2c581daa4cb148429d8d6d01861c2c3049350846f08dc1b84e5b8e8a396a90ac1eb0395479609a8574a05705a40d94e5b884211d26cfc61523ed356e0998be29157184c4554be387fe47625e8c3ff17a248625efc61326ae35dc3ec865126f618e46b84bd189ee16aa5dcc0e117371ce416449fb83be07ac5e8491d93f60ea454a81cb13f624745dc83ed07e20b9c1708e5b173619543aa875d01d213ac6cf8be29737077c5cd4bb98396077c5dc4bc988364c025dcc9fb2056356c54a81cb123a0b9c5d48b9b05c242dc9808bb91792100420d8289045a2f8c06d82c70c6e224443281db02b22f7c39c933ca0d721c444a503b8c2648aa815c9fb2056106c99a502b952a072c4fd8d5b123a0b9c17083a9266a1954200853b0eaa1d6c3ae80e901ae1f4431a879517c6396c39c80e11b3e41ac7e38d990536323272dc2e103be2ee26cfc0e10e7241a4822825304b2499481d902b0092396a5f1d21517c5366639c91e51019356e54a81cb13f62474173861523b2049c098926707524aac32a90b70a76035400d80a11a7f05dc0d9491d923a0fc469f81ed19d134fe1738d5b017634fc0e74d5b85ce4e8c8ec86210c3e07b46588d9f1b320b841f4870b1a2e42dc208828901b6356c152822d10fe222c16353a385ce34fe0988133044207b41d48cb11a7e0b841f182131a2e42dc1448d5b05da08b472bc37b1027395c40953a18daa0902477c28911dd4e7e3b78316a733153c087533787e6184c99b845ea72b0fcc85b5393911621fa9bfc41910b70ea442d535b87e648aa99ec6390c6e10541648891111e21944ba81db101a05343ca86510bc2169a5c4c637082a1e6c5c453398c2a4d5a980c3ed073a10ba963c079047d1c863908966a553226418a51f9883610ba8efc63d250d368e09981ce9ab31a941124c4b8592224c28d4c0187b20bac14490d69713056440691df03b52d8e41d887f05412d861cf842e969701f411f4b3787c60bb41bd821306264d841534b298d4a088a578c7ad08ed27ee0e589fb07e207940ef8af0963f08b44094b0b8fb21f5c6d14813881a06e440949fb839607b44fd4813902a204c450888f267127ee98282e103962a540f281df16522cdc5a58b6315e2104406d82890c2a4aac5b0863502b2076c1738863163e223c213c22d058d072e2138c5513f6072c58582e7180207c41c08b891896305e1f89304839727ec1bb81cb18d6109c62a8a95182e35641708c2b23f210bc20d8c6d103231a432a853b0eaa1d6c63180e90e16037c39c906aa3f3109c62a82e7152a305c1708c2b051230040e58c6b07d20fc41f68b89187607dc05f821318d20a7c4438655116214ec9548c629ab32a5460b81cb18d6109c62a8d5918d20b84615828911de41bc6314d5982f227ec54a8c17039631ac2138c5505c20b9c6158c0103ee0a245c488ef07e2318c30f91f906f64c1462549fb952a109c62a81cb18d627ec5858d5918d20ea417082e7185630040fb8b8907e210bc85b841b189631b41168819226608fc03980791ef203d48235217a42e0c526accb0b0752305c1708d59038602fc61580e901be3ee406b906f8a7619526acc2e718020b846158c171712185493391f905fe084c07492f301be40824fdc42718aa05e44fd82e105ce029c6158c01011203a406f8f1c93f72a5460b81cb18d60fa42138c55072e0e7c1d38c4b187630044fd82ed04260c4c44a889b10e222a46ac81fb18d1356662582ed2552318c308906f255631b46338d59081e4d6a954c70b0c12195429084c90186139a837c53b0c2222aa632c60f255527ee088811502322e2463283f1258d22ee08881ce90b70fc421741cb952a305c0e583e717120f8c61d8621084e31543fec3f3259d1e4635486a50509072e0e5842718aa17661f981f38e4616aa0e5c42718aa0fcc4fd89f718c6072c4b881f318d21ff43098c6d260a4aac6258c670c5e1e6c1708c2b26021ce440641f38bb218840f945d9952a305c2138c5507e617f43c88c6510b631b43ec93051896103c0fd8b0b075210bc20c8c2b051222ec915845f0e121db43c2933d187621fc441888705da20ec47b88b10bb606dc2ec84e7171219148ec81110ac9216e2138c5507e6106c21783a903f62c2a1d2c61907491e4630c842718aa0e961f992c28397109c62a83f303961c2491586130c4231a40f9c1f71711072e440885b152a305c45d842718aa0fcc99e81cb08be184c310861918d22e2463281f325522c2c1ce8c3a83972a5460b842718aa0fcc44088bb267a225c3b683a51616072c309862118d207cc5c441cb952a305c45d842718aa0fcc0e5879118d122ee05d80c524322e223c8c76d112e22042138c55152a305c99e8377074a2c2c0f98b8923b20444193906f1875072e3b688971102216c1f9937f11762e24062860b03964cf41d28b0b022a045c61d879118c90e961bb90b7073a0e946258c3b18020bb41098314a67b10bc20c933d054922ee1f9937f243202ec43c878318ca180c32a852126a1109e54a8c1713f627dc1ef930903ea05e40ff8b8918d218548fc88bb06ee10a4213838306f23004625935718da1be432a86510fa21f4c29d86230f2a1ec43b68c63101225c44b1939118d6))))) (q (q (q (ReplayFast.packedGroup 6 0xa247b6547d854a435c44385db1162139aa3dc22b06d951e64458b9aa8ef0a2414f54758dee1f4aa39c73125ed2e6e20980df17353db61f492d725da50027b2cf651eaa09647b654718e822042a37c5f30bca15d205ec4df017951b636a87caa5c718cc971546b8dd21f42a16c54d0f4a1deca164f518f36054c7a854698bca4ff2a33c4811f11519622191989e5f3c9c7974f2b92c225b495d4f25808a027a78ecf191e3a09647924a1980de286247ac06f11ea0282793cf2b0fce3c9aa31c699243951868998f7104ae439aa2fd34127422042a2ec07324b5516e0399374a40711ec3714b458aae458a3ccc5b124050b2e39c82ca827f186c09f47978f2e1e644948b44a8b34e84089823f00fa16a2165c0df05950d460a9879b06a15136a268d66a8af1e149c35445910e14c4a2254558f1604e419854538dee130aa28c725275d513e108832c857b0f2c15e544d998e08b4692480b8c66202aa25c6fb0fa511b63bd87da824b05a423685a8824304940018120a893119c3b35447829a0dba9bbc5df26ed0a3e3f1828f07b1511622188b109c9510e03780a0a88308b4819543f8a56119c28b543d836a06bc03880a0a877151c97d4355858e0ee41aa5439a28e433c19e9172a86f2304a1ad27f281d50ce969801125a150c603e8242920b2414388540f8c121c2ca07473b8e764fc24adc55f12b54956202840718650f4e22a80ae879f0f3c1e283d324a950be30287f0a85b0bdc268494d929a42c2a15c32d065e50a60298224948f291c5258682823b1eac08e54278f121f2a3dcc28907d2182438580c32802221c45893508f6b1ee43da5425815e004402592310985507e8ec941f03a94956906925507b1508e2038403189d508602782b880f301e4238541f809a0352a0ed2b90d06009c0734941887210ec25d473b9262250439d541b80a2118aa0cc02302e502be26280af0975505e039823ea82b114c27e541388a615e218dc31b07b104fe09f81d6a8231d2434147b58f6a1a0aa07c0c326a3149c9a854018e165002a06c28f1941502e44293a28303013c0c0524f87ee493aa04c1390af1501e3419403280b08f41b654038f4e1ec4341540181860a929ffc8b1110d4ff61fb91d8a7f71cfc3a18682a3d710348f5412d80ae04b21a9c48106a54fd625193f4838312640e053d78d6e4f5a9dec05f2779444e24b911287631a9c1d853f18d6247ca9e2c68927891a5e34b93f0a6530fcc99a53218a8e47928f1c63323c51f6e1fb93208a0f0ff499442cd8946141a100c05f059906ee0208200821306ec08447638fb61d8a9a9c63726a54aee20792baa75f0fe49d7532b80f24caa9f7c6a927dd474603691d08e3f1aa438f4ca58c0a32929c8c49926c542c602090b0a5af0fa49c8524f8c364b5a468c06b11a122f60de88bc863f0fc40e9410d863e04328eac6a7249d0b0602b82c0a0770fcc81d427f84fe475248cc08112311c1e02b8706a7f307549da80d4a6a7105440452bb8c5e4aea6fac63b083e11da6f9c6110a7619321d8c1c90c3e0ec2091c3fb26a502ae6fa8df30bed00e6055803902454fde26486030bb94d663c59358a75f1e1422d501b8b0a406a396c7ab0f9916ae39685aaa70310843a28810a5d31ea49c043b7809209dc9f04353806e1a2c48986b50d164ba401b8933126248a494c93c10b624f2a1a8c353076e0d4239dc6fd0e750ed61da83b310551d9e3168543275e164a086c10d0ecd48fe02f923ea7eb1a2c2ae9362a49f01549274951896e25429f9c0710216068c0b953f18622085a9f7c2750e3d2ade55b8232a78f0cf40e34e198a16386294bc0430d324a5a133c26705754ae601092b8896712cc9e341c1832e070240bc699102d4fb6345929aa7d7129c27880ac8577013c15d53e980a64f829f3c05727c14e164a58772929b25349c253e582d606ba15dc6a5057608924e7c9cf03be28229f1c1bd0cad4f861598d588aab1aa42aa53df808a02829eec2d701d14f6e2aa822727b30c8c2bb53d78d0e0954370435b81020d6a492c4710b4d048e4928122a7ab062c2c39258a7871a8c02584b527854f4e240892c92bb1ad4243895ca7a31ddc22f53cf8eee13429d9c05327654f3600c8682a797018423453c9865205229e3c6a327854f1635986e2a78713c413653bd84a206840484d9b9006366a9ddc6710e5d4ee6499847b0cb14ede26f849b253521a62c2886926a94e960ff93a48e3f0c9411147158e2a1c7c341537b87fe18849bd922b0eee1e3a9dad219009a2f8a9d9c32924291e3e38e87130d051dfe3bf878f0d05478e14480df23c54ec690c862107fe47640268463259a1c7414253af8a2e4eae4188902a3c7104c39c91e287631a9c5919331019a075a153c5f10bd6169a151c2a707620a8a9d2c1f703da2e1a9a7d1911f2e120c8d15309892a124c7d5491da3263e1c250919c8b17186c48e41cb8b164c240e5491d8f064dea0e5c91d0b16072c0f28b52a4eb182493a93908b1724740e5858b03d64d3a5f1c62117c54e8e1ef89faa70f18849bdc3ff08bd4cf636d87cea4cb18849c352158d5208a26adc6211ab5368e2108d778f5618f423b4bdf826a1fe254ac3f71b4527ee14482a48b1724740e58a9513f6485430a858b07fe48645f181d32456117c08886551ade13dc3b68bde8b1719546ba861526ae) (ReplayFast.packedGroup 6 0x1f148b191790d8e11ecac15589a2ca11fc8ad5587a32611fc8d25579aaf23e92ac2d1ab02c24ea4869833d229d2d165a29184ab0711fc24c8f79125645b2ac0c24b1ed155fe31c931ea71b54a49c65109aaaa4f7a2e2d1090b8955f600391c1061a45caabdc9190f664ea2abcd11d04ae45e2196c3ed065a10baabbc60f0ae655d62f48650aae7119c87f557187e6116aab7c61503ad478630791e0aadb0ea4a3a531985e60e4498c556b8e465322ab4c3790855559e2108810aacb1bb425d5563994a1dbc390550b882a076a78ecf1d2a15403e120823f0cce403aab0c2210446004433393748fb70e743ed51e58c364792395c3fd0e5552be20694ae9017104c4054697807e1a5aa34c035000d49be31b926ea1bb01dc86e458d882a1632071c07701c50c6e0de832328d20c6aaafcf7f09263e7aaaec3e90fd9556e314862b1819515662492bb18c12b2e1d1945488c316cc2dc8aca825304a4230505d8d4e118a796c10101f23cb27cdcf9b01ea4172aacc1110355555e21183d8aaab006c00880d0aaa71b5c341555180a209b2351c4fb0d45553e0b685a2aa8755047bf95431f3d55362f885e30aed0cb61e483c10659552e0619274aa93008c00a80d4850b1884142413f87ee04faaa3c49b231d5506aa091950906469aaa2d5411efe550e2408f8aaa83123c24d9188aa7f17f42fd8d78aa7b1a9439744618a9e1182a9dc0ad039216043538330aa73188490c80b127f11a6e34d869f06592ba60fd81f715d154de09d845caa6b07dc0f68b7caa6707ec0f68afe82770fdc09d8051039d506e30e84fca7771c743918462a41f03045bf512f84da005c34150e1983a320c3858c7088c30bd423050df8cce4eea7bbd1a12372123c7ca46a38d46506a7b5c075009202827b2c0c3017e2e2a190c04928850c6e190831a9ebf1f7c179920e9eaf3d7c7b58f57049e096c7b24f6b9ebe09741298f649eaf3d5c12a90d89ebf3d7c7b5824b04ae3d927b5d12f049a3dda7afd0ef21c209447af4f5daa663d74127825b1ed53d767ae825521bd54ce88b8f9f049a4522a98c1ff03da2ffaa97c8ef18290d36205834caa5b1904940410f8bc2043aa95c6250b21506600d9418a4eb1c2c1f49274a8fb0a24a3e5529803a00440a454af8c6205640ed47798ef252baa64c6192991549e2048407191154961e08476aa470b0459492f30a011df630c877d08bd548617694ecaa3f07ac621423b82ce08ec1b8551d9952546e0f58c08aa334bcc93881cea643186c99051f987e247e2a71d4e32839545e03b816eaa2b28340f58aa68e0b008c17c8704a96b52d46518c9b06f232a2a89c0cb0262073aa88c2ed2369522e009948aaa1f004c00880e4aa1b012404e54bf804600740714f1d9e3a0974a5f550ba042410c12d8f1caa1340cc810824f20854f362aa86a927990bf617e83d88e571cac3c0845aa9d72fcc0fa8d90a8f71eb4a3d836f029a076a4b9c63301be53aa406c40f0f3620344b9834caa0f084c6545505847e505c03e81aaaa0706dc0dc8b90a9e70f8c86b5361a6c20a8a94ec61f026253ca5eccbd903ea07ac5c84bd997b2077c62e497992f24aea8fdc3e106f232948fd929caa031e2c98c54ff9866077c5e054fd82d201bc0d954fb873a04cc54a9301079241b2a6cc11529b1529693e8b2925e61c1c93894a4a9f349f4594845aa9ef00740a3431787ba0c5aa7ac3c303a953ce06681d08ed31b4c3b454f18a86110c2b054878512521aa77c40d082a35a2a76c28907c6203aa75c7390a3553a61f287f0a9cf217c44b83168c7f18fc2fb54e597c64ed40a343079102203c18382a0a8f7217c431880f111e0baca3d82c68b570ff42d553d187fa4f42a5dc7872975538e012801f01c553863d5932ca9bf0df41a745d58592312c44685d5101d4ade20592b6862b0bb418a54dd9036321aa6dc5750aee1e1c136480d8c5e2032a6cc11917d9535e3d987d0a5871864961451b8992149c28d54d585f20dba954c723089d205695488148e53187439454d38f061f32a68c23d05b11ca639494cf8f02113aa66c6c90d05532e1e1836ea9931e0c22754c791322052182c305053d0ee64468b9a86030ee4180829ea98b1a7c11354c38b122022a60c7b302d64e9c1ad85a8a97f095c81454bda46617c43dd54bb88ae1ab2a5cc7870fa552de12d917c80c7015c03154b5a96a34b41c18d54a96b0dec1bf8d38a96704341ec54b1802a007404e54af8f0e1a0aa56c04f0add52ae25785a4a953009400b80d2809b013c026832a8eeb0fe45b047718eea196c3b854118e8e5042a53c01b00220352a52c6170a0a17c42bd54a385be32a2a50c3f72939527ea48804906555276099906d152949fe272927f1181526e1298f7092cb376c3f38dd68fd70a44064896485330a643f55499888213a2a4bc69f0d360cc2a4ac5472467114c9195493903650daa36d43525ad4d36374946c86974d341a5549186565224112480d8f362032a47c2f30f121deca0353678fc64d9aa46c3f9259d522e00880e684570b1c0a6822b06d541b6a44906d0655513e3b6944e95e3107c578548986561aa419754878826037c39c86330a4e132462552ed87d20a9497687f0a90b04445f143bf90ca0efaa3cd47910fd520e19686a5285536663198d98a903030c38582a28fb71f6c1e49300a8ff)) (q (ReplayFast.packedGroup 6 0x24c404384a31db9238e24d88e2814b017c21d87e30fc2082448386830d0a1aa40528de50d6e017c9e386e31c7e39347228db5126537960528e471d3e3b940c48037012220e47698db5a4524e42052c0a51d3e0cce24c8ed2814b128c24d8e9a805f09e41e883cd06d609dc124802f120e39747a28333014a37546e190f71b91029619980a51b690cce3f087df1c8e393c7208e3f114e1efc2bf846926764f4a052c33d03120ccc052913b1d650cce3f087df10ea21dc1999313264e02442bf80370f7e3a9a6dace6d1c72399c73281890d16467a017c2771e8a09e412486af005e39b46e18e391cce123c6f28db5106d37960c4848f01f602446f480330562388c9d98e73216a24c46dad299245e39aa017c6af04ee3d1413c8249005e1b347738ddd1c9e3aec247913b031221dc8f693131262021e07d8091216a37fc0198efb05624ecc71b402f84ee3d1413c82490faa00bc19e8dbf1b6a391c7208e4b091e144c7018f53126624c49149299256a18b4284850f1c86021c71f805701f6379405882b109e60352414c1a11c89021e247868b006e021c9e0929b0a861e6430192ac805f092435793bf23da24c413c802f04ee09247598eb71052372c7b8c4a31d6100be12486af277e47b44988877262621d4930866704f209dc7a982e3005e3dc46ea848b1d993dc613b82490312123c1c387a505fe1c1a017c277049219646ea8189070e024417f802f04513d4e6df8e471c96123c4144ecd9da6123c6e84e5d9cba374475884831d35397672e8dc9091a3a4272ec47f0932372a5ecce83091639f25a2d3a517b12c6e58d848709263a4258dcead09023a4a58ccb190902122c74d4b199d62125c7484ab78da616843df4a1b9cd201b4756495183464b52483c7e30fc2082421c86ab0d051a3e347855709ae1122453c6b50d6e399a3d2ceb31d3e120c6ea47278d161a2475245c587e6117a132c07300920994050459da69648ba2b6c6a723c115461cf9114899b0fc40e744ad8b0a1afc3d0431d863a472a226c30f12990c3619192f2859f1adc55b429387f2184c9674243883611da0afc0370d224f020add5312a39041e19294ac810f00dc12e86b5262a2562001c6f9000501ae2ce92ee80b34a3c3c6400388f61bc43e086c700060064008801700b20154025806b2af6090c9ba808728061d5c3a88293194211ccaa6855080d7056c001805900aa012c3e087c500ae004436380670eba01ac198847b010e11940b0843f03621ecc58c8b1b2afa561424f8fb1061a3d8a043c087020e46ac24491ba820f123424f91a4810f3e947ce84851f2501ae0358fa503323d0a035c1a1032a4292033d46104a2092c7b1405980060044363847b0eba490401cc059234a463424891aa806b156c64c4003800600d43ae80391f0e3e942488f9c807300e424f8499232500e68cc8495237500d63e086f102b6000c01c847b266209b430b80671f4a473c8d5910502c2453c869825103120cf43ac806b0a420b3c133911d006a245a033c47b02b6000c01c8067093e0684035c6f1266209b430b815b0f8a1f043ae8759234a47041678161220a099ca1c914728d2001c128891680cf1bc4998826d0c2e056c3e08fb11f2644140b08f711ea60634034833d0eba1d643a982cf1f5e099c35e8f63061a092c1c3928d277d00e601c8485091a1d747ce40399f4a12240434003800600e43ae805980b2466423e91ba80b3119424295868073000c01c918d235612443ae958680731b1c23d892a800711ec001806b0de209b4998815b0f82113472e9269014e510c8a09057236e3ffc02c807102f2433419e803904fe019c01d824b122d00e60ad833d04063ffc30b86f10f821c9c01c824b00ce53143ae84ac807305e48db8039044e019c01d8916807305e42a982ff07ea04e498c90a11436041c01c406b8006495c226852b2349019e4a89106800711ec378815b0f8a1f04035925702be12148e084cd0006099c0034003a4ae019c72e9269014e01c40bc90cf2872161c001415fa4ae057a035c06b0eba057e8dd87530a124732043c75d237501ae23d848528861d7480480f120bd019e1258e5d228d000e0358ecd1d9e0e1c45388a510d647b404380a502be451c00180671de2001a266c2ff044e55f2256c5030be24d620adc7c522f2056c266847b0df212b42b68f7912a245b424291730ea2460ca21958a8adb127c2b644ada2f200440258f79093e12348b984ad22d913363e2815b099a3de44a8916d0de245e43e09185096e17140258e5d22661b0c3d290bf11c205e414180a68f4b056c3e284cd1ef201c437c9268899b1f142668feb01fa15b2266c7c502b6495c0809172859f1bc4363850325de0b3c26687a5257117162a9855b2662015484744b184f216fa133c2b10581056e3e2916322f21f048c282671ef24e44464883f006e560c3ae9173096242fc0c5805d0122092407b80fd208e3fac0ad9133049a43cc2dfc2b1284112c63e2875d22e6099c2589277097912c60b084b084cf560c3e087c522f22d148b1918504ce15b63ae917284cf099c2bf856d096345b428487532305099e34a84b122da099c32285be84cf1a54484890724524a642249333256a135c26c8043226646047f5826721e512c625881610eb242fc8c084d7030e171295ac6c32569562e2899046ab07) (ReplayFast.packedGroup 6 0x1f7c084893123da4a849df8ddd066a2ada084c68b0d6e092436f407784ee09249e9868b090201b44888ddd08621adc1018db3029a1f543ef8933126224dc91491ed253208cc9df8469057e0cd419b857f0c5a19e46ec85130a1e1cd46dd937900ee4b4c7ad85451b7202a401e87fb27824a6c30193f7109604248588762821700c4052802f0492042c09680370d16066c489412d891e0184732930b1d4e196424780610d6a1f7c49891ed253208cc9df8469057e0cd42bf86791d46144c707807725a603ec6f6410b8062029401782490412042c732805f025a4c2c2518e9a825b3a443f087df1d4e03b42d086d302c21a143df847b2215042e052802f04921a2c24d810b02fa04b491489330dc6449445392771ce904b612480a50216126c345818b262624dc892812c83170924052810b025a017c0c4c19b11c505f624d868b0d661b8c4998931245247b49b7812d9ce64e44735410b89361a2c01b82490fc61f843ee86a902161acc3718933126224dc91491ed26264dac94d936f0aa6134c3c9821b04320ca43978e231cde065404380911bd2016c9688e0682171aa424d868b0fc617d43f083d70bda17943ee8209021610ec34187690d5e1b8c499893724524c4c9b5812d02e7154c19487928217126c34580371cce449449b931302163ac2096ce751c6e017c0ca88e281db1f8c2fa83d70bda17947538e9108761da2018c0a5025a03b401980310ae20622019c6db0fa500c62478061049200c47358e2311a64eb2018c17d091e01844838249006205cc24780331c5a38ac1388e370d9a1424719403182fa123c4838057031600cc0188e2d056213cc13892d11c6e380436685131c65062e247806102e5062623286ab00ae1b6c13b84630a2214e4261417d834206547164031806200cc6f14173a62a1962076c12d04ee02940178dc300da09dc48386af0492374424582711bba1b346ec85130cb236ec49891ed25321e341198469066a0afc2bf80ec825b09dc36d812d02e6372a096c9070fba04b40be8eb50566437c3ad84fb1d5a03f46f7417d8db605ce35584390fc617d41eb85ed0bca08243b487d0825b0924052802f02fa241c36785ed0d56082421c85e50fc617d41eb876900fe1a1c357812d02e603ec6f48269020239a2096c687120e1abc73a8ef91dba017c2519345059e24dc16293131c3e0b3407d8e37025a37fa0bec6870492029448386af005e399c0b98ebb0d9a3adc0be8931126e47b498982011c2201dc75882cd01f638a46f7812d856202c4096417d920e1abc4934173a6464dba085c4a32779029601782770492371473180a51cf605f473e89070d9e3a243648e8500fe015c21c8209031224c449b91ed262608047068e83059a3894085802d016205ca0c4c9070d923a143578659094239fc9f589271d0d05f60528e7b120e05f43778e8482fb029473d89070d5e09dc6e28e6300be00bc124848f02fa39fc32c893123da08cc28582bf1c1a01dc96980fd1bd505f6247817d27ae1d6c743417d80be24c48f68233057e1d5474485131c1a01dc969817381f637aa052ce6304ee37140178249014a39f436184830df23a140be8e890a2638344ac807709061b0c02f8931126e47b494c8f5b26261e34234802311c60cd42bf817902e505f634582771b8a120c361803704921b84499922927da149c0be40a58fc61f84104843b014a3a1434f94cc814b398c104802f04ee371402f80a51d1a1b04124849b12b2017c49b931311c60674741417d8eaa39fa052c43b04921f8c2fa87e107ae17b42f287df02c21684369876908f61efc34286f5066a071c742402f84ee092413c802f1b8a398c7428e3b00be1adc0528e8d02fa062473d8959126e4c4c471818b1d05062613b8dc504f23a140be86b70fc617d41eb85ed0bca082421c86ab0ed239f40c48931253248bc741418984ee371413c8e8502fa1adc124865b1d16062415993451d0d196e35b90b4831317b410484390bca1f8c2fa83d70d561da473e93b31c4a00cc9ea8e8282fb126c2478e7b1cfa1b4c48340a584ee00bc6e28e6300be38ec13c8e8504924c9443b91ed262624c417180a509463a0a052d3c51d164ecc712803302f9021e0188687276d017626f929a805f09e413b8249005e021c02e8e6d1c8e017c360936f031221dc98980a51d3e00dc048847b0f4a243c17f865b05c648541148ee50cce43f446e465b8022014c71788572735029613c8e6d03120b8c38382ff121d017601780a50d66021c12482e300ba196436f84a10936123c32d86871b6a0cfc9b7887510aa1e7c4018eab0e0e0bfc4878189105136d67348e651cce4fac737405d926224d449b91ed24c24c4c9b78e3900ba0d040c4838711c60bfc3838e64814b00bc35980870f2a09e412482e3014a38e4738805d03121d543a78e691cde128434386e10f9624dc9d993131c4600cc04840a580be4c2c251849b091e3ac474d8ed70d9e241a043c27904ee37546e18dbf04924c948f6893110ea215419f86b704ee1b7c32d87a10b123742017c27904ee092401780871baa370c6df8ddd0d6e44ec36991ed120e24c46e492911ba1021e21d87e30bea0f5c2f685e50412021c7368e391cea01740c486d30ed2241c3548e651ce6238c7358db51071021e02f80a50d5e1b4c7738e4f2276062443b91ed2626))) (q (q (ReplayFast.packedGroup 6 0x11a677487e7089b1d6c77043d7805e1b721b5c55d21610d7e35f875d005e3b4c74d868b06be39149a588d086bf3a6c3ae8ed3066e02446e880370d1600bc000835f06d64a6c3ad875524523b5476b893327e10d7e2f684650f2a17cc2d186bf0fbe256465a8caf12621e6c8f6878d193a0d7c735436b800217d42f685e50be609547358fad0eb6199c079ced5030203ca19bc79506671d743e84329996a14f466442cd8eaa3a8a13ec06d122102460248e9b0d161afc01785e50be609ec2b98edb0dba24cc4989229253202444688e2d1c8a0c8c4a8427980a645fa13ace8704ba375a138c2551ce50986128936e81e7137c05540659d563b7c9b18efc80b31bb4341402f80b211ec07980ad005e0194130848909063a4a130cdcd08fa3722032c75d00c900be02c847b01e602b401780651b963a4424a875d1d5903ce0328261120e1b1c365800100c60bfc23d851100b200bc2f683cd07a217cc079827d02720db42d1827104ea37742468edc84eb09d46e88dc51b8616140cf833f169d09d62468e831cd6066c48742719b963aec7588e671cfa0674487426180ca065400085f50bca1d6c2df8504832b00042fa85e509fe0aec27e40f38bca17cc3c5857680cb019402c802f1baa3acc2468ecc80cb00bc02c80651b96122c6e84065891e3dc202cc02f0002012402c94c500c6019458c8eb280cb00bc000805900c60124a628221032a01bc1588065090238540788df680cb2c6474f4059832a01bc017847b00b203cc10f80650ea6098423e8e130a263b1a130ce0f0a263a8a10fc18b0159019658d806481e7016401780f30d3e1aac58d8eb281e700bc0ca806f1c22016475680490002089415880f31bdd016623d8001014e00bc02c821f04631d74759421f832a01c40178e4100e6399c0378e1100020f341e8823106ee094c19e836b01ba2ff202cc19502f20bfc0388073043e122c1188e6b1c8a0cf41298058846300bc23d85e50be62c645ec851104f64f6210fc19500de1d743aa8e150a263b8a10ece4b0a26380a0cac04908f6000405040659d3e11f4761402f88f600040178f6b00c9062e00085f50bca4f9c1338502805f00bc018818b1d3e17b421d82090bca1f8c2fa83d70d561da4773810b1cda000423d8511015a018c769821d032a3b9210ec2ff00023bcc1928e2f1d0a065c487419585fe17cc3b6939706463a14045890e805f062c23d84a1094600bc0ca825d04aa08749978e64843b10ec23280010fc617d41eb85ed0bca082402b82c10d56018c48380ad0a220a5c085876905fe1b3c26985531b6a398c73a8e710aaa4e74739893f0ec24e120cace9b120e1b3c76b89070d5e1b7c05684d300020b0414b893312764e74000819504374f9c7624195a7d63b52017c18b08ca11ec343802f1d2601de3ad8ea0805f000403185110f1600ba032c18b006211ec0008dd51b92018c28880650d121e2c6ed40658062375403b80650cc6062c6e4890704121aac0858dc308f614442a986af0002018c17f80311baa065449f893b129624cc36f82530ee637141928dda80cb08240c58dc90d56042c6e18203120e1b3c6ec85ed087617943f185f507ae1da46ee86af0002018c17f847b00ae00c46ea80651b9a4fac0ca8dd7127e24f437e926110a21d846ed8ef30aaa37146de8253067e0e1c0cc8dd0832b241c3678dd9015a134c00082c1052e4fac9ce8dd68317062c24d847b092e06546e842198eb6375a0cac0011ed5062e00080310666375423d8f6a8063082434f803082e73b9474f8ee71c5e1d84226415f806e489a085c7e30fc210ecaa941099b1e1ce4686400184c209d400040e780a6232a052d10d2721024624090b080ef3734032c49d1ba100be34386891dda3b249f58eb8800300bc052800100ca1be473680771dce024402b82e30212039c717409180ee3a7c171803704923b9c9b788772626017c0848e2f032a0ccc0484109a7661f3a073c19511b2243c77282ff242901de2f68077041217943f185f507ae039c74f84390ed23acc084848d1da504263e980e71d3e241c3668ee30bda01dc10485e50fc617d41eb84390ed23acc3d7827704921f843ee8109065215c43c941099da6144c70a805f1c5e4eb441b81b521b9039e03b8277088200dc08580e71da64ef441c922902be3b84348810921524ecc717415f8fc61f74159872f2766134c9098e2e81cf09dc22080e7021711ec0b087a481cf3b9401b824901ce4e4476940e780be039a084c03700be09241588df709be4a6c073c8c9107e4e2203bc05f04ee09243f087df0cce1a94354821f0d5608747708ee51d3e00dc0738eb30f4a1b0c03b93bf066a1efc2bf8ed303424962073ce9f1dca017c12487e10fbe05842d0847b0f7e0cd403b93bf0d7a3b8c3aa84c480ef00dc439887724524c4c858815f012238bc2a9817925a9019600082770df23752018c7e30fc210eca664001814a00bc13b8249079a0f44018810b1b86372435b868b00ee372c084800100ca36ec93b836d1bba0cfc36f82771bba1a2c35b82490fc21f744998931245247b49b98231057e039c2bf87a11ba21d8424b838f1bb64f046de86a902e5039e03f868b04ee0f1c2f2925d25a60754073847b267a004c0119419278206d42a993c882fb134c096c04f05624b42084c27700ee372c35b82490fc2) (ReplayFast.packedGroup 6 0x38ac3f187e10a1238cc366868314421bdc4a04009805e00043f087dd0fbe024400480610d6a01dc3548ef328de1e4c17f8325010e1a2c1a99291071e24c449a8e251b7a47b494c9261009248bc71081731c6e05b4711806d038e08cc95a8335057e15fc33c8e330e720ca42d68cc082e71ad49178e2100e2119421987e30fc217b43ef85f30f2a161413e85a3145e33145148e23255e027471981790e661e5c1c3408780ee1aa43f087dd01220004779946f0f260c9401780091c4e39ec0cc82ff00c21ad43ad8ea1268a24d4930838b08523aaa03bc0610d6a0024048875d08ca00bc00087e10bca1f743ef85f3041215cc39380871d4a1b8c4988935253249849178e3f00ee156c71383a10982372427f876b27960bfc1918ea70afe16c473d8545070e199c4a740779d4a17cc2f28573005e00041e383d1195a130402483a11c4e213403b8e7a810f02442f985e50ae6018435a80090eba1194017800106a602f40b98cad0982012407380870d7224c41c79299245e213471040878d6a021a0b9c5570ab2376c0738e34817b1d743e94087871e38d2030c00901221d74232802f000217b42f285f31d3e01842b98ee50aae32b4260821d010e0e842d28e470b0e32ea043ce851dca0f1c1e88e2f00ef0cbc1878c9880c31d7404880010fc21f743548ef328de1e4c1928172801302443ae8465005e00043f087dd0012130403b8e9f1baa018404386a91de651bc71787930382065c2ac8325036221a47428ee704a205b473640878eba01dc74f800901221194260802f0bca1f742f985731dca155c2348d9c80ef1ad40048091005e000403b8dc904aa39943aa875b1d463a849f8893125321dac9178ea702da38fa03bc0770d6a1d7404884650012130400087e10fba02f404382718d523bcc10cc32528de1e4a043c75b01221ad400480871dda4fd46eb4087812217cc2f285730eba002423284c10d6a021c10c82711bb5086601787dd0aae36743f393f51bbd021e04885f30bca15cc3ae8465098200bc3ee8755010e376c2ab8d9d01d725946ef4087805e03ac77b93f1126648a404385131bfa4cac70e40eb8d6a4fd205ecdc50eb609d405e93f51d1502f601780010bea17943548ef3030251bc7128505017a37aa03bc6b50eba02442328009098200bc00085f50bca09741298dc91b8608643ad80770d523bcc0c0946f1b7a14146dc80bd8ab2137c6cb40779b920ddc6ed8557031a36fc0b687ce801302443ae802f0002012400486a91de609ec112817300ee1a2c1b18e2504a6388c3ad8b5f056238c47198de327e200f405e4077800200bc3ae809100123bcc13d81730d6a39ec03b82531cca2d7c75193f112624a6491785131c7e03ac7074363800200bc3ae809100123bcc13d81730d6a0d8a0b9d46f1d3e38bc2ac8172868706642c2889d10d105ce74283c70bda0f342f28ee9085e194432384291b09002602480910eba00bc00087e1078e17943ef83d10be615cc0048e9f1dca1a5410e8e850686391c1d0832f1c5e05cc11381bb033247fc1878667118a48742bf87bf24c20cd40ff8384874301c40008347834654321a1ce850aae063436186bb1cda2d7c771421d8d2a00bc0738e2f0376231492384ad1c8e161c90f4009812217cc2f28573009200bc00086b50e4e0024752821d245e39344268009012200bc35a85f30bca15cc3938ea5043a48bc726804900023a2c1298e7302da1d6c5af8eed07420d0c77b421d805e23344569229126e06ec71a80e71d16094c739875b16be3bb49f88ef681cf00041af40098e4e1ad4048802f0b3a002404887270be617942b9804900020f1c1e880e7043a0d1c03884fb1cc602740d1832f23b2388c110830f05622f0c0e28de889f701c402480010bea0f1c2f283d104a639ec3ad8e87013a068c1978e2523b2088415885051bd6137c0e28be4868f38e41298e3a843b1ad40248091005e000410e84ad06be0d1c71044ad80920004426421d909a38fa073c5570ab638fc7328e2704a6068c0738e7a8013024439386b5005e0004039821d001248bc467885509f6155c2ad8ea71c4e1d8425683350682516c73d866704f113ee024802f000213f4470400981221c9c10e8073009200bc00084fb109a393c71f8557001213f60bc809c80131614004886889f71c9c10e875d0f9d0d0e3938049005e00041e383d127e2144c37e8933127613ec0d1832f044e0884333829705620d0c3888de109be383a27dc3cd07a20dbc70182d1282d087635a8091005e000436a816d09f648bc5af8343043913ee35a802f269506360c688e081231d7404884fb0eda1f4a27dc75d1da613ec3458e9a89f713ec499922909f915168f687e30fc21f7c5108cb50d061b543668e651d461ce48e844fd805e000474d8edb0d523bcc7168041253603ce00085f50bda17942f9875b01e513ee35a83d686d707b458a409181221d742328ed31dba1ad43e18edb1d363b4c01784fb06d613f47168dd1005e00042f287dd0be63bcc19192710ae63b6c27f82551cd60b742cc44ff996632b43b78c9489fb3a6c01780010bca17cc024827b0ae63b6c1b58e2d25be0c8c0d494f686d71a2c1b544fb9d363b4c345802f000217942f984c104f615cc76d835f06d638b21afc049064606a419bd4b1028d02463ae8465066e0d7c76980910981)) (q (ReplayFast.packedGroup 6 0x3b1a002c6b30ec21a2c21886fd27e24bd44998931100e201449d922926f24dcc9ce870f040a001410387a109aa13743f4857d278102460048ead00da3a4c0188ec30d1600bc04881b1926648a401e827c81231adc36e407780123ab40188ec308763a4c00087e30fc21f7410486a91de6042c3418e2b0d5e08647348e7f04a60e3c760406d9d26002475680311d861a2c0ca802f00020f1c1e8820900da37c40488ec5007a48a449980771d921aa4779871f24fa042ca4f8e6927ae3732055c25d04a637345af8e6881231f8c3ee953c80ef3a4c26f80770eda3a4c2f287dd0be63b042b985571b4d01de3f38ece80db002475680311d863a4c0178001009e4bcc11282ff0d523b24036832300b238aa036c0091d5a00c47618001009e089435482bb1d8a06540488ec91d2617943ee85f31d8215cc2ab8cb7191e1c2c65f40598d1642c44a692290cc2446a004c02f000200240ca805900ee01b41198ec30d6a1a2c13d8ec900c202ac0d88df125e60244191879d1c550246000804f044a4bcc1e383d11cfe522412e8dcd0122065a0d8c009032a01dc03682331d86018476286b5005e1a2c2ae803c81570a5c03b800900da08cc761868b005e3b140558ec70dfa0ac40d840ab80da0024055827d856237c2055c06d001208cc761805908ca00043f187df056639a412a8dcd015603c4709427b8d1600bc00087e30fbe1aa403081811d8a37c426f803d118624f413e8297273a3b1c1598e6904aa094c13d427d8d520004112871f009239fc12e8dcc84f7373413d8e7e846700240ca80610d3e01b403b800908ca00bc00087e30fc2082476282330d061b1c3658ecb143609f42df8df084fb1a4401e88bf25324d54760423380da002476287531d8e1bf403b86910d3e00bc000801905720a5c0c081b19be2137c482803c80db06c43a9806d03620164004819508ca00043f187df056608cc285827d025a37a412a80ab1b7109f600083d5079a381c6f0825305623834979831b01ad08ce6fb804f05624b442858e1480db06c403b802f0fc61f7c285827d056608cc7708e151cda1a4401e82d700da22fc94c874b0d9a3b9c9aa8ed2846701dc017823285670b4c368874a84fb002410ec19500c106c603b8009032a00bc00087e30fba082428481b11dd60aec352872f1bf6136410e8ee304671ad48ed421d8fc20704374871683831bdc55841b18a1201dc017869109ae06c46ec8037253648a449981c10d3e00040c080fd1bf5070677186b523e506c628485f50bda17942f981c11c3206c477141c180021f8c3f082090d3e09fc2858e1b05ba5074375832083631b6c0048465000202aa0b9c2b1032e08848fb80d680c31f8c3ee80608157012403784bb014101de0048e930a12142c75193dd1c1d01763a58ea280b3002402c81950fc61f7402e80611d41017600480591d26065401780010fba01746598cab0e16136c64682b11bd901760d8869f005e000410480aa80b300240ca802f00021f8c3f0820900ee05cc34f805909ae0ca4655405982e61a7c02e8111001200bc000820900b251bc3f087dd0f261f043e382ff1d823b2c73f85590685016608887e30fc217942f9857b1d9209f42af8a2700b105ce03b805d008204440048195005e00042f285f302e61aa42bd81c10d6a08744ad8ec8843b489c90d892c83833b0c77284d70abe32da0b9c07700ba0104004819508ca00bc000818102e63b0c26b84bb195505ce34886b50dc224cc9149227007a37c203bc009032a1f8c3ee80771d8a0186352806081571f8c3f081c080ef0174088800908ca00bc00087e30fc20824a3781730d5202ac10e8559195a289c03b421d8fc61f8476981c18dd21bdc5108682815700042fa85ed0bca17cc35a838f12ba3b5415d80aa82e70174088946f00121194017800102e61b6c25d8cad0ab2157c76d417380ba0444a378009032a1194017800102e607042af8cad144e12ec11980010fc61f8410482bb0d4a01646fb4173822200041e385e5017613640eb8cb7173a157c08d81171dca325c59083a302e50186159872e80bb00042f285f300c23bcc2b9805c8383000477682bb1bf90176000806100a600240ca8465005e070402e821d1be20cfc25f8cab09be4f84762433f80023bcc7648053005e1f8c3f082090d3e0cfc76284df065209f219fc00127c10ca65118058843b000400482bb043a3b1213eccad0aae3b0210ec009032a119401780010fba0604158869f097e32cc655870b191901760e0806100a600240ca800100ba37c4158822102ea024609980d680bb07040048061043a3b1426f8090807b00f402e421d80024fa20e0c09109ae136410e81c084671a7c00087e30fc2082477682330d061b142848eea8467289c2ab8ed4843b000434f81811bf21d342848dfa838306c401781ca8363002423284ba832f0ac40ba41739d16000451187e30fc20f341e882090d3e1a0c36586c706da39cc77d833f193d02460008009032a288c0178cab08ca1f8c3f0820909761a7c02c406180120654232802f000238ac0438cab28de018465b8e2d097a155c13d8e34810f000426b84d91c620aec6f140619c5a0024232802f00020f1c3ee83d1041251bc03086a90d3e522471a84bb09fd018623287e30fc217b42f980610b4638dc2c28a2f195e01deab2868280c3) (q (ReplayFast.packedGroup 6 0x1b140e08682806700240188e910d3e00142908195005e00043f187e10fbe082415d874d1bde3adc26c8ebd03821a0c36386eb1b363aea006c00d001200c46e5827f052e3a4434f80050a420654017800100c2060475a8def0d22135c01e88c3127a4e743a98eb6801b0014004800d1b9600cc07f8dee806701240028521032a00042f28172801b00142908195001a00cc02080611bad010602f806500ee02946fc82090fc21f8c21d8eeb0d9e1a0c3548eed0d1601d402480050a42065401780011272065c1588e6f0442035c02082ff0266016404340a580be019403b868b000a255c914893300ea00bc36e86b7014a39ba03bc0050a420872032c43b0fc61f841048ea11d461a94367868280bf0014290819500be0184750405f805e1ac4002868b0dba24cc914895700ea012421d8521032a00041048061078e17946fc805f0a1a385a019c00d000a14840ca80611dc1003621d80050a4206543f187e10bca17cc104803300ca01dc74f8ee309ae1b3c34186a91dca3b4c2b985571da614842f685e50c9e003203bc0771d4608243f087e308761b3c34186a91d4a1a1c03a802f000217942f98e9b0ae62d7c73286b70dba24d492380ab1cf6094c4858e3f068e39ec1e383d11c4e522418780348157001401780e71c4e19142ad81930b9101de03b8075014b082408586a900024ea436b923105aa00042f685f304c6249203bc077000a14840ca80f901fe386c0968dfa80ef001426b8687087614840ca87e30fc2082436786830d520104036ce730bca1f742f985731cd6155c6d387e71ced010610487e10fc610ec36786830d521adc02083770fa5010610487e10fc610ec36786830d52001401780410aba4a52020c02f0082157401780010892154c03685571c6a0d7c0be406d9d06039c7164065806610ec002802f00021f8c3f082091baa37646e486cf0d061aa46ed806523e624cc914868f1ba101966ea86b71b86020449c405f81624b1404e802d024e4762019c0050e621c24290875e801b19146d2400580120014019800d00be3acc0368dd480bf00c46e584b90ea206c475b400d80660014004800d0461016e35786c50d8e1b2c75b8ebb1cce1bf43b08203125100360198031001a016c74282511cda00c4000835b05a203d470a405b800a01dc018803300ca3b8c37e8e9f0d22000410c8ee51da64e442ab88c3118a24f44a58ee90fce1c34387877109be0a5c17f92f31bed003601980311d3e001403b8001001a08647728e9f0bca1f742f98ed30ae6155c65f87e71dd1003601b8691006200bc0008e8500b639b402f8ed3277a003441c8ee524521aa4779803d037606047e5405b80623a14017800104120d6c08582d10d523854772805b001a3b4a032c755000900ce0028033059a00cc00280650012029403687551bb10196019800500ca0024052c7551d6d019601980050002019410c87551dee02ac73886b7014902ae9d483611df21acc052d3f51dad024612a805f059d019601980050eaa3a2412e843b1dae00bc00087e30fc2082403286a91de61a0c71986af1a29019676b80a51ded00ce0028065020e08143588077015603ac914803300ee1a1c004802f041205f412e86e1126224dc8f6931301223a94354810b01da098473240918d0e00bc01b803d27da024476d86a901e50246017803727da134c12e81a1048a4ef4471805b012237f40968e1c8123000410486a91de602420bec0011cf63a0c74582451de63892019c00500ca1db401940eb8d621a1c017911a815701dc343802f2236372403b86870e1200bc0009229129200f46dc82b103024bcc3548dd105fe376c2ab80eb0ee1019608382050d6201dc343802f000206244998931245247b410c80ab00ca37246ed803d216236e40be8dbc80cb086491480770d0e00bc000806504023994739803d216237a4711817d85620c32032c0770e6248a40be82190d0e00bc000820704660954032923e84673994703803d00f64b4c6f4417d8d0e00bc1ea83cd057e0b6491f8e65007a00dc6f4817d27d9081e3438e73040e0afc91f421980021f843ee8270840f3a9470e803d00f64b4c6fe4065a4521f743ef876d00ca1f9c39c8cca831301dc34383d6820f081435880770d0e00240178e911b9606242ae802f000200f46f782b1020e4bcc75c8323216238a20c4c0370d621a1c0178e7d04ba2564499893724524c4c01e93ed1bde134c0968e1100b60622102c0770d0e0024017800100da3a4475893f1126648a44a4803d048a37bc71482b11de64bcc75c82ff0aae1dc43f38ebc83630124398802f00020f541e682652886399c70882d9058a0374615406d800201b2055c0010bda17cc36b93a90102098c1b085a7246102460858e2280ef002403b875b1d6901de018844d0eaa00043ad8ea11dd61ac40368dd7006e01dc750802f00023b540488eed1de60e3c7184091a1d64cca03bc75b000201b46eb8037005e1f8c3f0820904ea095473786d7275213e49e6833506c23924776800f1daa1624380406d895e3daa002c195000a0184762400580da3a4c0048ead00623b0c345802f000a3b1c0d893f0800b01b40048ead00623b0c0028e7f01563a4c345802f03621962002c0091d5a00c476180771d9201b414b8e931b6e00bc00087d5012239a49d48081066a0d8476580051272) (ReplayFast.packedGroup 6 0x8b487240a583be2832051c3e5108e3292048c2f3071a0cba043c9b123f2285a03bd24b0c9501b60f689f480c31d7432a405f80be3c4407a8fc680bf03ec0788f2880bb42348b0946322ed010e26485270b19002e32a853d001500f63c987d280731324aa5400b8016072a019c6390b49002e005803308f6008400c82e70141002e01c800b00ba122c23f803308f6008400c8439004e02844fa80e501ba1be4826400b80be1d7401c805d006611ec21d8021003210e4005918b0142027c1248179050209dc135803d21ea44d40aa90910346430489d800d867a4e3a005c03308f6008400c809f006611ec010801900160924050400b8876017424b800b00c24402005c43b00ba125c0219169006611ec00c800d001644fa021c03308f6008400c83ab01410036021869900ba00e4019843b001a21b4437926124a601b422884d30876017424b803308f6008400c8027014201dc8d684df1ff60b8c06a40778eb6017a036c179092e15641c4909d067a068c865400d80861a6421d805d092e017c0199297001a3bc410b8297213a46bc17f806d1ff608543ad91ac80db017c33680190cfe009c06a80d109ee04d4932879280bf017421d805f00da11fc24b8491234500e6019847b00420064050803305020174019843900720a0c03b847f0916467203bc43b0872463424b91b280cb1854328403980720174214875d007b10e401e847f0916457a01ec43b087245a424b915880730174019843b00ca11fc24b849123460a0c02e8065092e10ec23f8491234610e401c803d08524592032c43b087200e402e803300da01dc01e842900c900f600c8021006611ec02e843b0872028c96f87c70f8a16a42bc8655007901de141806d887610e4036918b093a461a036c48b090a4642032c43b08725624242915880bb10e4032806d00ba017e37c805e80db017c37c808700da4184032875500ed021e0328481087201b482587550a26465a03bc513238901b6010805f004e4baa032c43b0066017c032826b2279019621d805f00660194140916680cb10ec21c918900c243fc34c805f049200cc23d80210032027c14191a70d6e46ac0bc84290dbe0554498909b23da068c89d90c880c3017c13b803280bf0064010847b014200ca02ec05d231e12048dc405d890e11f48ca405baa82123425184992315015e23f848b1f0100f62308ad90b5e2b3a019c439007a015c246847f0066122c3ae8f8080b3125c7c64057807a00cc02b843b0872128c24c875d2315015e21d8439007a00cc7bd84970eba3e3201ec03d00ae10e421d875d2a81015e21d84392a8a3e7c3ae803d887610e401e8f7f1f1611f47ca403d887610e401e8489092a462201ec43b0872463c24191a0806700cc21d8439007900fe24d9466807b00f47bd84851ef900f6248847f1f1100ce24c8032806f0fb42a84033887610e424f848d230d00c637b80a0805f07140c88120801b0c2c01f8217102e1a4c8c593c32359002602591f0800b184c2e24001800a00f401b803d001a002473f8ec1000a241c357800100c60bfc01785ed079a0f442f980331d8600c436386cb1d5a3b2c2d1836d1436063443483431c86068471593f31b9900ce01e800d001239fc7608005120e00bc00080331de638ac0cc80571d8e1b3c36886cd1d5a286c4348eca80af003401e8ec1001239fc00080331de638ac0cc800500c60bfc017826727ce37c476293f11266213c0e28120806700f40068ec1000a241c000806305fe00bc764868900663b1c02b93f10435015e006803d005e0014483800100c60bfc7608ec90d120f1c00483d1065e1b6c73f86af126624c44a492990ee61d8476586d30daa3ab47348a1b031a094c0e392b51c860cd42bf93f30986087a004c03d0002001403186ab0bca17cc19282790aee0022019c6cf0da21b347568a1b00663b2a01ec0590002001403180570f1600f202cc05700020014031878b0a21015e0008005017a1aac13c85e50be615dc020c511007b14e448640378aa60022007c79b001d00ce3b0935525821dca006c5210bda17943278001000a018c13385210316243409f83c707a20034a808656801b00143558057000217942f993da8013062c4864005800a14840068083001200c401984c5265d00ce0198009006200340028521032a03dc07e8e15025a37da019c033001a00142908195005e00043f187df0d0e00dc732825527ae024449882bf23da00f426d8ded030204b43338e0f0402017201ec0090062003404180050a4206540178001098a32aa01bc005006600342908195005e135c0af922912664f5c01b825d1cc608640364037805e00340198005221a057a019c077000a00cc75084d91bf20034290819501ee04b470b4033801a020c0048031000a14842628009006200340028521032a00bc0008cab00c23b8412a932f1cdd00260028521032a002401980611d6900ce0048e9100663acc0028521001a020c25f8195005e00043f187df09ae057c655922904aa24cc73382b327e23ada019c00d00123a4401b80050a42065401782090d3e00cc75a869109ae4a6c461893d00820a5c9ce803d1d6d01060048e91000a00cc75a84d7001a00dc0178691253622fc8f6869f086200043f187e1041249b415c80190d061b1c365805b1d76399c75c8261064a39f201ec7e30fc2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28ac91880e501ba419c82b81eb0b0a287483883850f7d118602e8451146e009432a84611366185499c8a39103628741f882e50a76507a230c45108b7077c4ec445188b60eac228836783d60d9a22dc2e70756017455486f90caa1f4c29d82e305be1db454b8a3d28fe2942228c05d0cde005c34080250df219543e9853b05c61e4c06a8bde889b183c9ab44498cee007c29e924086c71e6c1b1443f83e226f21e8c3d1087e426424a9090887f120c244909287a33cdc79a847d1e710176309805d07fe0f440ea43cf837218d41e743d1802e00949a381f301a901761e881df00ba25ec0f283d1935a01740f8897e80bb01741e8939508710f4630992ab26ae11241d4843900b9078672f86e721fd0176309864103c20f4495593570caa007c33b923100ba4ca421dc9f106cf07d44d6405d940a26b40bc8017005208241e092c308be48ac4ff8149023610ec1cd81af036a421c83a908906ce4f0c2c2846700b910ee5098a050cee082c340820913da11243df879b07561f1c83e90a72106093c4ec43d186ee0784105801700520f444d6843b089a0f0496189ff0292046c22889f106f20e0c4f689d9083a0e8450289e3142619f433b801f23ae27dc21f874b08ce1ce484f44518c26105c9558448889b4ca40fa89f088770b3499b89ed06f227c21e8c3d10875112633b8017003e00a434081770f7e06bca69814888774ca421c43d186ee184c00b801f00520f04961922b02924c7432a83d1035d10e60f581df13810f5e3018042874305ac9d341e187420ddc309801725564d5c32a8a7d03c253243c1957709661f4a0f0c6130ca2279c0dc87d90caa14843118a7114de150c0f083ff24ca075438480bb09ee29ac30183cf899247f20f0c3cf13ce005c00f8029137a05240d78177272a078453243cf93ce00a41eb898a874300a41d0898b13ce0f3c1ebd4e503ba26f21e7c613002e00a43c1858b02820a021d0c9e70c264aac1d083a903d629921d0c3a1258629bc0dc86550fba19dc106801f041e009453885430c620f3c2d78a690a6e48c40728a6b01ba180c2648e0b1c1240fc41083d90b0e217c20081da879f29c430983a1245619543ee820d003e00a41078e8107b20f3c1e8c17706ce1d5c3e843cf8742082c896820921da184c22f90bb02b2298c1b887c122ea093c35b868d12010e861f98a6507fe26f40f089e6871f18f4a70438d81be03744f14385837a0e121c5c63b1cb50e1e40c91e2870b105c1f8920c86c70bb4a6f435f8f521e8c11294c886a71c4c1a984750bbe17ac91583c508e50d4e1e083cb2456178c239434784e220b21a1c0571ef5034e00d801101a50cfe09680ad15950cbe1798391065d0cd63eb860510410ca627185d70ac50c8e316852b08ce1472190c7a90e92559a18dc1d92095052e0a5847686271824021c1b900850c1e18394e8861f0e8c0d742438c76090a186c63d08f10bf630a92aa85af026404a802c85ab117c2ef85e708ee483413342d18f6605ac2d442cf87fa4f44395922b0e3208620a5c6cd24561bfc0a542cd8f5a37d203dc07b24850b1637f86cf04310aee7968f9a85674b0ca6483c3078249e4408874104490a8e3d688528507150c31285928503250c94f400b801644ba13ec00b0ef909ee005877884f3002ca47427580165042139c00b079d09c600587b484cf002c97441238016048a132c00b280d098e00593fa84c3002ca014233801648d2118c00b26f50896005878e843f002c38a421d80161dfa09ec00b0279086e00592bc8297002c0a5421980161a0a016c00b0059085e31e87ab08f108563029562840f012c22e4205a4b60dbc11f420389e22552100cc7507d230620e3c6cb04e6516a082c6b70209070606e8c0e837706a48ec41b1808e01c40d1809e8317084c151406d802a4c1a010c1a70fa1006647b88de80170064005806d004106062b2876d270d05f61fe87252511057e3849264814b18ec23c4087882e021a00cc2e50031021e1c68952803300640058087004100ae12e82591ec5009e37b87d0803300ac005802102fa02940c58027003220640c04019801600840be80a5063e19b433f8793031606c400c82e7044a07b44ed89eb1406084c3b79126804f0064013815e836307b44f041a188362042015c00b00550666209873901be4b8a0cbc48709423dea0cad45729c90636170874a831707b45084189a61224720c0c1ed142d01b60ff806c82fb07dc0f689b0805700ac010408783da021a0b9c30b223904fe20d885a8243123c7be402b83fe00aa07bc8a9124500ae03681ed0cf6009c17282e1052a07dc015808783f6260a015c41b0fbe2004015867f1362021c0de83f1073a0e5417e40e78eba3d5a052c5d90c420ffc07b402182422a9c05289d30042039c90c4021827e048455380a513a6006401382e50042057e93d80d5152900865708121154e02944e983f1027e42dc18f8acf0cda19fc53c87930ede008209fc9a503ca2832096c78b28110486212951482171c8c93240fb8c420ffc93281f301f5041e1fe872508b503f61fe931681f71c949fc40f7804e4fe2079c7090a0903b6392935a81d7531c18940e78032009c2ec850701a902f61ff81d681230fb404840b187f20cba055d27b0a7d008653c8a8d0cea19b4010801905c20b941738a5f2476292c1148a350426) (ReplayFast.packedGroup 6 0x48649d894a7248646222b7c4d325e210c440d94372332277c48a84ee813b285404e81f513ad027656a92f1157a185404e85af25562b7204ec1b915aa180c9788abd086210dc21a856f15ca1f5c31a8523104e236c47984e30ac2158c05d876f0222027453f456f83724bc42188437086a0ffc9c3876d0762158474c88f30c6a209a2b5c7950b21159e2168eee8abf1d04052455d83f226022abc4310866022c25245558c6e209a2a8c65f0ac5152690c95490329151621a8a8514ae03848f592ab159114de21688ff0b251436460870b12d222a4274450b886610d429385168a1347bc27144ff8c6206e421b84350b620cd447f84dc89fb2a64304842c89f7184491c43398672203a27cc60d0c12271a259c431000a1db42598111257e17644e344f78c62079c0ae81b9086210dc21687d715a62aac2b181dd02224afc4ea44f1a592212a26ec437086605442c944db8eda0012262c3ed256512ce2b385cb0ad50aae15580d484a345f47d5825122a902c617980b08893102c213442d886a10dc410402588a6185c09a91e5004a2f842a58549041a032413e86eb09890e3637b853909890d7e62481ed1aa90d1e1ff953886670fec0ea42d787924842005c00b09650ace00582b28297002c0a542cf80160d7a162c00b068d09f600582d684f7002c162427980160b3a13ac00b04f909c6005827a84cf002c13c4265801609d2131c00b04e1098600582668467002c13242318016098a112c00b04c1087e0058232843b002c118421980160892106c00b043d082e005821c827b002c09e41238016048a104c00b043100b6005802c83370f0c3f984d0831f084c87f418989921142012c0250be248ca072c91d031246f424d8f9c80cf019c89990f3049a3de2018c24b22a9007e8be9133049e43ca00bc6391be5002e018818f089208340cd89ad03e225fc005818f05ce082c00b801f04120e7497880e50ca9066e0c782e10666066c10686810cde19f433b94e308920b94105820903ca077c06d897b136a002c1f690b709b626fc1c2c22d203d0cce4dc81df13c500c60c782e10062278c0f681e5070900c60c786810cde19f433b82e5006227740f681e5148e0ccc4c3403189ba063c1f882e108924c144f6822d071a063c1f881bd0d0219bc33e82e10cee538c22482e70416082480f8e0700624834216903289bb063c1f886810cde19f4170867729c61124105820903da079406d930509b6407c1168a890666263a26dc18f0d0219bc33e82e10cee538c22482e7042600c426e84db073e29d2018c20b002e007c12c8257049640e40188f1a89bb082c10490332a1208b43ae86551511112617389d903da07940ef8a31130a0ccc4d943678bfe4c3c652418f831e264c0058d9f06ce2704337801704122b2c978865515364cc4548853b0eba112454b94a9088603047f88ff309163fb20c8c4210321136e1cf800a89b30b040298578897b4ea4aa744b9a6824e8423c44b38c321e0ca64871d0e26117c3e483c30dd2197410c44af8de252e2256c60909921772241c70b24fd000e3e680030fa50a161ff8284864b0c942b74477903a20645ad44698e824bda1afd2f707361eb439e874104f61f32159c35f0f060aca13cc39304f1009630b8024850716b41414057891a015a01fc493007d0e861cd83a088b718dca854273879609ca1d7c71b28190d56205835484cb107413241bf837e1c1213cc41d04f10c061d7830088a318b4a1f443f87d25002165c413059510ee2098d988873493ca9b43d58736535a139c3d504e5052e31e83f30836052a1e8c7832875052e0a59286874f106c6bb43859312296c199cd9f00150c5e1bc82ed062d08360cd89ce833f17641f9862101da507a0cdc1f703da26b20c9c75924c9064631d8474831f063c4f881ff1411063e0f681eb1545060e7b3824f1f1904561cd94c081cf1d5432a40bd87461f3204fc61d255102761fb956e80bb188405e40298e7203845c440258a725052005c66f002e00a4340805d004a039c0058793028e027497882e703064afc08a809f087d04560738017005200940058147257e017433786810f26027497882e703062b445378a251566272404781151e823d0c3f38f3f030f1d6c32a409f8232027c2de808b1e75027e10582091572287c3b7809f1e81060e3378017266200a40a386810f26082c104898b134e26744cb89850ede060c4cc84431f0644e412690fa8307265c33b801f0c2214ec7e9924107a2046c4bd409fa0f60934840409d802e007c04e8017003e0e9ca25809e82f705ec0c9819d033e3cca0bdc17b1eea064479d417b8336063c8444141830e05040c1818f20e505060c38f3b02f63d2a005d2f1004a00a494f85e90caa183c33e86770cde005c340820d028215d429d800a830f064c0ce81871e61083e0cd8183217508360738655041a4a7c2f785ed041e0fc41ec8c650cee183c9ab8681070a1efc216833281cf264c012c0e70752009421c843a81cf195422d84510416005c00f820925e2039605080e6804b195429d866f08a2007c01286150ca203942f69339037a01741068681041e11a491b83fb0f260f6417282dd0eba108c1cd87d288d3082c1068025283e0f041f882e908c31d5416c445b88a2118422d89b288c31184228861526ae19dc00f8681004a194495589d90bda)) (q (ReplayFast.packedGroup 6 0x21c2b98add267227320c8c1b7032215cc31a8a06836f06442b9809d010e2b7499b8adb09d61cc40db840f06c610dc2198435066a23a428a4191810e07743188357084212940c881511355064604e808703ba0d5c2108631094a05645478417029a0d8c30381b7072a42dc9ca83c315ca06441b744a586c6181c0db809d086210dc21985930a6e23fc3eb815d15ca136c2b044218c620d8c30381b7013a154c218843708664cdc12187950b2213f447f87d702ba13dc4d485631792046c53d435786c64bc42c641dd810e027497881dd09ba2af20eec363010e103c04e85af142a024627585450485021e04e8363086210dc3ec84210c5e0d5c0db86070aae23cc04381dd0b5e13f42b185610f36044408d876d13de02444f441dda5e227e2043d2f103960d5c210862f0fb20d8c30381b703ba155c47988d50386103c04e8431086e10cc2d784a50bba13f42b18083029a05643ca8111010e0ea40d54357a0de12cc210862f081e0d8c97884f90ad616f455789c70b5e18541ab89fd09fe266a2dec4b3084202741b192f1086210dc2df81b90b7a237c47b89af0c2a3f4c4fc81110b5e158a2dec40f013a10c421a85bc8b7f12cc210840f013a10c421a855711b616f627084e30e1602ec93382e5136d15ae04e8431086a2b144ea92670176283c27181b90aae236a27cc421081e0d8c978858d013a00143b6903b0e120d8c2188437086a158447988f90aae22a40dc84e113f912ce21084f906c61814301862f013a10cc21a856b158a0b8425989fd14aa23cc070873911ce147a2b5c09d06c61814210862f081e10d42ec89d5019e0b845078a4d14c2105406e87390512312a27cc3630c0a180c97885af0caa2aec4e28bd1155d10863ec809d06c615cc21089cd0bde0fc427c86030c0a2b040f98ada89f315cc04e8a070372499c05d840f086210dc21a882b1152138c8378ac088431f64207809d06c615cc2198435036e181c319842d11d2145439c82e114b1103e290865486af02741b18431086e10cc7e983f1022242dc2b188f311fa155c2c881b90f3627ba043c09d06c625f44c8811b010e26320c8c7d70f2a13f204ec09d13e6027420789950b9606e42b98a9f03222ab431787d906c64bc454985af086210dc21984350caa108441085dd0aae235c1ab442186c6027430186070c0a2a644e18bd115550d5e0a6815911e61294540856301060e6caac4191813a27cc27c8aab115614841b18573153e4bc454985af0ad60384529842103220d5c2a2c7310f2a15122b5c573013a2a7c4f9863109f22aac455852106c64bc454985af086e10cc21a851723d623ac540882f0ad637d227cc09d09f2159e0dc89f289f302744f983630c0a1f5c2b9809d153e4bc454985af0c6214dc0ac84f88aaf10dc21a87d90c5e209a207c09d03ca27ca1b1c40f013a0d8c556844d153913e61668a80881f0d8c20784f9089a275c32a8521036e10dc2198435253e0e943118ae5142a1f5c30685be8a8b10dc21984350c5a14549d5859089fb10dc219856689f30d8c56a84dd81ce13aa207c363081e137499c8ad489bb0c7c30a92f12672194432a8a1513562af431185210b6e13742ab8902881f0d8c2b9933915b90d8e2e4809d06c62a744e1809d0b162aac2b98a9f0c5e4bc454987d9086a27cc0dc865501ba114429d84fd11d10d8e2f885c90bde4bc421b843309f227e450089af249e0fc418f89e9260a26044f785b702a6103c1b188a30b2513e697885f30caa148427c861507e20c7c42d93050a8a2ad227cc5210b9217bc3ec8433086a272c1d285bd037223a4216853b09f117ce32a85210be21724978843501ba07940e591eb12fa305c4c845f18b9215cc4e68ac9063e281c0f289a08bdf15cc3178637140d17262b985c90c4618bc94f8ac88a8b10642a245c98caa14843ec81df0a7617244fe45dd8fb218bc29b45d78c06006627180190ac5172e04e92f10a562a4a2e4c60b086210dc21a81b7018214222e2c431086a18249b288c08ae718e403280170c7202749788431086e10d42e285c90fb215cc4e18a93153206dc29880c109c6236c31988268ae7172431c80170b8a15cc0db81df13fa03043ec8431086e10d4319882b0caa22a429084e28ae7005c4e386390ae6275417282e1136e1ee44dd45c9813a17241d389d703be28522e4c9c303be27ca2e2c5f90ca113e627c89d50c162b1229bc437086614da10fc21f005a11642ba459d8eee08c22bdc05123e10276837809d03d627f22abc89f0aad15c698192430cce0044136455f80fe490204ec571267202722aed30325de157a04ec55d013a07ac0fa858b135d15762bd859d0caa14842be86330c1215743ec8437086610d40dc85bf904223a42dec0dd0a2d15ee04e857b0b3b07ac50a457b8ae22f7c91b80bb0af615f60f58a0e8af74bc4218881b0af627e44ef8523090515ee30487d925e210c421b8435037218dc411882b12d622a446084e30a4629022b9c6130ca115be2188437194a1dbc952409d813a15bc2b985710fb210d421b857b0372180c31b882711b6185497884310caa4aac29084e109c61c2405d926509de15f42c6c5af039515f656d9493148915ee30a92f113f216bc9558a068ae707ac500456f8ade15c60f581f5135d15be04e81eb0c2a134c978843108664aac2b78a0f268e) (ReplayFast.packedGroup 6 0x49ec54a80bb06c60e740d781b502d2011401680c703da10c44fe89df0a66120a1b1c12903da27e454a80bb24f604cc2ff84ff0746031c13e81b4848f206431485ff0fae10dc21a8247050632941a0c961104e06e427c4247903218a42ff87d7086e10d41418ca5048e2582141c1ed13d1091e4b688270372091a0eec1fb03b9091e40582e113c903de38585c481230a0c1dd8341012207ec07b81dd83da260207bc8190c5207b42ff8431086a07fc4f9831f140212944f4927b152a27f405d853301ed03660ff8a9e812302441dd8341050603640ee86290fb22f8c0888247037207a41b183a5133d091e0fd898083bb02441a081fb13510366048834101b22aac0fe89a881b302441dd8341050603640ee810b048d0a1602a8b2326e20a12123c81d0c521f642188437086a103c12385fd0c96247c490882710f21384384828523aa3a52207c525048f07f44cd41dd812226540fd834081b32f8c141409186820a0c0488be30aa50246141840f07760d0431487d90862044409a813101222aac54e83ff270e0d8c08592cd1d29024614181350222024420780d907760d040ee862910021f642a282470a6e283a2a2c51f050514de0dc83628a3f0ea426e41dd95b62a7c31083ff17c648646ad935b216e141c1738111017629cc3848a87148a2cdc51640d9881e0eec1a082830c520364088813503da10c421b8a0f140217ec2b1815d1242192c29981dc81b318a43ec8431086e10d45f18aab1fa6133450785f90c3e02ec0dc8ac5104e236c06c440f83fe0d06043834105060eec04381b71346282c31b81b9063e1f642078adf17c604442ec851e881f021c0db89a3141618dc0dc831f159a1f642188437086a181419a840f104e217c1ce813324f62a5446d8ac30176138c0d780f9029a116a28fc087086210dc21a8acd09fa154226ec21d0f5e51aa11bc16b0f6608da210c6a305090eee1418091010e0eec26e84210a1a147c56b83a71549147e28f8a9f027e07ec4d0451f8bfe1f5c21b8433086a18f41d38e5b042e294c39889f30c4e03840dc91570a3d143656d83a71555142e0dc863d010e10cc21a8e5b042e2974398863501c210b4474851e8843021c0ff842089bb021c57181ed14290eee1dd926509ba1c8c56344dd877613740858ac089bb0ffc961938724ca13740f993b089bb1ddc35084310866085c13d91888777134c0438431086e10d4932858b270e087438484fd0eda0eec2b088f9115213842928ad706ae2b8a1ddcac915aa0d5e3a082168507021c4e8815f83da26ba04ec433086a189c28b4091812226bc048808703da2742048c09109ba02741ab815f270613f20afc0871586057c473862d0a160374505415f8c4210c421a88db11e60eec141815f09d10eee0438431086e044409a856315990d5e26e83bb0122137404e853317c6044409a921901760d5c278c1ed140102762ab809d09e215140ff8a990a66159c31287d7085a248432581ed0a6d13c604e808706832a9404384208507021c05d80c303ae0fec524409d813a155c2a28087086210d426680bb05062b0c1a0852709c50d06043831f159a10c421b88df11ee15843b6876f0fb629da141c09d099a0c7c2ab85450fae0a0c2a28341077707b44fe43418c4a133405d87d7086210dc21a853309c6236c46f882711ee06e42b0876d0ede1f6c4f442838c4a02ec2188437086a0d0204ec5570a8a1f5c2188437086a044409a813309e2027405d850d0c4a0a0c1a0cabf0a66138c46d882703722802141c50d0c4a0fc42a287d7086210dc219856306c623cc0ae83b3077623f4490952b05060d042b7864b0a6629b21a0c4310a8a10dc2b188fb106a192485b8357150629b41a0939e8a1b021c5668ac30a4e0d5a278c133026a021c2788a0b037218c420744f1826a04cc28681110a8a1894278856b0ae707fc54e456b8c4a10c421b856302ba248429b85330c9514de40f89f28a1b021c5618a99157e1434536409d826a04442ab87d7010e02745618abf0c4a0d8c0dc89fc813b04cc09a81110a8a021c2188437013a2b3453b85630ede23dc4b392d705ca292204ec1350a6607b43128a01013a14da2abc08715be154e0f68a0e8a8b021c2ff8609158513f604384fd159a180c5614537827e285228ac56125464b5a286c81f094913fe218843513e6277c4fe881f0a1913f62fd85fd157d103e0438acd081e29da27bc1ef155513c60dc81ef09e11376048810b09ba07b427b831f09ba13e60ff89f289ef13dc50084dd09ee283c93d929d13d21894252840f0ede192476c8431086613e475f8eaf094e3a5227cc43123e23a5227bc1ed09b913c654e840f14cd13760438adf0c5a282c0dc84dd159a103c93d8a7689bb021c26dc31f096707ac55244a58c0a15ba210c1eb1415103e3eb8431086e10d4302876f09e10d8e2188437086a17ec2a840918122260404381ed134503de32580f709c5091e569881915a907764fe85d913e506de04381e514150646144844881630e4c058409d8bf610c421b9219099a283c08888190ac6091c325409183ca021c0fd8a0a810f06dc0ee8191010e103c04e836325e210cc21a8091157a275c50a83f101ba47ac3b38a8f02a242dc4d54357886210dc21a85d6812307742078091013907760c8808706c64bc40db85af157a4ce44e241b78322))) (q (q (ReplayFast.packedGroup 6 0x316a043c42d010d1386446844889b7090433986670f264d3226cc5db236912ce06e80df18610abe12e949a85530aa415783d8894f129c06180c1175d129e67580bf17cd12966188c7111de307221ac43516e607946414435886a0ebc0f58b10886f1be43e5443583f20eba219c2df014d10c63f0926a810f021c332442d810e1fea210c7b9175d103e0f58b8e87b70ecc64243b190360eca1d7c3af07b60b845ab43af87b62d5c1d78b3d16220ec40ef8af687631f5c1f88b11267206e420880db16ea1ce41d88b65019e2cac1f48289087646d45cd889110ca4c1422d8345169d0ec63dc83b087b70f6c0f8840e883318143b794e8881f07945c743e1851210fa1edc3af07b6499c99c80bb05c20f8406781e5190a30c460e80df05122e6c44892f11066319c045852b02050f860f28c7118621ee41728c1c87b7079462d43bb89761b4c05743b5922a16044a3438d88a60e321a6c2ed06990ece4b988ed10150ec61728b2a875f0d8c5b881e519010d8e0f681fb16210d0620d8b6085ab44cc80790f2857b061c932428584260dec87942478e72149497241fd8de21d7a0f4c22124fa1362097c12f2465079e2a6820881231a9c0e44087812207dc04341dd8e3a55c20dbc7ad15e217a40b892f925ee1d0439e8219299e08220b8c2fb279d057ea1693af0f0a0e8c10c87af0f9903de3ee948d275e0fe43c285e10bbe1c7438982d504c20f2426884790e82086205ec3a3025a2b2c3c586ab0f9a51d43e98261067e1be439e83af0581027639e8352810f021c50581df0123021c04e809102be2b3407b8ad70b62268c0b880bd15c505c6043809d1416057c56680f715ae02442d889a313a204fc25940f7810e02740af8acd02e22b7c30287d7141606dc4d180f7017b021c04e815f159a05c456f8605141606e421b84350c6e077419a896112e2079c55283e1103632943f6935314ee1db43ca80bc83cf10d421b8087013a282c0dc815f159a05c456f8637066a22344e883f110b642dc20c8a8b14ba0b941738a491466036c0c841b7813a06da0b8c09d010e27440858087013a282c0dc815f159a27440488431086e10cc21a8ac309fa4ec40f38ad70b6218c44d181e915c6515c09f8a77270e49940b88aa50eee1e044138e8f04f64bdc545815906f238f473c81a517c507a6043809d02be2b3450584fd158627440ee817083cf057c27e809d010e2b0c5058acd13a205c40ee8ae306ae08720eec1b9086e10d43ec855482e3499438493870eda10c421b843511b623cc27485690176044402e415f810e0274505809d010e057c4d18087013a136c4e8415f82be021c04e89d10c36079c7e98aa482bf021c04e8a0b13a204d40f289a281ef142c571409d813a057a06cd2850b2d027604880f7013a07b41a0409d812203dc04e81ed039616e4500409d8122036407b817103d22b4c2fd86290fb214b40ee842d11d2027406e8a0e83bb06e4507417181ee0364048817103ba2b542dc85ad157a2b740f4c1e908d608720eec09101b203dc0b881e903ba07be10b86cf043907761a081ef048e07740fe41e9a4ca10c421992190d4607a2141c3ff050a0ec4210805c83d3191c8c640cd81920334016417195ca2b4c2d6857d0a1903de06c858b141e03dc0f489a881ef283c18f84f681b3024406c80f702e107f60fe85bb0b6a2b541d38ac883fb26ac4cf83a70b5a26820b8c64703fa0fc421884330c8a0a0c4d583a713424c142d981cb130226440b88159218e433425390ce850716d40f48a07074e28520fec28303fa07a44f9428383fe265207bc1ff0bfe10d421b87d70122190c06c828312c2209c0dc80f7076a0c7c4f9428381ee191c2ff8283063e074c09a83db0fda1db4a1d81ff15322a7ca0985b315250a0e07b81ff076903de32286470c8617fc3eb8431086e10d426980f706c61c2427c82830766209c46d84e301762f7c54a890d081e13fc2d68ca514e628ec6bb83fb05790ece14186430c8e191427c80f709a606e450a81b909e2243432384e100a2118c34e8a010bfe191c1d987ed0eda16b465283bb02661292278d237063e07fc51f42838c86191c32285ff0fae10c421b8435050602ec27188db09e2209a141c6430c8e191427c80f7152a13fc652828289ff2f7c52182e50ae513e62ff80f70fae10c421b843512c225a441388a909c602ec27044f188623aa2207cad514fe103c52744e1952a06e42ff84e113be27a4207c3fb1176103a270cbdf140112961d1833089070144966440f886210dc3b78ca5254615a21ddca730f561f2209dc6a708c604ec3c943b583ba0ed41dd862b074e27ca1ddc63d0bfe1f5c2188437086a0e9c54e8a9913e6187c93d81b914ce209c3d5876f11e615a4088952523b10ed60ee8ac7155a2b5430f929d244a16e47e980c9157a049c13e83a9205600b20eec247027e2b742d68ad481b302440ee80d8804b14e401240d981b216d40ff81ed13e60d0418f898081b3206431480d915820ed40fd81ff13422a7c18f927b1592329453943b58bfe1f5c21b843512c2209c0dc8a0681b3206432280f7148a0b9406c4363886210dc21a84e1115225a41da87ee8683281c2d68a00848f2a7c2d68a9c83bb077440c86290bfe1f5c21b8435048e0c7c0e9943b07b61db41a087ec848f077404884f10b72206412381330252) (ReplayFast.packedGroup 6 0x1eac05241bfa4ca1c742838621013a0ffc0de87df083e082c13181be841702741058667058910c6aa494a702dd0b163a082c487f302fc66a421ba75e1e141fc9451073e1dd4173821a852b0fb4982427588361eb49828397299506fe1628741037e09d410c8431249a153414a415182a60544624443782a61e6c3cc439387f21e149d7839305e61c743899483044a10da337c21b275d19b64fd8d1284c70274131871d2455129e04e80fd020e177c39584a70eee11e43a0820886030c04a7640b18f0a02c2332c3f32609198e3a7926480175324005871d0e2608921b7c7d106de0db437c86e9286119863bb87c88cbb07fc59342478cba091a32fc8a9281d1976170952c8cb71074959465981862e9229bc537103a207c6454247aa5a0e9c12381ed03f62c32123c2470c9f07ec321c1ed1605091e320824703de10d432b436b8b720d9a123c1ef03f60dac3198819048d18fe0f68b008c7707dc57e463583ee2baa319c1ed162d091e12391e3160118ae0fb8afa8c334ffc1524611a90e2baa305c4130fb254822b5c0c3241d086e1e494828173086c05c413ba76204ea256c7d70959068633881a0898b0eac8eb4447882e1312203c4070ad505c63d3817086830fb41a042818c1e0a02222c259122d06562c5819482ab09640aa4405880a10242038c3684e309c410b420b87f2082c22f427186ae1cf41384087888e111404346078f72339a2fad48719c908a6472888913f501de03b880a80bb33340618d0880a750b43c48208809f08a4029804f00b90bee17d82088be70454a2c45518aa21f2a231c04b08c517c60158faa8bdf177c9a445dd8096011c2ba45d780e201d498f45cb81ba037c61b45a780b63c8c02b8f1e8b47168c2d345c98fa612ec01884c2855f001c1578f73049a44aa157c2572b0100c6025905c803f007c018825304b2439a128c251055e3de412a91328b8b171412c824b228917168b8824f225516fe06f843a806300c489145a39dea168a2decc0d1032302a2ddcc37103230d201ec765007916d628d850c866752fca458146817300b421080b8851b0a3419945b187aa1bdc1684593a42e53a2186c4a3092e3df2138c271061915f606e80df185115ce25d804b098515be3c486f10fa50c363d587c90dee0c322b5c4090806314a1c7c2dd176d0c362a3863d0f560e3c18692010b45159e2d385a302d2050a2b0c7930f91008601085a8816f02dc21e4557850e243426043a181ba30d213cc6210f5e09e2168c2d1265e0e822a9c553264112a62f084a88aab11cc1044553a68650ea267c7bd0f6e4ae209ec4cf02790abe1578250864f1f2419387d082434d3c01f8121230d154633387928a9b004c0a3805c82cb05a40b24421818e10822a4c1690b4a01d40d641ef8c8207bc2a2c2e5168914de630881918bd07be16e81ee82cb05940164525962e206458a424788220384123451b82ca049c0d741ef85ca07ba286c02d04fa40aa0f7c1ef0c8e07b406781ff18ae14cc614850718be2064630821701d2037c3aa905883df54b427b81ef026604a454a80c7005a05a418741ef83fe07b4a96850d18c213dc28d8c5f17c6486409380c7005a05a43d581ef0b51146e0f681ff1872143463080cf18ae0fec0ff952d03a607b462c8ca512c2239c614863d0a661eac23c87310c4e037c98d450d83da033c0ff8c57076630a227ec3b316d10cce06380b90bc60cca27cc3b316a90da6945932c81db042431081c301da488c9ad938717c6049c18f81bd0fba04fc3bb836901f61d6c05a86550c7d03b6084862103861764076843484c7098c9c041a184c21d040d04337808e0cda0e1c4f9038613f227cc4f9057a042227fd009200a200c80344b397a219521a9c74506a6396c2ef93810f521e8c2528219299d129e3958260894b0984ab344358b161522182c30529d91086065802c825f152c097440f8daa1efa0e1c1f5081d042621a8109084233c425281c31906129c0ef8bf0894f320c0dc8d9f05c24ce41f88d471a4636bc85b84b307c60a2420887d91aca1ce4a8844a5821236b40f68c8288430b940e1c1091b1a07ac641410982120b84252906f0842070c25281090caa0b943ad80d7094e03a42598fc503be4382210c10905c2129483784a5086a042427f8bbf17ce0b9421044ff87520fc493392bf216e049c97882e505ce0f6ea5393df1a7d042621a84a502120e2c1ed906f0a1a0b740f58c71286e30721edd06f18b60f6c6bd86151b3e194469b86550bd2148426482dd19c2030c93a876d0ede4bec6c143db83be2f5a084c10903ea042425284ff0caa14ec1ed850d903607ac64243db83d630c41ed8c7089ff129499c840e8213129421a84ff09fa18546c78d0d25e219543288d710966148429d8623021235ec28d86090992521c4748ce110f248dc1998d830176142e22184e289ff129499c84fd97ae077c62d44a589f2109417084a489f310b427c81eb190113e60ff842c89ef0feca8944a5885a129427b8bef03be320227bcd21086a32041728cef07d233bc14483f10752216c98283c905ce358c661949d045a3514a8c82ed0426395a252c4a509e307dc0f68b8e894b07b417284a489d3033491244a5886a0c7c09f8c31183a31e464283e905122064252922524f602ec6208ca512d22214173829f0426301a216cd8b03da)) (q (ReplayFast.packedGroup 6 0xe8ca1687ab023a1d243a3826500a6525c3e742f58eb64992137c26f2aba2dfa12bc56b1eca3062033c0152922019c17a807d02ed00ae01585f11ef100ae01594b721e500ae12b802b224511de54a927b2a92529c0bb41c7a2f2447412c824b2392071c8a742c58de21c3a02dd2a72a2d016623b8b5d103e2dea02bd543058a016c02b805884a350ac1288387284d134e24491a685733e8c7a5858f1f15099e9b3826684a31a6ca15406784a20ae40334427848e1b34a9681ed068207ec58b841309a60fb4312928328ae493c58786e30b5a4c1417282e7160e1bfc57f92bb12ea25dc44788b5084e03e432544ad895a185a269c21b0a490e1e33586670f7d0d8e629881918a1091e0af83630212356c278415f8dd60e1c0f684d3048e2f2436681ef02be1bf438086f5103207dc34746fd83de134c36a824682bf134c0af82468d1f2dfc4778b92870f07b4375838703de1a3c0fb86d517151a3e1d3942d03de0e741f6927b0d1e1c04217856f05ce0f241e585f32a6a1c3c37e87068e1f1ba43a987590e1b3284104470784a2007ca14949e8dfb206437ac1f717290e1e37586cd048e0e9c34782e50dfa1bd41c386fe8e0b1be43e9470183ee2e4a37fc1fb16011bf60fd8b148deb07ec58b46eb83861b8436681ff048e1b9c0af86eb0a6f07b429b46eb8de607b4123815f0dd6317a379c1ff0ddf07b462b42298452139a375c1ef2a5d109e14484268dcf50b43d58357042e1cf402982090de21f22371c5ff0bf631f2370d52d24f64e92366c64f03da3092327c64f0dbe0b9436f86d50d991b7e0f686d783fe30a2096cacb025a0b9c16046d587da0e8c099885b099a0f24173906c8da30e8c1ab872d042e1cf402946cd83da0aae0fb8b80809b013405982aa872751441c946cb83f62cd2363c46723410f4e37983d287bf0f7ca3b46c587560ba230bc41126190a6617683e311720a6444b831481d70bb420580ea843f185c10f42998fae22dc45c883b12c60a62282d2f30a090d2e0ac834b295d1b0e0b194d4898f0f943b786050d86150c2d78720860f0f943eb8963060d03ce263844101e51b0e3b7942e8d83202c64446bb8d763d84890825521c91abe18686ae8d7f0f0c8574015802a00440bb46bb8d76093c12d8f6e8d77454c1268fa68d731ae435d82590496454235dd11f04a6438a35cd17b21e2093c898430d8d720c341a146b98922127424f8f808d673e5c7bb848b1f111abeaaf8f948d4b015413646a39f42470c12a914a8d031a0460f4577a84a4172268cc1f0d02310a23cc7c70f8a1ba4378881108f20f241e585e90bd613442aa443788ea20442f485df0f8615da130c62f086d027630e8723089e1ddc0f983c10e520274130947104110be659b8ca882570be4095933e8d3f0764810469988262ee234acc9b05da328a337c3f30eea1e1433746919a4e35a41168cc88d1f18743fe468184263022282c70716521412027c3ff0c421e44027467fa50a52ba33ec8b1293119de1098ca28c2310244bc45a78706028a2b1c37906290dfe604837f189d145e17994a0875f16a4254827b24550b3642f94ae837f06fc16683af0a2e2c340ef82fd15e5145e17085630b4e145c17286108b4f0e9c1d7456385fa0ebe1d78b65161a077c57982e107e24ce42b18b3889074b6ca0743af85ca120c1d7860f26ae19dc28b448385c20fc407684830b4e0b9433d86090fca4bc498281cb031219fc4748b0110f219f233fc5310992010c8f58b328cf7037c06e8b028b4f0b9424182e1057a19ec597448385c24ce42e58b4309061a045bd448385c203a41f89267268e40ec00294a70906195429e87571e4a072c92185a6875f0ebc33f8af303be2c3233fc3af16ca0b841f8933916722c342b1cb6b00524c145a643af8cfe158c1d782e50cef0b843084563875e1f9428b82e5071619dc0ef8b030f722c021d7c425075e182493392bf05c202ec088868f25e2072c2b18b3b00862c3a2b1c5430b5e110c2b188f91152142a347d33905c22d0c340c7b905ca2cc233fc6810d1e19fc17093470c2318440ef8b03290e2c02308c61115d91a3e33f93370a2d1a0617080ed0d021a3c5b78b4107ae2c52340d3390d1e2dea33fcb1503be2bea28bcafd03be2c5a223c543079d0b360df84470cfe0b345ae8b550386145c9a38b5b0c122c2402182dd1669145e0e182cd16ba2d54593868116b618bc58492f116a614c423384c9281e037496d85168d0310d457342cd859a19fe17e8ae6859b0e2c59a80df16aa149c26481c325e20b345a98b0923d62d22223c1bf088e07ac586444795ce1a3c30a844726ae1a0440d869105ba0ecc33f4691903607aca1b8b008d1f4d1c21a46838e161a0c46046879e562302341d40b12d11a060f58b168cff07ac581450b8c061324291850a888f2d6c0f58b14837f4a045b381bf16ee111c1728b2c859725cc44982ca888f0b843dc8b3e837f4a0432b83f127c62c4c0dc8b670fba0b841f7921917c62cfc07d9387165a02ec2088289016606fc08683d90836521c5bc41bfa4ca1c241f78b2d0fba0fc420b81bf088e0f645bc8b4705d61f64a79467da81e2c5233dd487168119de5758aed0f722bea256c867095919d61e28291283d15363019350868746448dc84991f2d0b16aa1805b0685098e2d794648417030c0608aea814b) (q (ReplayFast.packedGroup 6 0x73c15b82b11eba1d4c23c456398462064610436587c60d9229ac2ed0512084c116837b1ca620520c0c3e30301066e2f4819a8a2f084c14487d708160bb41bd8b630fce205228ad4470c2d13c67fc81c5213500de01b802a884f2e5440c8b928807311c40c8c4487f3099c580821315fd0f7e5bf821316f90f763ec90d686d730e460a8c49166e2ffa1b2c76f0e16164a1a5c7d70ede1b92154c76f0a290a461ef8bde850b145c5da426780562c12123cd791aa6360c26491ea840b1eac2b3821683c70bb41bd81e283d30bb414840218dda00820f1c40d069506861ee8562831b0f74201418981da13c20b6c0010551057e2bf815e81cb199c0d040c58d9a33f2015c2ff084d009e17f8246803307b43474003800600640f180e48033000c00c80c5084a07b4133400383da000a00fc2131fb5000e00c82e70032031418f80030312014c0f481f716fa0ea437b8027050a007c0158b8502da0254170841706ca0812001c01905ce000a0c4c019018a0c7c0c4400380a60064062831f06d600641708053018a07a41d483a5063e54d40e58003042616cc3228109000e17cc3ae801e822709f48f3802c818b07b406280e580a6304400c83a90d1e0fc4170930505ce303c609951917ee08b41bd9133282e0904374802a818b07b400c80e507e20ea40628053187e0b9c9829519180a0a1462640e5818a07b433740c5818a03942fd801900a60ea4013956d0dee1e543b6803d0d4e1aa40c683f110b604fc17090b70802044c1c385f3003e556c1fc83e90fda25844b6880903da30321fcc1ed1815063607280192ada031402983a90dee00f435486a10cd2199c3b685fb084a05e41fc83e90fda259c47b85350212063406b81f703da3d948088b8a8a6b17ec2d6854322f2472488e81550ac90fe606285b4831b0e9c37b8539031a1d7a141d29d244a032428640c581ca006406281c7a4ca17641d480270dee0874369875b0b910626029836a81cb03942dc81ca81cb00641d4805300060fc409f80e510b60b8417384172a32071c14181cb03da14d41b38188838f071caad4283875207b40e38bfa81cb00649da92190506499408582e703261d6ca5380a101c9000e00c83a900a6072c2d3800305ce49f4a9a82132239031600c85d901ae0fcc1d480530b4e4c14173953529f2084c8798fdb06f6174406283f88ba319645e545b583da1c022d3c1ed06d707dc5c141c7838e55e216ac3a903650626628854b18160b5461a402581ba062200cc1ff06d607fc0128019286e11aa2cfc1ed18b111ae0f68c5e83030a240b140218f5e11ac01084c0803307b40c093a5243202ec5f18111270600940ff8c590032072c10e84dd0f5e11ac0d285a883034e9401281ff038607b43128be302224e0c2fe8c590a6616b42a18180862b0f8c10983148aeb0e0c1bc8bfc8a5f04d42a383df0ff100662fe852f088616e419489210c96174c2e88018865321e40ae8328804b00943794403880655a22a5cc450426302a22cd4850ac9009601283c783fe0dae0f68c14804b07b4012431586f60c52012c1ff0c4e4e9494e861f00a630e4296860118be169c1e380c906d6316409a802503960eac0d781b502ca49740498c5b005a16cc22c854b09e615d21b5c36706d616b40e583ab0b6a070a1e3d29d0c3e06f45ef8e5903aa316409383c706ce0dac2d681cb0756070c29c809b28a606cc286859f0b36482a2d3c1ff00a630e49d2929d0c82056c1108213000e14e40e5836b18b22f7c27993210b4e316a300c10b2749169e2d9911c81cb03940e5456b988e31fc2d38c0c8a532ca4003416385da0dec58f412b82c604aa28bcbc704262e8222cc5290d8d0f7e09a861b25f615d43c3955085ab0dec11682d4850f2114081411381361bec1438113098104de09b84590af10cbe264927485230dec406426587ba09920c0c64b124205740c0426586f21842033c5ad06cd014e03380530c0217fc2fc8265249e0a440fd87fd15f50a46033952c84cb019c02985fb0bfe0994a2b81fb16dd09962fd860103f62bd2033c0530c0217fc2fc91f703da4e943fe8b9280a7019c029952c82ef09cc239405380ce07b417f863b1ab6493c93d86f304ca014c32782470c4a05dc490852d065e192a0bbc88103fe317c1f08c1480a749ec54a94a72a9204cc1d1811d00a605da132c63b24f6493c6ad806703da0bfc132864f048e1bcc148832f8b5a306c4778c7c852307b4033863b24f61bcc17f8265048e193c2b58629152a529caa480bb0266493c1fb83a30522145c197925f098a1db410881cb0a6a192c490888102ba53c460d83df18b10a462bf817684cb18ec08e927b152a529caa48133074609940bbc177035d099631d8a9524f60e8c099811d036a011406a8291262247dc2ef85e107ee50b418782df293a12f41e482648c77019c9d245f183ee07fc5ea456b83fe3182137c1f703fe2f72033c2ff00ce17c2128c1fb0c7504b60fd8b0680cf1b542b5839d07da07b417f8341006e04b412382e726024c142bf9535079209443b6826f12c2259c4b688f700ce044434d92050cdd019ea4f806703551a6e2d68c7f25763132347c1f716fd15ae36a81ed073a15ac380466f83ee2e322f8c037084d15ae173866e84cf2dfc18f8c1484cb0b642b78230823b04cc1fb81bd05e61074133832e80a7) (ReplayFast.packedGroup 6 0x7e00c805303f6016400f862b006e2f6a00fc05300b207b40fd80190c82018c57785d905c20fcc579802b04ce0b9406b863504160b9c57494f9003d018e00c800305ca0064001805300b20e3c00c800300c6014c314852d0332173403b406383de070c02980590b5a05f42f8405983f6018c09682b300b20b845a0412d80c6006400182e508d5018e031812d0216018c0fd81fd166a0b7421a41fd80c607ec14b81fd16a90a5e03181fb0032033c137d1e30cb907f600c83b280b307ec00c8059019e478c597405983f6006427e4053804e07ec029826f00b22bf2029c1fb004e006402981fd1b29014e00c805307de000c0114053804e00640298b5c80030a2c1fd81bd05b630e4099839124be000432d41fd806e2dea05ec01903f62c3447781fc80c70064029c5070005009e00c82fb00a60b7400c82fb00a60fd403180bd0c821b34013802b168a033c09982b71ab64ff42ef8af103da1bcc0ff846b0b3e16b414b431d82b2062217dc063017a07fc0f68c3880cf189400c806680c7018c05e93a48577037c5c042b783a654b2031c1ff017a006403181ef000654b2159c1fb16b5018e05e81c30c4a0064a968003019e48dca9f852d0b3e16b42a183670c9611ac031892083fb00640018b0081ef0064001863e817b0b9417081fb01ee0fc41738059017a546407480190cf640c40f683f882bf037c1d040f780b24a0a05ec01905ca014a02cc019006f0b94001401981ee006405e8037103a515c0fb8058806f006407b81ed006e515c0fb8b86803302f40f680370032311c40e8c3881ef00dc29b80bd83fe07b401b8019187203dc0f68037003230e405e8e5b0bbe07dc5c391f72a5902f60f68037003230e4013802b017a31642d686cd18be19040fe813302be315c8fb85df15e20a5e62483a301d215f43dc8c1505c6056ca82822d206d057e0f680370032057c61c41fd806e4e920d5ce5b0bd64e043d1874503fa05da0c4c1b90959057e370803782be086c17281ed0032057c2ec8c3d05c21b3401b8c47290e30420afc2e500320624170802b02be06ac01b82b284a30b9436a41ab873a0fb40999301216e11dc0d583c905ce527a0c4c03703da0064201403783122f2401b4189803206240f681fb1609062609f80190682169a031d38702ba1db422c405983da2e5200cc06300320624128802303f60162128c18900320bfc128810b24ca03ec5f19219043a141c1a387090166044405d81ff03da0a5c3a182df06d61074a6842978032094410e86e924322f8c07d80b324ca1c4c9c3878107fe1f740c481bd00c60a5a157c3e328f90a5e0728423296509460c480630a6d075e47392b70bb611420c4c0190312008c03181ed03f614940c4c1ed00320fc4170864900c60bfc0e990b705ce0ea4172951903ae176493280fb276a071c10e93b1032613741a3875b003602840e58189024208fc15786d3181a2ff43cd82ba83af0bfc00c83f105ce0b94a8c83a9216e074c0f682e100c616ec26d85bd06c608b41bd90d90426158a011c02301f500669d281d705ca00620ebc2e100c60bec0fd81f703ae0944579948715d9075e0fb81ed05f60a5c06b82b707e60bfc85b82e7075253e412b81d72a690bee15b85d927490ade03182b383da07dc21342ab87360894a02413d807a0e1c3e8412f8dee14e41c68453025e12ec03a80cd0f7604f4a5e41d787be2e141bd8fd0833f4bcc93881d6832b370441e8e50825b067c011c023032903961cd82250fa1018e03182e508360bfc0f681fb01ca0fc409f82e105ce4c14a99812d0cf60fe458180e92a32517c1c240e583ee07b403180e508364a0c1d482e705c20274a9a80e90556517c5c2837b04eb037ca20409d8f5a0e5c20d8275260a50c48ee406383fe018c1a984a70566027436f953f274a0f1c379926507c60a2406187090c324d42154c0df05470a2426c85d480c7018ca96427d85be0eb20e8c4430551018e03182df07561be40f381ff05fe4e94102864702121be41d581ed03a1090698192ef0ce615420e8c7d125de0742102c6f90756026c26287d1036604d49ae9277007a05b42ab41e78f561f420e8c0e918aa15f4233905080c7018c0f78da305d1069610b873d06ae18f437b86f103ce0812031c0630c92191c08482ff0c824e940ad861f019e06ec1e38213000e14e40e582e927024bbcab9416d8cce14e41e9406380f2018c9d2410f86f60d3203cd2f70e7a11a41cd87ad083e4d7c151836f0de20bea031c64100c607fc1af40638c82056c324864705fe0dec03182dd27021d1472d85df03760f1c10990ed021e4ea403c90272232144c87f410fa7021f0c3e28e5b0bd61e8c3a282dd057e2004087816d0a7e1d6c0d2817683774bcc93881d0834b3d743568095089505de1908177094905b68dc875f049e14a2087d1432292453429f875b0d6211ec39d914a80c719040ad837b0c8e0bfc36f806302b608b4174923709b644b2031c2ff03da0ba4074828d0c82056c32486470de61b5c11680630dd21d74120914280c7069427b83fb02da0f240dd810f27c20ac403181cf03521a8c7f084df226d06ee91b8241274219cc3338560821f450c29f8f5d04fa06a408791d882db13dc1fd945f03760fec0de82b102da089c0e7866b063906ee8a1875508ea3d742ef81ba834b0fec5a581a5034e))))) (q (q (q (ReplayFast.packedGroup 6 0x16bc634410d8002018c001801901f6206c6448c7b0c0a1dbc2a18c33084a1f5c0bc83fb019e31cc03c8c4f01d218b406f84c90a4e0b8c0ad822d021a225446d8961062e068420c81110d2647640e785df017612e428584e3243a40da086c88b104e0ef422440fb800231ec61992550fca0bfc8fd80a3194a313c1c18961181225b447386c1000230cc2bf92f70e62081406f832318d103de61188ef18ed038e0da81af00e20332031c1eb003101760dc83e50fae0bb41df94ae8033000c3f282ff0afe006402e83f1063e4ce485b865507521d7409e405d8032000c99c92f100ca195407485e90c4614ec14883b501e615f4071805d01ee342a02ec5210ede018c6668d0900ba0cba031c60500c6010c6b687390b5e1d5483140e38a760ed4079861507f613bc8ec811101c503ce0748c5518ae31642be80a881c703a40dc857d01e6342c68380e31a1103ce0dc80f701f635b43b780f281f702a40e540f79b120c4c6bc40f3817614842a186050b5e131c2b2904b069623e417182b10eba13544228ca7204e418412d810281c716bc26486090a860d2a05ecbdf03a604d409580cd02ce06b403986be80c7181c6c040198002000c1f287e505fe018c1f8831f05ca216c09f83a9260a0b9c20095190032136c05e8c3318f6307c6278c090d021dbc1bd8e550a6902f600080bd0ede34746b080db01ed02f605e80011a06333c649815905da1e6c1bd831520d60d3a05ec00107ca036c07b8cd700a60a247b68d5d244a02ec043d47928ed014e000805280c700040018c5d1a1e06e431880db0822021c6c9806319c60a2407b8d55073602f45ef8d850a861dbc7b68d7d0c3e39640ea811107860f0407186050ede0574183833501e615a205ec0010006317468780db010e364c03180f71aaa0e6c07d80010192187c05d8d0f01b6021c6c9806319c603dc6aa839b051218c41f280bd024e03341dc800111020a7c10991e9195102f61448411037247641e183c1017a038e42f888d0456076a05ec7d7017a00ac80980e3035d03ee00080bb1a1e338c1448c5d0822036c0dc83e50fae35f4a19870b1eda435c3b783030612361409a901280c700040438d931a1e0fec0e980cf1b0a018c6be40f7882206e41f287d702b20bb43cd94af1712217c4318861101e223c45082c306a9021e0008d0f0822036c31881b907ca1f5c0438ce3051203dc40782eb05da35541cd841f28f503de000841110be2234a5782c928e63552043c001010e00046878543019e35f407b80791aa903de318831c817b0a241f287d711020c12043d2371b0901de42f8861066a20bc287859680c7181402140038006018c03b81eb186901de03b800100c6000c0f58c3280c7018c04380f725e2019432a8c6b0bd203a406f853b052231d405e8c7c81ef07ac00140bd876a02a622185af2095021e03180778006109417f9339003f48645f19265055a007a031c0010006018c033c1eb190d018e001800103d6141c0858c1f18e6499406187092746221c458858b0a9a31ea02cc5210e12009e30183ce8007000400187d90c5e009c1f8831f00b2018c6928d1f186a03742a181b9216e3414a57886727ee195429d8d1a80c7000c013805907e2018c85b806718a21ce40f482e71815019e1f890b705ca00a466c948720de357a031c00107e2321c06d81b905ca33cc85b8d670c160b3202cc3f124322f8c17383ef0176044493290b70e1201640c380011926333c59b8d0280b32f8c1f890b7270e04343ee81bd2432499415683d908020b9c2ec83ef294e08fc0c3800124ca1c2490c85d907de529c1f882ff276a0b9c11090b701760c7c3ec83a9038e064c0508f57197a32e434a8c911962180c29882ae80a719dc66b4027804e41bc000802702163642015c8810601009e001802b18be34446bf8027246e17d2015c80105fe18841ff938324322f8c0159347283e02cc00fd2650e264e1c35083ff0fba06f410e87770dd2039400f4037851210ea015c00117c6044490c80bb0c4218bc3ec8aa118ba35f46878d850372105406d85430c064e1c93280fb01fa1db438480a919c60f8c14490d7054a0bc4177887f11062174445882711ee076c97384cb0ad2055c39b8086804f35fc1eb8d86803f472caab40038002007c001813f0bb241bc6d840038002000c085801f8002007c1f8831f216e009c09f8db1191634a46d48dab1ad6499c0dc863101b6150ca5780bb10be219c43c93f70a164bc45854027803e0fc485b81bd0fba4e1c932921917c6043415683d908360b9c0c38018803f000400192650e12141c9c192190176007c99c8d891b02339c29384c90c060f8c27393ff0cd9007e0008d7d1a1e361467185270992180c1f18228803300046448d270d2233246b480db03c5000e6c893391b2900060ff81f70002007c00182e103f62bb40138afd00320b948f18634803f007c1708002803f000400f802b03f6014c06780190c8603dc8f1803680a7190c0f682e5017900de013863280570004365803703f60004015801904dd00de000802b0032033c0fd84f88057009c0fd8b5c800754b4000c01900060b9400f93a500321f9400181ef021218942ff8027246e033c015859f0dde16b40f68533000100ae00c8003019e00ac0f68c5707661b7a015c1ed004e3182000c0670c96000448f896d28a9) (ReplayFast.packedGroup 6 0x35d42d78d86804f07ac645401f8002000c00f82e11a72018c00fc00305c200040018027007a007c40d804d03d6322400087451cb60b7c9c08321183e177c2f586810f4603646398505041a06ac0bb853900d61bc4a5d8c6918f616bcab940d9a81e4ffca40401f8002007c01e802707ca000c06c82dd284604346278c1f06f2028c03b861118f61db46448135272e17a472d410d83d600f200fc001007a009c001810d10364d7c00f410d80020e6c001803d004e0f942bf935f2a4e043416e82df03d6322460486810c5e0e0c051842b18f622dc09794a512da43b46a785850f2a43a411d9242821b000c01e802701b30b740f580bd8002307ca1b8c7280ef0f94215936d0b9e0a6201ec001004e000c0268ce3007a355403b8d7d18ba18c40ac80bd0eda1dbc6c2812f25f635cc2a085e91cb6364c3cd80dd08ce0364a5740bd800200f46aa8003009a338c62e80dd295e217c44b80a9862a528a03bc0010e16030ca36876d00ce32a40c588871162503a033c3ab0e0900f6000804d19c6009c0018c5d00ce35f416f8ca9042600f43b6876f1b0a04d409794a5026e15e46b98457011a0374233852b01ee001c1348bde807b00040018027009a338c0338d7d18ba4d7c6c984150c5e0e6c3f280770152258442e88e711fa03740ed814d007a04d40d7403d800218bc2bf8d85007a150c6b984670b5e0c8c4018590815300040268ce30006009c0338d7d05be32a41098c5d073615fc06e80a9026a04bca528d73011a119c94e80bd036a0dcc07b40a98002000c62e80dd009a338c01380671afa0b7c654821307361f942bf8d8508321c24054803d1ae60234233929d01ee03ee98186c9048103de7ac9443204500f637b816d007902a60008c5d01ba32a41118221107a49f40b6950f1ae6023479340778002000c013804d19c6019c6be861f18ba4d7c6c984150c5e0e6c20e807712c221744b688090f2a08ec36180cd01ba53d49374077800201346718003004e019c6be82df1952084c62e935f1b26105431783e50fda32942e68d85025e52946b980dd08a223c4418886712ea4474a6181da80cf00041cd870b0186197c4b492d708321db46c29475026a35cc2bc87d30a62110437c84e519522394444818a808751d429f40278002010c03380010086000c013804d02164e1c932876d0e120b7c0f58c1f189e31cc604868101864d8418a40438002364400180431aaa0134671926502161c246be80c317c6044416f82f8809b0b74001404380023644013d38724ca08743c087130dd2039200fc1eb1911000e00180431b3e007401383f1063e4ce46128cfb1a0206e43188543003e33fc99a841719ea05643cd80dd08b601dc5c440278086367c001801d19ee07ac612401f8006010c6cf801d270633ec2a1921901764ce468087d9184a195493284b30a421c240138cf8803b010c2bf801d07e2499c95f93350caa0ea4093841725e20b94173853b07b50076026801f0086367c00180a9019e007407b8c39076230f207bc1eb005234aa054c04d003e010c6cf80030152206c0f591e3182102a66cf8cd10f7241bc699401d87360134209862f003e010c30a8d9f00060fec09184ef019e13dc91b80c723b200740b391e90176044c0888581036623d403983710f2a02a461c8c3d187e30ec40d8609088616bc2988809065225c2054c0db03d634d469980a91a61013602193391b3e000c69e80432672000c6cf81eb188d007e02193391b3e000c00f83f1266a105c15e8d4d188a00a4697401f8086367c001804d2672367c00f404d988a07ac69d40438002000c02180c5186600040f582511a1d010e0018043009a09440008d2d1886036ca578863111e0b941738cd30322326a026c003008603dc1d181330afe0134058c477035d01e6144843f0e165112026c0010006010c07b83f7026649ec0e9804d074601e40f58c4f05c65414604837f01d209d203cc00106be31746be8d8502b218c42a18188809b356c03c4043982e000400180f7026602c403c804d24f6010c0f58c7307623222021c001000603dc02691f70bf249ec62e8d93008635f2026c3f702660e6c179925f037a3d7c54a927b009901e60008c8703d601e207bc00100c634e2071c00103d6356c6434079800236446ad8d3880c70004a8f4019851216fa001c0030032018c03c933925e2019432a80e90bd214ec14883b501ee206c0718c2f1856098c61640f798fe31b42e580a918ed038e001806300f2195429d933901c603dc1d991e31831038e001801900c601e499c92f100ca17a432a853b0522043430a83fb0246476408880e301f5043613291fb18fd03ee63780fb18c5038e20281cb01c6313407dc5430b5e0852071c2ff073647a41d9856a80f30004031801900060f943eb857f24aa30cc03c861b026a038c40d8c89059e313c1768379246e307c14480fb18e604bc63480e901be119c29581d70552210439881d3240e0f0492e8437207d03ee14487d70c121c2c0618f6d07c2435c3b688870bb619f42bc40e3800201e409a80631866006400183e50fae48dc60f828911de31cc0978c6901f632241328c4f073604ac0718bde81f700041678c4f031a037c0eb88b680f300040318c330032109400187e505fe31ec07d881b1912043407480df00f2313c1bc82e9000215fc1d582052082)) (q (ReplayFast.packedGroup 6 0x326a0d2c001192506860008c908333000460441938002328a0c7c001195106360008cc6831700045d8418980022fa20bec001178905de0008bec82e70004664416d800232f20b3c001173d05760008cb882b7000468c415780022f020a6c0011a4104f60008d0e8277000464341358002364a098c001191104b60008db0825700046d041258002345a091c00119d1047681286b521b5044e5ca81f518c1034e06993de821b18548fb804e81f7117448a804b1e15033e0008d0f03ea2f0205ec001179e07d46aa40a9800253aa051c00117ea07d46c94081800232240ef8bf480ef0004a7f406ba4ba490c4b795290359018e391809f0bde15ec9bb404f800603b4026806305fa013a031c1352876151c0e98bdf292a03ec1e180c9019e069c9cc821f0f8601d42d4404f8002007c010804d021636443eb8ce307d234e400180ed009e368c08f8c5d0afa343c10b8d550372104414487312a21013e00080211b26000400180ed0042007c026810b19c636446c28d390ede1f5c1f48c5d0372105406e85b11aaa0bb40318d730a56013c20c806b05be343c39c82a280d7000469c8d5505da338c654806b296a023418a881511360a6c143404f800234e41768d911b0a1dbc3eb8ce307d2013a031c001004234e400180ed003e01340858ce31b2216c46aa82ed18ba03740dc876f0fae0fa429c86f700c6020420c87090ebe1cc49ee82a900ee343a040c0011a720bb4671804f92c2259c027883a80c7000400180ed0042007c026810b19c6364437b85391a7216c46aa82ed18ba03740dc876f0fae0fa407f80630e121d7c39893dd00ee46fc687407780021bdc6aa929d0c3e0b7c16987eb195201ac0dd94b502ca405480f902d2a120d243e1902e80c7000469c876f0c0a338c20c92ed12ce013e14488990152343a026c00301da0bf4000804d0042007c00180ed19c634e46be8d91009e361409a852f098a01ac06c404f800236443859435083101360008021000603b400f862107a2013c9d892ab09ba04341d5853f009a35ca010c00301da0bf40104039800200e2010c00301da008400f8da3034a1b140f340218002008400f800301da549c0f58063190e307c644881b017a478c6198081014631ec09a943b292a1db41688077189d0206000837706f20e0c627823702b5008600180ed07a22f8c9c384dd021608743bb813b03521f1c010853f0102072a086c021043903ee94e81ad1cb203240b240bd800202f464340cf8c3604d42a38bdf0bba154c28d81af02d2033205cc69f215502c6279891481031abc1868081068612548ca40818942551a035c00119c6541c69c405980021342026c00119c634e46548d7d042614c4003401f85ca007a01ecfef2002125c801402782ca00b428685a9036611bc495401f85ba000c07682fd000603b401387b30f5609e427b80cf07f6074c074828d003e0eac3e1859900b1007e000800301da0594074851b036600b40499417296a007c026402781d2000c07684f7051a059425492ab000603b427b828d02ca16a425482a707f647640138125010201d428381b307560b440e980cf08ba14fc058803d0f8e016602c801f800207ac6448c871036007a01ec00100d600f4357808d2a3502c600180ed09ee0a340b282a707f612a48ec8027024a033c2d4853f010201d40d983ab03a611740d287c9064a056c0e5830d1eb900f60008d73007a32a2035c0011ae607ac63440598002343c69c8d9118ba35546c28ca9045a036c3b7903c809b00046878c5d1aaa32a406d9440807b02343574039a9ba3222013c131024e02e200fc001186631cc1d98c888007013400f83a300060474099857f016100961d182f708d9007e001937f003e41bc00f9339004e0094089804d007a07ac623881b007100f60f58c44804b007c01380031a6600f469d82dd19a24bc461c80251a6100f699c8d3d0fb24e0c90c8c391a6a499432a80bb0a86016201ccc45182250dc61e402780064dfc00f933900064bc403286550bd2188c29d8291076a013401c8113007a009c16f81cb00d607ac63f8c1b189a03ec637406b880e150c3b786050b5e07ac086857510364db2013c6550a42009c0e5806b0fb2150c2d781eb184231d426484430186180c74a850881f7206c343403d809a044c01c801f25e201942f486550a760a4430a9339000615fc1cd82df01f606ec01e812303d631fc60d949318dd048e2a181cb03d616bc08684091036028c0b98214821b308c0968c76807b00f4035c1eb18f900f60e585af03d630842a595728073013400f92f100ca17a432a853b0522148431193390226043401e81230072315460a8c5918ae16bc2a1812c80731f5c2bf81370a861dbc302812b007216bc0968d510f3601aa09bcd6f01ba091a035c1590fae150c3b78605025600e42d7806b0b2900f66ab8d7f1b0e317c6ba803d0992056406e9448821b044c026801f25e201942f486550a760a441da85210c461854001857f073603ec08682df037604dc5ff8c1518ae084c06c4137826e35e46b78cdf004b120c01241378fae150c3b78605025600e42d7812d194e119c0c7412d8c0a074201cc0391ad904ae0dc8cdd19b613248ab802482471f5c6c08ce718c2362438586090186111a089c2bd003d04366bf8d871aea00f42338443231101ae06e867e807b) (q (ReplayFast.packedGroup 6 0x20c04b91f12836035c01e818880131d5493280af0fca039c051800b072603f41ea839b0fa61f4497781cb046a4e34004830081fb051405381cb03fe3cec79c849d1e7902be3f280e70146002c3aa80af0ae612ec9dd926501fa11543c081dd0b920e6c57740fd81ce1d5405785730fca028c00584bb2776130c23181070bb216ac0c692d905d1000600081e9040a046c13340018002045c0be40af8fca039c05187550d9e087405785d90b561c8c394809f0c3a1ddc0c6820905d21c0c1cc85030fa255543d99110815f039c367821d015e1e040ee8b44815f1b3c3f280e70146002c3aa8123020e1ddc0c68209024a1f441cb839905d20ff407e85e7015e0ebc1ae8359051d02be2bb80ae824b1ecc2bb83ba820f1f9407380a3020e1f243e99571044a0e6439f82e882471f9407380a30e2609ec1128660803304940918019025506363c0859c82af1ba43d88743047a1b620a5c78329920a04abb82030ca904d6136856d08b9042e89d8253264503862458120819f0b940ad40c38786038434c843b11221e544328514817b09e41168156814708c407180a3037e02f408581e8817b06fc2ec81f5043d028e071818d042a030c172818d01c6085410d80c3003e0624071818d042a030c10d801f031e0b7405e80cf02ae08b425382cb0145033e00f81f5019e08b425382cb0269030e10d829b03560684167819302ba0f8c061830700ee0a2420580c500061884932819901da052c38481b907ba05ca14dc21b0536000c027851f01d90a6e10d80d701f60c1c1f9807729f209be0ad82c3029a379c137823b04f206040be426f8512077c1f3822b04520a7c95b887e8437086c6ad8b44842b038c2ec82f701c617645a241fb82ee07d413241d781ba037c152418d81c606341738b44831b0b9c17b4189842a07d40c440e38462079c07182e70579038e071813b03d60b8410b40e384de063411881e701c607ec1bd82ed05360acc15e83a905ca075c1f18213051204ec0b188132ac2398215ec0e3042e008405440e3857a085c07180a8857b0b9436a82998532077c09d423182f208c415e8aef02f2008a07dc2f901f6074a15ec23103f2085a130c26111460d42118c1e50276079411842a1818608da118c21b05ca0b842ec81f103aa08ec114822b046e0a9414480c307c649949c38be305da0df4384876d02224df20e8c96311020fa43f8944f054100b62a48420804b085c5a292810c3e08542ef85e10fae013c182800302660fdc01283a3017610b436882a702520c3c2b78549036a108402281d1262200b438583e901660af411882df20da12f416b42bd83a2088c15e81b90bce179409e842318010a9e099816b061d0a8e94584a8846b08d415382a305e23e2a186c60f061348f494f4307809e2d12182ca95009d03ee06180bf031100f629882f901f600f2180c3012122427424b909a86030c04851847f212d0c0624583008607402c7f884811ff10c06240909485f7216432841ff811a022c0e34117822e07fa17cc0c10186017a096c7d90fae04b217bcd5b009d09162ac824484b7096c8ad915d093a457a12dc25b22de124c8ba425b892e12448b84079818601e212ac255227e0934880425584b6095486d42f1854e121c7cf42a7846a0a8c24e84851f190a8e250849f09a5090603f8375099e4bba11ac6b31eee128c24691a2832f178411a41218b0a161c86a403f8482048401f819684830484120849508fa3e32120cf810912462a014cc571b0234246bd80291aa1051e2a3854f028d062e233824080bf2dfc02f81eb174d017e0c5805f0546183c5d783a5176619549ab82e10a762ed45d183131755017e0c58639253e017a151cb7f00bf017c0f28aea80bf062c5d683a90caa0b84978875d0a761d545d18ba901b603a43e98bab01ae13ac2218bb50e72017c018904e80ef0b8403b42878456077c13c426382ee077c13441a582fa077c114415b83aa077c0c5414d80b2077c0c5821302f903160b381df033102e611b81df031101de17382e500ee0fc415194fb00ee0fc415190b7050e000c0a6831f04c60a9417282a705e20b9c0d280c52a32084c1bd82ed05ee3f4426e851b053618141b2815b117a0324274816529fa02e217bc3a905470a940f282a285e70ea43e940c7818e059418742f18176030c912815a85df079460642eb808e011426642db9e1e03fc7cc418f831e07d40b342d3896e012c9984245892e4884122400180025362167c0010d290b360008680859300041bf41bf800206fa161c0012a050af600094ee856f0004a1142b380025132158c00122250abe0008b12855b000459642a78002333a152c00118650a8e0008b3e85370004692429980022fca14bc0010b810a4600085c2851b00042e342878002340a13cc001179d09d60008d5c84df00046b34269800231ea133c00116d909960008d8484c7000468e424780023202120c00117dd08ee0008b90846f0004639422b8002313a114c0011885088e0008c5c843f00045ac42178002364210ac0011af908360008cd2841700046a0420580022d1a0ffc0011a8507f60008d3883f700046a441f78002352a0f7c00116a107b60008b7883d3000457c41e780022dda0f1c00119ad075e0008cf283ab000460f41d3800233b20e8c00119c5071e0008b248377000466141ab8002) (ReplayFast.packedGroup 6 0x177c03c81290059052e23d86dc829311ec14b414588f60a320a1c4990395050624d81ca827b125c0e5408d811a072a09bc523039504b62db81ca8257123c0e54125891a072a091c48b0395048624281ca823b12040e5411988fe072a08bc4a30395034624e81ca819f0344067410b8d6e042a02ec40d00b9043e1458674820f00842ae41018db6047207ec425009d027e0bc809e803b0afc00e40fb8d3a0b4a052c1c3266e0422010c021014a1eac95580c7095201fc978814281e714742e9851880430e9c94080f30dce0e9c0108b4481e70e9c37380fb009e087c0fe8001042e0f9408f8da304e20d7c09e822304ca1dbc07940fb874e2d1207ac6050c1a05da079c2ed06fa053c08c94e70c2d0396072905b01ea3e5a072c1012561038e0e1935b0211038662b81df17a503760a680c481a30484868858f238d033e86591a70b1246c2065c0dd01be2fe2063c63905f5022e04581ca817b14ac0e540a9a0de06fa03cc07904a201e401cc13327fa018c01281eb007101e65a2807900c60e740ad80b900ee0a2414c8f6d0eda51d203cc33f074654ec0ad80fb01ae018c03c81cb031207ec054853108861c2c7f7875b1fe901e60ad8063039601dc05c826300f20a62055d2cb25f9027e0de8ae6812706d40bd81be804706b4011408f88ce072a035c08f039500fe25f803f0395015e02b81ca80c7086ca2b865680b3110c0e5403980b249ec54a8003048e0a9c6ad813b07d208dc38591f70bf202ec1118039056e1a0c9b482a505be0b2202cc1d505ca01640998003048e0c1406580c680b307541728223084a2d1201cc6d1007100f660b822b249e09a430281d507d20a9414483f106820e7c36a813105ce10bc157819907960e04044803d045a0984123942d00b20844196876d25da3db43848237058a018c448883303ae040c290875f268203a481940638512075c224405984be51dc440887a808707541f4828905fe305c11582e7033201641bd822d007a51dc43f8883111621f422480f504bd00f605d9225054100ae0b3817d04260f8c41e82bf0106505c05e8279032a145c873401f80ee0afc05382e5007a20f447a875d0396003c00f802b072a077c062814d20524084129901f07aa24640c59022805701dc07187d7034a033c0628181050d00a613780c4803f007c912853e803f029c03b82e5001e1d5400180ed23be04b417580a100ea01c41f890b701c600f420881b90eba148404180bb294e13d408191d91082210c0d4888b10e216a43ca8043005600a400f404383c60684087820c8057220414483e900560b1c14f824b035500f603b80a707da0e7415f88f5082206e417281df052a2f24007842f282e038c09683c92942527c06780c5050e06c4144819107d202f444690330672405a014c1cb00ee01d403780db207e122c820401f80de410c00f928100ee0afc0eb401f803e025403790430022006c07c80f122e23fa40558b4505ca034200fc09300e242f403790430022076401482e5003e2d12014c22100b243ba00cc5a30fa1003e3f283f3216e028a005c56100031f9400580a30c26000400786e90f8a1f1c8fa845f0eae08640cd864c801f006400083ab0752018c01e87e50016028c3098179268e0a4c9ab814b2556070c00180d700d600a48fa87810f864fbc0e481cb00ae4e340d3830103c2010c18181c500be1744142829d001d010e06b80e1013e010c12b85891ff900a63f28187014500063f2800b014619543ad803d0fca002c051814b00c603943e987810392184c95593570fa24bbc32a8521268e499481d800101e6095c0f582f9005100063f2800b0146184c91583c50782499400c80e50eca4aac9ab87d1081e00f40a5829300020b7c16c950f254e0524a1e40f38386035c0e583030b5e03f407981f5171903f60f5813681cf30bc0ef8bbc81cb1f9400580a30c2619442f5865500021bc437487570c260392031c03d0fca002c051956b0a76018c6f940e5a3ea48ac3bb83c50aa9027e2d7804302b2077c5e640438086431423f90ca80870ac424590c0807b1f9400592f10145008e0a081be8033008c57380190fca002c051875b207500663f2800b0caa028a005c019030e002a00cc665168a0874374802300060f540e1400ba4ca002c9a38544801700f493280010016176439481f300320f0c1e083c50ebe328429d820901fa2bba005c66524ca039c91586130016010c3c0809f01ca2bba073c00b007a010c3c082090002027c3af926507860f041f987f501fa2bbc073839905d2055c11e853d04824aac92140e78412089411980e681fb08941cd82ab01cf0db411c82e88087000404f875f24ca47d4ab88aef0736010a005c00b24ca184c3328b44801749949ad8b45000248ac1e2800a815f3ef47da85871f81027e01e926500021bc43ae86e90df2082433282e9168a09cc309865308e500f63bb81710bc2113a00cc6e90de2000404f81f30eee0f14386400b88e600262f5865080031d4c3a780e724ca15143aa80e70fca028c1c9800b015e4994004800107361f4c3c083d50fa24bbc0c681cb044a1c0c00c866505d1006611a808300020b8c13b8097123647c4a0d825b01ae0c2c01e820a8013039c9328755015e1f94051800b036e002416f82e705c60e643e987d10f021e543d992ef044a00643818aef046a)))) (q (q (ReplayFast.packedGroup 6 0x22406b82e105ce01840078005007e02e403c82f90196024c7db83b704fe1d7a03cc00f007e02e4002806105ca017c04482f901ae0b84173875d0a7a032c0538fb723a61aa4071403f800a003c172805f01120be406b82e105ce03a406580791dfd001600782e500be022417c80d705c20b9c05480af0582036478a8f07007e3c1438f80051e26037c78580f909ae3bfc16d948b1ab1037e3ad80e91e1e3bfc3f3815e807f3c1c01f875d0a7a3c34129811d01be3c0a01fcf071e16135c78787591e1a00fc129835b1e05036617382e5015e003c13f91d30d520364071c2e702361f4a06cc2e725e2029a057c00f01520184172805f01120be406b82e71e0202e40578fd102362514053853d000d02e617082e725e223d2057c06105ca017c04482f901ae003c0548f011fb60b841738fb7128a001c3aa875d1fae13ac7ea85cb04a6200c7e7945d1fb1003e172805f0112018432b815b001e036414c409381960be43aa80ae80c30184172805f01120be406b82e105ce03a406580c500f23bfc04980af8a4e3efa049c2e501ae0b9c212875d0a7a3f0c053811b02f23ee40aa8fb30fa63f04591813d1f7501e606580e905f2035c2938fbf0eba14f47e181171f810186172805f01120be406b82e105ce01e4054809300c202e405380af1e1a1d5412780e91e223c0c77f851301bf0d6c78440b980be0b9c17082e50112035c17c80790152024c030853d0a4e3c2c8018a19049e09647df8fdf1fce05fc5af824309fe172a057c0a7026e3c2a049c07900c20ea402f807925e2022417282f90152024c10880d705c203f405c8c650c1e0b9c97882e111ea0b9402f808905f2035c00081870fa2517494586b9253e038c2f485dd287a068c05781c10e16057a05cc0e7040e0164072409380f202a4172805f01120be406b82e105ce02e432a875d01d2024c06d8eff1f86046c12c8fb8812701e4170805f05ca022405480b925e219543ad875d01e6183c63280e30c1e19442f48c6501d20be406b83a905e61f443c392ef01260c3407e81a301be02ba07ecf0504b23c32049c26d1646177404940f380f2017c172808901ae0be405c92f10caa1d74086805907521f4c04880e59fc609647f940b980f202a4172805f01120be406b82e105ce06fc0f881e507be2e0c14a8b85045a4bc40538f03258e0aec77f40a9a5e2023203cc089118e06fc17282e700f20374044c05f05ca0b9c04480a901ca06fc0f280b917ee4ce4a4382ee81cb0b94173801d032606ec0d087b9290e028c08f817281530b84173807717f2079407281be81130b9417380a900ee499caa494a701ca06fc0ba81e501120bf4170807726720394074816f182e30c461b8c271ea2054c33c8f1725e23d3c28992431e91039630a819a81530b8407483f100be0b9417380a9037e0074076819300f242dc06f80a30f72078c106822d06f602f62f980fd206502a602f82e502f2079404480a90173075460b87b9014502a606f82e101d2017c29382e505ce4ce493380bb02ea040c790884110860bd4473888112e6308c1f08c8a80bf0b9417082e70152017c0df80df017203a40f282371832300c99c92670512022463b80bb294e05d45cd8739111a3ca444087530cc61d5449780e504023c6c12794768173017c0df81f103ca2e2a02fc2e500be074c03c820b07c60b9c0ae821301520a2417080df01720fc400e951901d208dc0768e0502c6045413a40b98172017e17280a90326035c97882e101d2017c12b80df017a3efc3aa84eb1f8e1ce463b405f85ca02a40c992f101b602f40ef865500be1d543ae828909d62fac39c80f320c6048c83440f397361ce444888b301e5064e30a801d032902a6170807703262eec30a8c2d03ca02a40cdc003032b4aac076419385c2077c616410d84d2064c62c81f503f22e340868b0e8327000463e819318de0b841728c2f0f72306a0c9d06f04d1062e3ac84b10a0106261ad9293282e00fa0c0c3eb07d2017a0bec08f025a414208dc3a9023505ee25492aa82ef012c09a4171a5561784254928b006505360bd8b7c825318e422584ab032e169208dc11b25e203f208dc14d025206a40b880750142012c022817701c205f40a781df00b20e8c08d80c11f91046e08d81f5187105f60b88075014203f430795750bb905de0b88075014203f40bb860f0bba151c4b7417781fa04a40d3814d02e205dc0c6858d03860a8c9554177831a01d40508045009605f40c58b8a82e3053409480fd034e06a40b880d302ee081c0c0875d0312064c0708059029f077c0a740e183ea03820c9d097038a3fca0c4c189232a063402c819181c207ac5c5418d97aa07ac5c64189831a063c0e1858d0311063e31c85a50bc219420c6cb8b171a01642c690970386156c2d487c3233506260f58bd4830305340bb82070252034c0d381a9030204f40918fed218206240ec92092091062612b80f120920b7447a4181840e06040c48b8b171a062e02c8ff101e24824825418989e204749398ff08303077c0bec20703d603845ea80592186482418d417b83d62e620bbc0fd0352183c18480fd0c1e05340d4804b2aea05620b8c65501f9056630794da82af445c880811921f100262f18008829f07d462c414da0de03f2094c10d01fb0e8c1d48306805b109418280fd000647dc93d81c30bc2) (ReplayFast.packedGroup 6 0x1bc04a84b501b203fc06f8031034605ac25e916b210e44a435b806280df1104090811b00f2459c025944301a240fc8b280b101e23f9201ac0fb0242012c037803505a2004ca2180a102ca414c03990cb03b244fc125803b867a2ff201ac06f007603ec05c81210236025425a80d901fe037c01881a302d612f419891af213a00d489f406f807603ec05c81210096046c2bf81790d1a0964085943d27ca06bc25a814501be22bc25e893700de049a085c68d0242012c0d1803301be12d422580b1288601cc088810b1fba03c481a4111a03203c47e6403b81f604840258179234e044484d81a30066432406f84b5089602c48f880731ff246a401d913c8223048407d91a704b2012c08d81110b0650f443593b8824f44fc83f90db0b0649440a240358616092c01a40638ab6018c0a44121809601d425580a0823f1a2c085401b827a46ca009c0130036028208ac115023204f484e4115a12e048c848410da2ba048c8ac40f5823a04648e440e18246467201dc03b067a111201fc061007e016407040ed81ea151c0d180ec800f1134003404d809a001a083c177000d03fe094800681fb05c400340f9831e001a07ad57f000d03ce0bd8006806700cc00340ed82b2001a075d10f000d005e00b80068013002400340c7818e001a052c0a5000d039e09a800681cb0c3400340e3820e001a055c0ab000d037e0cb800681bb0bf400340db876a001a032c065000d036627d8006819b37cc00340cb8716001a064d263000d0316955800681874a7c00340bf928e001a05ed2f1000d02e631c8006816b183c00340af8a76001a054c655000d029e328800681471854003409da5fe001a044c0070bda1794328406f8d6e480a02bc4c100ad00e6044806e800f001c01c406f80de3d2a049c1a3295502260ce820e810f03840c84081aa52490203cd16901f6456203bc5131fee0474806404d809a55da037c1851ee9013e15a87d0807300e45a2804f250100e65a280392501018e924814a80c3053c0c6405fa5de1fdc92e895e80bb42cc7a6824d2171013622687c905020e1c35240198bbe178400c402d9fe604648054025800a14f429c805d004a07e40df804d026600b2012d281004a013202ec53d1689014e0fc81be8087010c02985890b1e4142029d01b2031010e82a90650b0e407201fcbd500b22f4a01ecfa9027a3e1201bc0372096414408e9060806f00dc824813d20a500de08c8123209900ae014900b1ff604647f9402980523fc408e8ff88053048c09e8fec8007000c076401f816a007a013c3ab02350096031802523ed007e276843c803b199c495400f825a0ae2002c00520de001e03b801d05120b940ad82e505ce0b84002800f004e00f40038036803b00f401b8027001e001417282e105ce001c17382e1003a007c234809c803f0b940078027006e00741ca8417007a01dc040801f0476030c982401f8102056c1f280bf010d007601f803d006e003c01382ff000a0b9417082e7000e0074a91883d1652088493e8539291602340eb8f2e803b0b9c1728077001e009c01b803d00a600fc17f82e10752007c0ad801d0eda55b40468043005602fc884802880873d541168286803f505c11f807d036500761f28287081614d2003c077003a03b417f861f1fa6049c274816907e2067c1d4804305aa0a0c06d88f5003e01d481380070242408a029c1b900860b0a01fc07705ce0b940d08289007a00dc007802707ca0bfc3eb81990372104406283f1063e42dc0b682cf0ede20ec43f8895053e0c6405d80bf022213340b3403d85ce0b94013803705fe00f420b885b01b900f603b82e705ca009c16680db082206e401e81a10512003c17f87d700a60b3c02e94ed037622340108b9b02e500f60138213006e01dc00282e505c20b9c16680db02b60074076885b244a187c7e98127019a05a403b841700a60dec11680bd00de0b5201bc0050cae187c7e982e50cae0fc401382ff000a187c173819f001e01dc1708111007a071c15682af01b600dc01f86f7025e0cdc1998f1c807f0abc0dc821300ee0a241f287d706ee03ac1cb81ee806f01dc32b803d055e036c17381c7004e0b94156821307e20bfc002861f033e0b84053803701d23c6201ec2e50cae009c007807703ca010a01bc08d0116071a013c027007e00dc1a081ed03ca04c201bc03f052a01dc209803f004e003c3eb82e505c20b9c02f803d03de0abc15681b901b618dc14483e908922234448880f10ca076c1a28036807b195c0f2803c80bf06640f281c6807f009c10281e50451009e002803f24f6009c09f81f6804f00fc03b801d01da001493d929d244a032491681270452036c172820d006e1e541d48026807f069400782e503021f5c03b82e1073a2f249808401082e0a1c0ad8081007e14843aa80e903ae1ce401b82a90676411201fc07705ce4c040628417050e08b4172815b073a003c0c0800505c200fc02f80070582062c0c49145225609747b4856f23a5017e14480ff01f20a7c9c98448807f01dc172930102b60a245e4808105ce031420b828707960f241ce83ed001e00141708211065a0cac3b6813901ea017c01f870925da074407884e080bf1dec162403f818a1d7c9a085c501f21f443ca8036801f00142ec800f0146105c42d80050bb20a62007c1e703ca04ea002c2e500be)) (q (ReplayFast.packedGroup 5 0x25bc00e8007085200348d5801b2319003607a8012800f02a4005896f000a00743e880010212000c057852102f2021c264862d011e005c00380e5006a06c400680d3241200ac0788036801b1e544b7824904d60064014800d227e04f489a4029a19604f4860400d80d20cf400683890d7a229496e91ed082608ba00cd0c9234e462408f913c802f018401f858d2311004e07091988017004c0388017017a02e406180c50016019c37c83ab0122006493b80568017031405c80c300e205a405e8029005a49040b086730cce00641d1800a805b004c0148071017202f416880c50bc212f40618065002e015c0488581000a00cc02b8511011a3d7435d8031009100a63ae80a8802701c40b480b900ca005c05e8013036202a40028107005248249ef875d08ca00dc3aa80f100ed00a623286f9010e0b8c06b82f9005200b2038c0bd01fa06cc05e83a30172019406180f901e606b43d7808080df060c7ac4063800a2b9a02cc1f902a1013e0288055017d012679d8f3d02463cda023cf4b1e8e04f47a64045808a2c740f28bfe808b07ac0fc8afe808301040228ed102863a72022c11702823a5a020cdd31b9e04f46e3400d830a00343ff402f805e3e440918fa8805f049408b91b0803b00740174033829a07d4019403b964606d2019c1df17fd007600e91750232457a00ec465023a0432009c0b9019a00cc009809b012e09b422e801d01d900ce05c80cd006500d608981eb03be2f72017c02f22d100ce009803305ce0eac04d857f02f200ec06e80fd0fa2068c2d0803500c2021c02c918d23164244214815504ee43d201dc09b012e03b404d80b90a8e03ac0d1836880671be400940318ab60182009c031002602a2018c0b900e201d401985e1014d00be8ac813d22cd004e0098031023600ec04c8045008e06bc0178041210e421484482b5027a422a020c0bf009216848ac804122cd01263e882b5018d00be08d803b008e06bc01785a1009d01062ac800500c100be3ae8047008a02fc04c8049002615fc0bc802f0052018c08a813d038a010487a406382f2426c87f81c5008309640a6842502a900be8c591a702ae42747fd830b0ab200bc4278909052100ee01280a0806b45648b39169048a421a018c0b9016a02742a385d70bba03ac04980a0802702e4009809d0bae112a009c04b00261aac02080aa802703ec090804b0236020c01a910121d200c41688013014203dc0b28073215a436c0ec8253007500c605c812101f600d488090ff009615fc0bc8095096a036407f80df015600c40d1816b097a1a1488190770202018a01ac0b90242110408d857f02f200d48b380790d1a) (q (ReplayFast.packedGroup 4 0x3c02d92e100fa1182007c00b001a070c0128003015e06fc02790790ae209b400080db015a032c00782df0089003e096866b00d63d7400784af06c2103a009c025000602bc0df812d000210e416e8011009e028c08781bd25a20734a53808925c200e43aa8825000d004602780e7017e10c4011400d80062b9a005c001000600942194001800a00440128003015e06fc045800d01d2148400b857d18ae30a4000801518be3184005897307f623c442480130205005e00180af00a5005601080e302fa0292009c0bb0191004600180af03ca06fa006c00300c5002e62b8c150f7230a2003c003000a09f2001c0bd01521d74005800700061f443e992ef0076015a001c00700160004084800307520e8c1d5800d00ae246492192ef260649740088667044e00cc7ae80130b12023401e40139eba011c08b805c801b0e6c003800b015200040848003015e15c40068013009a1172009c7c9015a0eac1d1801100a20154238808f0026005c00a8117235243fc84d913d0d12041434b40159eb2012478480151f1d005e84e91011ff646bc00ac311192e03045cb401384aa01ba006c5710f861a9c042826d2a1e005402180cf001a04ac09182b8801b033c0068f8b01de3fe2006c02f022e16247a44007804e02a405787d3000e012c9a140078016) (ReplayFast.packedGroup 3 0xa9000a1d740058003015e06fc0128001001a003c004808b013e015c573932f01461d540098007038601ec02f925d00b2011a003c0b90bee4e2c3e883270006004400340139baa372409e8dd08023166c0a3950f12bd003e007800d00160004057802500060044009875d05ba015c020932f24ba01fc2cd9241017219c457380a3002a4b4400f80d50bee02cc1e682d8802b028c0e7924507820f1405b82d8802700943a887430abe015a008c00b015e008a007c00b015e008c001806d0172029c0518ae6801b003406e80af001a0094001800b00020b7400880a3021e070c00980c90782)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33755 : (runProg 6 (evenMask 217) (s33755,get4 s33755 0) p33755).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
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
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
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
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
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
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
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
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6495 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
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
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h16 h39 h72 h79 h80 h88 h103 h108 h120 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s33755 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3211,(R Z7009 u108 108),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4227 u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1553,(R Z5198 u79 79),Z1553,Z1553⟩,⟨(R u45 Z2333 45),Z6104,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u65 Z130 65),Z3528,Z7224,(R u65 Z130 65)⟩,⟨(R u88 Z1032 88),Z4471,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1821,(R Z5298 u79 79),Z1821,Z1821⟩,⟨(R u113 Z2519 113),(R Z6506 u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3719,Z7533,(R u16 (R u8 Z371 8) 16)⟩,⟨Z1309,(R Z4922 u79 79),Z1309,Z1309⟩,⟨Z1973,Z5520,Z1973,Z1973⟩,⟨(R u113 Z2714 113),Z6717,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z569,(R Z4055 u79 79),(R Z7726 u128 128),Z569⟩,⟨Z1421,(R Z5059 u79 79),Z1421,Z1421⟩,⟨Z2193,Z5724,Z2193,Z2193⟩,⟨(R u124 Z2983 124),Z6842,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3317,Z7084,(R u65 Z27 65)⟩,⟨Z930,Z4276,Z930,Z930⟩,⟨(R u93 Z1594 93),(R Z5220 u79 79),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2365 109),Z6172,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R Z190 u72 72),Z3575,(R Z7264 u128 128),(R Z190 u72 72)⟩,⟨(R Z1117 u24 24),Z4533,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1837,Z5357,Z1837,Z1837⟩,⟨(R u113 Z2553 113),Z6552,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z482,Z3759,Z7554,Z482⟩,⟨Z1344,Z4943,Z1344,Z1344⟩,⟨Z2030,Z5572,Z2030,Z2030⟩,⟨(R u120 Z2773 120),Z6740,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z585,Z4099,(R Z7769 u108 108),Z585⟩,⟨(R u124 Z1454 124),Z5087,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨Z2235,Z5782,Z2235,Z2235⟩,⟨(R Z3023 u60 60),(R Z6864 u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3392,(R Z7121 u108 108),(R u1 Z44 1)⟩,⟨Z984,Z4331,Z984,Z984⟩,⟨Z1712,(R Z5241 u79 79),Z1712,Z1712⟩,⟨Z2435,Z6260,Z2435,Z2435⟩⟩,⟨⟨(R u8 Z262 8),Z3633,Z7353,(R u8 Z262 8)⟩,⟨Z1160,Z4599,Z1160,Z1160⟩,⟨(R Z1868 u108 108),Z5402,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2590 49),(R Z6604 u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z506,Z3818,(R Z7604 u128 128),Z506⟩,⟨Z1370,Z4977,Z1370,Z1370⟩,⟨Z2083,Z5620,Z2083,Z2083⟩,⟨(R u120 Z2818 120),Z6761,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4146,(R Z7816 u128 128),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1484 93),Z5110,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2264,Z5977,Z2264,Z2264⟩,⟨(R u124 Z3080 124),(R Z6894 u108 108),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3463,(R Z7152 u108 108),(R u1 Z92 1)⟩,⟨(R u88 Z1016 88),Z4415,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1762,(R Z5267 u79 79),Z1762,Z1762⟩,⟨(R u49 Z2496 49),Z6407,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u39 Z320 39),Z3675,Z7495,(R u39 Z320 39)⟩,⟨(R u120 (R u88 Z1236 88) 120),Z4704,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z1945,Z5458,Z1945,Z1945⟩,⟨(R Z2651 u56 56),Z6656,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z537,Z3873,Z7695,Z537⟩,⟨Z1395,Z5015,Z1395,Z1395⟩,⟨Z2157,Z5688,Z2157,Z2157⟩,⟨(R u49 Z2895 49),Z6803,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u16 Z780 16),(R Z4196 u79 79),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u29 Z1504 29),Z5152,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2314 109),Z6032,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6964 u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3234,(R Z7015 u128 128),(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4234 u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1557 29),(R Z5203 u79 79),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2337 45),Z6126,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u8 Z158 8),Z3534,(R Z7241 u108 108),(R u8 Z158 8)⟩,⟨(R u29 Z1044 29),Z4494,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1825,(R Z5306 u79 79),Z1825,Z1825⟩,⟨(R u49 Z2524 49),Z6520,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z429,Z3726,(R Z7539 u108 108),Z429⟩,⟨Z1317,(R Z4926 u79 79),Z1317,Z1317⟩,⟨(R u39 Z1983 39),Z5533,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2734,Z6722,Z2734,Z2734⟩⟩,⟨⟨Z573,Z4066,(R Z7734 u108 108),Z573⟩,⟨(R Z1438 u60 60),(R Z5063 u79 79),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨Z2199,Z5737,Z2199,Z2199⟩,⟨(R u124 Z2987 124),Z6848,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3324,Z7089,(R u65 Z31 65)⟩,⟨Z934,Z4289,Z934,Z934⟩,⟨(R u16 Z1625 16),(R Z5224 u79 79),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u45 Z2385 45),Z6200,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z194,Z3585,Z7285,Z194⟩,⟨(R u88 Z1122 88),Z4546,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1847,Z5368,Z1847,Z1847⟩,⟨(R u113 Z2557 113),(R Z6565 u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z488,Z3765,Z7579,Z488⟩,⟨Z1353,Z4956,Z1353,Z1353⟩,⟨(R u39 Z2035 39),Z5586,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2777,Z6744,Z2777,Z2777⟩⟩,⟨⟨Z605,Z4115,(R Z7779 u108 108),Z605⟩,⟨(R u124 Z1458 124),Z5092,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R Z2239 u108 108),Z5816,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z3030 124),Z6872,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3399,Z7128,(R u65 Z64 65)⟩,⟨Z989,Z4351,Z989,Z989⟩,⟨Z1733,(R Z5247 u79 79),Z1733,Z1733⟩,⟨(R u16 Z2455 16),Z6276,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z282,Z3641,(R Z7363 u108 108),Z282⟩,⟨(R Z1172 u24 24),Z4651,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5411,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2604 113),Z6620,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z510,Z3843,(R Z7612 u108 108),Z510⟩,⟨Z1380,Z4991,Z1380,Z1380⟩,⟨(R u109 Z2115 109),Z5645,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2831,Z6770,Z2831,Z2831⟩⟩,⟨⟨(R u16 Z684 16),Z4162,(R (R Z7822 u108 108) u128 128),(R u16 Z684 16)⟩,⟨(R u93 Z1489 93),Z5128,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2268 u60 60),Z5992,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),Z6907,(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3488,Z7159,(R u1 Z102 1)⟩,⟨(R u88 Z1020 88),Z4430,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1789,(R Z5272 u79 79),Z1789,Z1789⟩,⟨(R u113 Z2507 113),Z6420,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z3682,Z7513,(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u88 (R Z1248 u72 72) 88),Z4905,(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨Z1949,Z5468,Z1949,Z1949⟩,⟨(R u124 (R u120 Z2659 120) 124),(R Z6672 u128 128),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z547,Z3877,Z7699,Z547⟩,⟨Z1406,Z5027,Z1406,Z1406⟩,⟨Z2161,Z5701,Z2161,Z2161⟩,⟨(R u113 Z2933 113),Z6810,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u16 Z784 16),(R Z4203 u79 79),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u29 Z1509 29),Z5160,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2318 109),Z6052,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3176,Z6986,Z3176,Z3176⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3259 u128 128),(R Z7030 u128 128),(R u65 Z19 65)⟩,⟨Z883,(R Z4248 u79 79),Z883,Z883⟩,⟨(R u29 Z1567 29),(R Z5209 u79 79),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2357 109),Z6136,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z165,Z3542,Z7248,Z165⟩,⟨(R u93 Z1082 93),Z4514,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1829,Z5322,Z1829,Z1829⟩,⟨(R u49 Z2528 49),Z6536,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z459,Z3733,Z7543,Z459⟩,⟨Z1327,(R Z4931 u79 79),Z1327,Z1327⟩,⟨(R u39 Z1994 39),Z5540,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R Z2757 u56 56),Z6727,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u16 Z577 16),Z4075,Z7742,(R u16 Z577 16)⟩,⟨Z1442,(R Z5068 u79 79),Z1442,Z1442⟩,⟨Z2210,Z5745,Z2210,Z2210⟩,⟨Z2991,Z6854,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3335,(R Z7094 u128 128),(R u1 Z36 1)⟩,⟨Z958,Z4294,Z958,Z958⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5229 u79 79),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2395 45),Z6216,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3594,(R Z7313 u108 108),(R u65 Z221 65)⟩,⟨(R u88 Z1133 88),Z4556,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1854,Z5377,Z1854,Z1854⟩,⟨(R u49 Z2576 49),(R Z6576 u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z496,Z3793,Z7583,Z496⟩,⟨Z1357,Z4965,Z1357,Z1357⟩,⟨(R u8 Z2043 8),Z5598,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2787,Z6748,Z2787,Z2787⟩⟩,⟨⟨(R Z615 u108 108),(R Z4124 u79 79),Z7785,(R Z615 u108 108)⟩,⟨(R u29 Z1470 29),Z5097,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2246,Z5868,Z2246,Z2246⟩,⟨(R u124 Z3034 124),(R Z6882 u128 128),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3417,(R Z7138 u108 108),(R u65 Z68 65)⟩,⟨Z997,Z4378,Z997,Z997⟩,⟨Z1737,(R Z5256 u79 79),Z1737,Z1737⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),Z6349,(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩⟩,⟨⟨(R Z294 u72 72),Z3649,(R Z7377 u108 108),(R Z294 u72 72)⟩,⟨(R u88 Z1180 88),Z4666,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R Z1920 u103 103),Z5432,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2614 113),(R Z6630 u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z519,Z3852,Z7618,Z519⟩,⟨Z1384,Z4997,Z1384,Z1384⟩,⟨Z2133,Z5654,Z2133,Z2133⟩,⟨(R u120 Z2872 120),Z6777,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R Z719 u80 80),Z4171,Z7835,(R Z719 u80 80)⟩,⟨(R u93 Z1495 93),Z5138,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2302 45),(R Z6004 u108 108),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R u124 (R Z3103 u108 108) 124) u128 128),Z6948,(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3498,(R Z7172 u128 128),(R u65 Z116 65)⟩,⟨Z1024,Z4446,Z1024,Z1024⟩,⟨(R Z1812 u103 103),(R Z5279 u79 79),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2511 113),Z6436,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3688,Z7517,(R u16 (R u8 Z355 8) 16)⟩,⟨(R u29 Z1261 29),Z4911,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1962,Z5497,Z1962,Z1962⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6682,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨(R Z561 u79 79),Z3882,Z7706,(R Z561 u79 79)⟩,⟨Z1410,Z5042,Z1410,Z1410⟩,⟨Z2182,Z5711,Z2182,Z2182⟩,⟨(R Z2969 u60 60),(R Z6817 u128 128),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),(R Z4210 u79 79),(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨(R u93 Z1529 93),Z5181,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2322 109),Z6072,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3183,(R Z6994 u108 108),Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3267,Z7059,(R u65 Z23 65)⟩,⟨Z920,Z4266,Z920,Z920⟩,⟨(R u93 Z1581 93),(R Z5213 u79 79),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2361 109),Z6154,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z182,Z3566,Z7257,Z182⟩,⟨Z1102,Z4519,Z1102,Z1102⟩,⟨Z1833,Z5345,Z1833,Z1833⟩,⟨(R u49 Z2532 49),(R Z6543 u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z475,Z3739,(R Z7548 u108 108),Z475⟩,⟨Z1332,Z4939,Z1332,Z1332⟩,⟨(R u39 Z2000 39),Z5554,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨Z2769,Z6734,Z2769,Z2769⟩⟩,⟨⟨Z581,Z4086,(R (R Z7753 u108 108) u128 128),Z581⟩,⟨(R u124 Z1448 124),Z5077,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2229,Z5756,Z2229,Z2229⟩,⟨Z3017,Z6858,Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3352,Z7101,(R u1 Z40 1)⟩,⟨Z971,Z4310,Z971,Z971⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5236 u79 79),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2409 109),Z6244,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z244,Z3615,Z7326,Z244⟩,⟨Z1138,Z4582,Z1138,Z1138⟩,⟨Z1863,Z5385,Z1863,Z1863⟩,⟨(R u49 Z2586 49),Z6592,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z501,Z3800,Z7594,Z501⟩,⟨Z1363,Z4970,Z1363,Z1363⟩,⟨(R u120 Z2068 120),Z5603,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u39 Z2807 39),Z6756,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4134,(R Z7797 u108 108),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1477 29),Z5105,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2253,Z5956,Z2253,Z2253⟩,⟨Z3043,Z6890,Z3043,Z3043⟩⟩⟩,⟨⟨⟨Z88,Z3430,(R Z7145 u108 108),Z88⟩,⟨Z1004,Z4399,Z1004,Z1004⟩,⟨Z1756,(R Z5261 u79 79),Z1756,Z1756⟩,⟨(R u49 Z2490 49),Z6369,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3656,Z7490,(R Z299 u72 72)⟩,⟨Z1200,Z4676,Z1200,Z1200⟩,⟨Z1937,Z5452,Z1937,Z1937⟩,⟨Z2626,(R Z6641 u108 108),Z2626,Z2626⟩⟩,⟨⟨Z531,Z3857,Z7688,Z531⟩,⟨Z1389,Z5007,Z1389,Z1389⟩,⟨Z2151,Z5666,Z2151,Z2151⟩,⟨(R u120 (R u88 Z2879 88) 120),Z6797,(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨(R u16 Z729 16),(R Z4190 u79 79),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1499 93),Z5143,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2308 45),Z6016,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6957,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3506,Z7207,(R u65 Z126 65)⟩,⟨(R u88 Z1028 88),Z4452,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R Z1817 u103 103),(R Z5292 u79 79),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2515 113),Z6495,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3712,Z7525,(R u16 (R u8 Z362 8) 16)⟩,⟨(R u93 Z1292 93),Z4916,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1967,Z5512,Z1967,Z1967⟩,⟨(R u124 (R u120 Z2672 120) 124),Z6696,(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩⟩,⟨⟨Z565,Z3886,(R (R Z7717 u108 108) u128 128),Z565⟩,⟨Z1414,Z5050,Z1414,Z1414⟩,⟨(R Z2186 u108 108),Z5718,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z2975 124),(R Z6838 u128 128),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R Z4215 u79 79),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u93 Z1533 93),(R Z5194 u79 79),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2329,Z6084,Z2329,Z2329⟩,⟨(R Z3206 u128 128),(R Z7002 u108 108),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3216,Z7010,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4228 u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1554 29),(R Z5199 u79 79),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2334 45),Z6108,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z141,Z3530,Z7225,Z141⟩,⟨(R u88 Z1034 88),Z4479,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1822,(R Z5301 u79 79),Z1822,Z1822⟩,⟨(R u113 Z2521 113),(R Z6508 u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),Z3721,Z7536,(R (R u8 Z376 8) u24 24)⟩,⟨Z1311,(R Z4923 u79 79),Z1311,Z1311⟩,⟨Z1974,Z5527,Z1974,Z1974⟩,⟨(R u113 Z2719 113),Z6718,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u16 Z570 16),(R Z4056 u79 79),(R Z7729 u128 128),(R u16 Z570 16)⟩,⟨Z1424,(R Z5060 u79 79),Z1424,Z1424⟩,⟨Z2196,Z5732,Z2196,Z2196⟩,⟨(R u124 Z2984 124),Z6845,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3318,Z7086,(R u65 Z28 65)⟩,⟨Z931,Z4280,Z931,Z931⟩,⟨(R Z1604 u79 79),(R Z5221 u79 79),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨Z2382,Z6184,Z2382,Z2382⟩⟩,⟨⟨Z191,Z3578,(R Z7272 u108 108),Z191⟩,⟨(R Z1118 u24 24),Z4534,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1838,Z5358,Z1838,Z1838⟩,⟨(R u113 Z2554 113),Z6556,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z483,Z3761,(R Z7556 u128 128),Z483⟩,⟨Z1347,Z4946,Z1347,Z1347⟩,⟨(R u39 Z2031 39),Z5575,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u120 Z2774 120),(R Z6741 u108 108),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z593,Z4103,Z7770,Z593⟩,⟨(R u124 Z1455 124),Z5088,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R Z2236 u108 108),Z5788,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z3026 124),(R Z6867 u108 108),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3393,Z7122,(R u1 Z45 1)⟩,⟨Z985,Z4343,Z985,Z985⟩,⟨Z1723,(R Z5242 u79 79),Z1723,Z1723⟩,⟨(R u16 Z2442 16),Z6264,(R u16 Z2442 16),(R u16 Z2442 16)⟩⟩,⟨⟨(R u8 Z263 8),Z3635,(R Z7355 u108 108),(R u8 Z263 8)⟩,⟨Z1161,Z4603,Z1161,Z1161⟩,⟨(R Z1869 u108 108),Z5403,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u49 Z2591 49),Z6608,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z507,Z3823,(R Z7605 u108 108),Z507⟩,⟨Z1374,Z4978,Z1374,Z1374⟩,⟨(R u45 Z2084 45),Z5633,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2820 120),(R Z6763 u128 128),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z671,Z4147,(R Z7818 u108 108),Z671⟩,⟨(R u93 Z1485 93),Z5120,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2265 u60 60),Z5980,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R u124 Z3082 124),Z6895,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3464,(R Z7154 u108 108),(R u1 Z99 1)⟩,⟨Z1017,Z4422,Z1017,Z1017⟩,⟨Z1763,(R Z5268 u79 79),Z1763,Z1763⟩,⟨(R u49 Z2502 49),Z6408,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3677,Z7496,(R (R Z347 u72 72) u79 79)⟩,⟨(R u120 (R u88 Z1240 88) 120),Z4707,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z1946,Z5459,Z1946,Z1946⟩,⟨(R Z2652 u60 60),Z6660,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z541,Z3874,(R Z7696 u128 128),Z541⟩,⟨Z1396,Z5016,Z1396,Z1396⟩,⟨Z2158,Z5693,Z2158,Z2158⟩,⟨Z2916,(R Z6805 u128 128),Z2916,Z2916⟩⟩,⟨⟨(R u16 Z781 16),(R Z4198 u79 79),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u29 Z1505 29),Z5156,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2315 109),Z6036,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6982,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3235,(R Z7016 u108 108),(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4235 u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1564 29),(R Z5206 u79 79),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2338 45),Z6127,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u8 Z159 8),Z3536,Z7242,(R u8 Z159 8)⟩,⟨(R u93 Z1070 93),Z4495,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1826,(R Z5312 u79 79),Z1826,Z1826⟩,⟨(R u49 Z2525 49),Z6524,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3729,Z7540,(R u65 Z434 65)⟩,⟨Z1321,(R Z4927 u79 79),Z1321,Z1321⟩,⟨(R u39 Z1984 39),Z5535,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2754,Z6723,Z2754,Z2754⟩⟩,⟨⟨Z574,Z4070,Z7735,Z574⟩,⟨(R Z1439 u60 60),(R Z5064 u79 79),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2204,Z5738,Z2204,Z2204⟩,⟨(R u124 Z2988 124),(R Z6849 u108 108),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3325,Z7091,(R u65 Z32 65)⟩,⟨Z936,Z4290,Z936,Z936⟩,⟨(R Z1628 u24 24),(R Z5225 u79 79),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u45 Z2386 45),Z6204,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3589,Z7309,(R u1 Z195 1)⟩,⟨Z1127,Z4547,Z1127,Z1127⟩,⟨Z1848,Z5373,Z1848,Z1848⟩,⟨(R u113 Z2558 113),(R Z6568 u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z489,Z3767,Z7580,Z489⟩,⟨Z1354,Z4960,Z1354,Z1354⟩,⟨(R u39 (R u8 Z2037 8) 39),Z5587,(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,⟨Z2778,Z6745,Z2778,Z2778⟩⟩,⟨⟨(R Z612 u80 80),Z4119,(R (R Z7781 u108 108) u128 128),(R Z612 u80 80)⟩,⟨(R u124 Z1459 124),Z5093,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R Z2240 u108 108),Z5852,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z3031 124),(R Z6873 u128 128),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3410,(R Z7130 u108 108),(R u65 Z65 65)⟩,⟨Z991,Z4352,Z991,Z991⟩,⟨Z1734,(R Z5248 u79 79),Z1734,Z1734⟩,⟨Z2456,Z6280,Z2456,Z2456⟩⟩,⟨⟨Z290,Z3642,Z7364,Z290⟩,⟨(R Z1173 u24 24),Z4652,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u45 Z1879 45),Z5417,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2605 113),Z6624,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z511,Z3847,(R Z7613 u108 108),Z511⟩,⟨Z1381,Z4992,Z1381,Z1381⟩,⟨(R u109 Z2116 109),Z5646,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2839 u103 103),(R Z6772 u108 108),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z696,Z4163,(R Z7825 u108 108),Z696⟩,⟨(R u93 Z1490 93),Z5129,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2298 45),Z5996,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R u124 Z3100 124) u128 128),Z6911,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3489,Z7163,(R u1 Z103 1)⟩,⟨(R u88 Z1021 88),Z4434,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1799,(R Z5275 u79 79),Z1799,Z1799⟩,⟨(R u113 Z2508 113),(R Z6424 u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3683,Z7514,(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1254,Z4906,Z1254,Z1254⟩,⟨Z1950,Z5475,Z1950,Z1950⟩,⟨(R u120 Z2660 120),Z6676,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z548,Z3878,Z7702,Z548⟩,⟨Z1407,Z5028,Z1407,Z1407⟩,⟨Z2162,Z5707,Z2162,Z2162⟩,⟨Z2942,(R Z6811 u108 108),Z2942,Z2942⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R Z4204 u79 79),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u29 Z1510 29),Z5164,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2319 109),Z6060,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3180,(R Z6991 u128 128),Z3180,Z3180⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3260 u128 128),Z7042,(R u65 Z20 65)⟩,⟨Z894,(R Z4250 u79 79),Z894,Z894⟩,⟨(R u29 Z1568 29),(R Z5210 u79 79),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2358 109),Z6140,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z175,Z3543,Z7249,Z175⟩,⟨(R u93 Z1083 93),Z4515,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1830,Z5335,Z1830,Z1830⟩,⟨(R u49 Z2529 49),Z6540,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z469,Z3735,Z7544,Z469⟩,⟨Z1328,(R Z4932 u79 79),Z1328,Z1328⟩,⟨(R u39 Z1996 39),Z5541,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u120 Z2762 120),Z6728,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u16 Z578 16),Z4078,(R Z7747 u128 128),(R u16 Z578 16)⟩,⟨(R u124 Z1443 124),(R Z5071 u79 79),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2211,Z5746,Z2211,Z2211⟩,⟨Z2997,(R Z6855 u128 128),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3337,Z7096,(R u1 Z37 1)⟩,⟨Z959,Z4295,Z959,Z959⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5230 u79 79),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6220,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3595,Z7314,(R u65 Z226 65)⟩,⟨(R u88 Z1134 88),Z4562,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1856,Z5380,Z1856,Z1856⟩,⟨(R u49 Z2577 49),Z6580,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z497,Z3794,(R Z7587 u128 128),Z497⟩,⟨Z1359,Z4967,Z1359,Z1359⟩,⟨(R u8 Z2045 8),Z5599,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u39 Z2801 39),Z6753,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4126,(R Z7786 u128 128),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1471 29),Z5100,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2247,Z5874,Z2247,Z2247⟩,⟨(R u124 Z3035 124),Z6884,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3418,Z7139,(R u65 Z69 65)⟩,⟨Z998,Z4379,Z998,Z998⟩,⟨Z1749,(R Z5257 u79 79),Z1749,Z1749⟩,⟨(R (R Z2485 u80 80) u128 128),Z6351,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨(R Z295 u72 72),Z3651,(R (R Z7382 u108 108) u128 128),(R Z295 u72 72)⟩,⟨(R u88 Z1181 88),Z4667,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1924,Z5438,Z1924,Z1924⟩,⟨(R u113 Z2615 113),(R Z6632 u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z522,Z3854,Z7620,Z522⟩,⟨Z1385,Z5002,Z1385,Z1385⟩,⟨Z2136,Z5656,Z2136,Z2136⟩,⟨(R u120 (R u88 Z2873 88) 120),(R Z6778 u128 128),(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨(R Z720 u80 80),Z4172,Z7844,(R Z720 u80 80)⟩,⟨(R u93 Z1496 93),Z5139,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2303 45),Z6006,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R u124 (R Z3104 u108 108) 124) u128 128),Z6951,(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3500,(R Z7181 u108 108),(R u65 Z117 65)⟩,⟨Z1025,Z4447,Z1025,Z1025⟩,⟨(R Z1813 u103 103),(R Z5280 u79 79),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2512 113),Z6440,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u8 Z357 8),Z3707,(R Z7521 u128 128),(R u8 Z357 8)⟩,⟨(R u93 Z1281 93),Z4912,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1963,Z5501,Z1963,Z1963⟩,⟨(R u120 Z2666 120),Z6683,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z562,Z3883,(R Z7711 u128 128),Z562⟩,⟨Z1411,Z5045,Z1411,Z1411⟩,⟨(R Z2183 u108 108),Z5712,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z2970 u60 60),Z6831,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u16 Z790 16),(R Z4211 u79 79),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1530 93),Z5185,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2323 109),(R Z6074 u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3202,Z6995,Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3268,(R Z7061 u108 108),(R u65 Z24 65)⟩,⟨Z923,Z4267,Z923,Z923⟩,⟨(R u93 Z1583 93),(R Z5215 u79 79),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2362 109),Z6156,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z187,Z3568,(R Z7258 u108 108),Z187⟩,⟨Z1105,Z4526,Z1105,Z1105⟩,⟨Z1834,Z5347,Z1834,Z1834⟩,⟨(R u113 Z2550 113),(R Z6544 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z478,Z3741,(R Z7550 u108 108),Z478⟩,⟨Z1335,Z4940,Z1335,Z1335⟩,⟨(R u39 Z2001 39),Z5557,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2770,Z6735,Z2770,Z2770⟩⟩,⟨⟨(R u16 Z582 16),Z4087,Z7756,(R u16 Z582 16)⟩,⟨(R u124 Z1449 124),Z5078,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2230,Z5760,Z2230,Z2230⟩,⟨Z3018,Z6861,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3355,Z7103,(R u1 Z41 1)⟩,⟨Z979,Z4319,Z979,Z979⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5237 u79 79),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2411 109),Z6252,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z247,Z3619,(R Z7346 u108 108),Z247⟩,⟨Z1140,Z4583,Z1140,Z1140⟩,⟨(R Z1865 u108 108),Z5397,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2587 49),Z6596,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z502,Z3811,Z7597,Z502⟩,⟨Z1364,Z4972,Z1364,Z1364⟩,⟨(R u120 Z2070 120),Z5606,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R Z2809 u56 56),(R Z6757 u108 108),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4135,(R (R Z7802 u108 108) u128 128),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1478 29),Z5106,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2255,Z5960,Z2255,Z2255⟩,⟨Z3044,Z6891,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3452,Z7146,(R u1 Z89 1)⟩,⟨Z1005,Z4402,Z1005,Z1005⟩,⟨Z1759,(R Z5262 u79 79),Z1759,Z1759⟩,⟨(R u49 Z2492 49),Z6370,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u8 Z308 8),Z3671,Z7492,(R u8 Z308 8)⟩,⟨(R u88 Z1229 88),Z4687,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1940,Z5454,Z1940,Z1940⟩,⟨Z2628,(R Z6644 u108 108),Z2628,Z2628⟩⟩,⟨⟨Z533,Z3861,Z7689,Z533⟩,⟨Z1391,Z5010,Z1391,Z1391⟩,⟨Z2152,Z5667,Z2152,Z2152⟩,⟨(R u120 (R u88 Z2882 88) 120),Z6798,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨Z750,(R Z4192 u79 79),Z750,Z750⟩,⟨Z1500,Z5146,Z1500,Z1500⟩,⟨(R u45 Z2310 45),Z6020,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6958 u128 128),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3509,Z7212,(R u65 Z127 65)⟩,⟨Z1029,Z4463,Z1029,Z1029⟩,⟨Z1818,(R Z5293 u79 79),Z1818,Z1818⟩,⟨(R u113 Z2516 113),Z6496,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3715,Z7528,(R u16 (R u8 Z364 8) 16)⟩,⟨(R u93 Z1293 93),Z4919,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1969,Z5514,Z1969,Z1969⟩,⟨(R u124 Z2674 124),Z6704,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u16 Z566 16),Z4050,Z7718,(R u16 Z566 16)⟩,⟨Z1415,Z5056,Z1415,Z1415⟩,⟨Z2187,Z5719,Z2187,Z2187⟩,⟨(R u124 Z2976 124),Z6839,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R Z4216 u79 79),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u93 Z1534 93),(R Z5195 u79 79),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2330 45),Z6088,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3207 u128 128),Z7003,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3228,Z7012,(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4230 u79 79),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1555 29),(R Z5201 u79 79),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2335 45),Z6115,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u8 Z147 8),Z3531,Z7238,(R u8 Z147 8)⟩,⟨Z1035,Z4487,Z1035,Z1035⟩,⟨Z1823,(R Z5302 u79 79),Z1823,Z1823⟩,⟨Z2522,Z6512,Z2522,Z2522⟩⟩,⟨⟨Z406,Z3722,Z7537,Z406⟩,⟨Z1315,(R Z4924 u79 79),Z1315,Z1315⟩,⟨Z1975,Z5530,Z1975,Z1975⟩,⟨(R u113 Z2720 113),Z6720,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u16 Z571 16),Z4058,(R Z7731 u128 128),(R u16 Z571 16)⟩,⟨(R Z1436 u60 60),(R Z5061 u79 79),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨Z2197,Z5733,Z2197,Z2197⟩,⟨(R u124 Z2985 124),Z6846,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3319,Z7087,(R u65 Z29 65)⟩,⟨Z932,Z4286,Z932,Z932⟩,⟨Z1606,(R Z5222 u79 79),Z1606,Z1606⟩,⟨(R u45 Z2383 45),Z6192,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z192 u72 72),Z3581,(R (R Z7277 u108 108) u128 128),(R Z192 u72 72)⟩,⟨(R Z1119 u24 24),Z4535,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1840,Z5363,Z1840,Z1840⟩,⟨(R u113 Z2555 113),Z6560,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z485,Z3762,Z7559,Z485⟩,⟨Z1348,Z4947,Z1348,Z1348⟩,⟨(R u39 Z2032 39),Z5579,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u120 Z2775 120),Z6742,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z594,Z4104,(R Z7775 u128 128),Z594⟩,⟨Z1456,Z5090,Z1456,Z1456⟩,⟨(R Z2237 u108 108),Z5797,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z3028 124),(R (R Z6868 u108 108) u128 128),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3395,Z7124,(R u65 Z62 65)⟩,⟨Z986,Z4347,Z986,Z986⟩,⟨Z1729,(R Z5245 u79 79),Z1729,Z1729⟩,⟨(R u16 Z2453 16),(R Z6268 u108 108),(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨Z267,Z3637,Z7356,Z267⟩,⟨Z1167,Z4615,Z1167,Z1167⟩,⟨(R Z1870 u108 108),Z5407,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2602 113),Z6612,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z508,Z3830,Z7606,Z508⟩,⟨Z1376,Z4984,Z1376,Z1376⟩,⟨(R u45 Z2095 45),Z5638,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u120 Z2822 120),Z6766,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u16 Z682 16),Z4151,(R Z7819 u108 108),(R u16 Z682 16)⟩,⟨(R u93 Z1486 93),Z5122,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2266 u60 60),Z5988,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3087 124),Z6896,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3465,(R Z7156 u108 108),(R u1 Z100 1)⟩,⟨Z1018,Z4426,Z1018,Z1018⟩,⟨Z1765,(R Z5270 u79 79),Z1765,Z1765⟩,⟨(R u49 Z2505 49),Z6412,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3679,Z7498,(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u120 (R u88 Z1242 88) 120),Z4731,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z1947,Z5462,Z1947,Z1947⟩,⟨(R (R Z2653 u56 56) u60 60),Z6664,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z542,Z3875,Z7697,Z542⟩,⟨Z1401,Z5023,Z1401,Z1401⟩,⟨Z2159,Z5696,Z2159,Z2159⟩,⟨(R u113 Z2921 113),Z6807,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R Z4199 u79 79),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u29 Z1507 29),Z5158,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2316 109),Z6040,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3158,Z6983,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3237,Z7023,(R u1 Z16 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4236 u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1565 29),(R Z5207 u79 79),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2339 45),Z6128,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u8 Z160 8),Z3538,Z7246,(R u8 Z160 8)⟩,⟨(R u93 Z1076 93),Z4496,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1827,Z5317,Z1827,Z1827⟩,⟨(R u49 Z2526 49),Z6528,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3730,Z7541,(R u65 Z440 65)⟩,⟨Z1322,(R Z4928 u79 79),Z1322,Z1322⟩,⟨(R u39 Z1987 39),Z5536,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R Z2755 u56 56),Z6725,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z575,Z4071,(R Z7740 u128 128),Z575⟩,⟨Z1440,(R Z5066 u79 79),Z1440,Z1440⟩,⟨Z2205,Z5741,Z2205,Z2205⟩,⟨Z2989,Z6850,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3326,Z7092,(R u65 Z34 65)⟩,⟨Z941,Z4291,Z941,Z941⟩,⟨(R u88 Z1637 88),(R Z5226 u79 79),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6208 u108 108),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3591,Z7311,(R u1 Z206 1)⟩,⟨Z1131,Z4551,Z1131,Z1131⟩,⟨Z1850,Z5375,Z1850,Z1850⟩,⟨Z2574,Z6572,Z2574,Z2574⟩⟩,⟨⟨Z491,Z3769,(R Z7581 u108 108),Z491⟩,⟨Z1355,Z4961,Z1355,Z1355⟩,⟨(R u39 (R u8 Z2039 8) 39),Z5593,(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,⟨Z2780,Z6746,Z2780,Z2780⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z4122 u79 79),Z7782,(R (R Z613 u80 80) u108 108)⟩,⟨Z1460,Z5095,Z1460,Z1460⟩,⟨Z2243,Z5855,Z2243,Z2243⟩,⟨(R u124 Z3032 124),Z6876,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3412,Z7131,(R u65 Z66 65)⟩,⟨Z992,Z4363,Z992,Z992⟩,⟨Z1735,(R Z5251 u79 79),Z1735,Z1735⟩,⟨(R (R Z2482 u108 108) u128 128),Z6284,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩⟩,⟨⟨Z291,Z3644,(R Z7369 u128 128),Z291⟩,⟨(R u88 Z1175 88),Z4655,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u109 Z1905 109),Z5420,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2612 113),(R Z6626 u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z512,Z3848,(R Z7614 u108 108),Z512⟩,⟨Z1382,Z4993,Z1382,Z1382⟩,⟨(R u109 Z2121 109),Z5652,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2867 120),Z6773,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z714,Z4167,(R (R Z7829 u108 108) u128 128),Z714⟩,⟨(R u93 Z1492 93),Z5131,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2299 45),Z6000,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u124 (R Z3101 u108 108) 124) u128 128),Z6923,(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3493,Z7165,(R u1 Z104 1)⟩,⟨(R u88 Z1022 88),Z4435,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1800,(R Z5276 u79 79),Z1800,Z1800⟩,⟨(R u113 Z2509 113),Z6428,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3684,(R Z7515 u108 108),(R (R Z352 u79 79) u103 103)⟩,⟨(R u29 Z1255 29),Z4907,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1954,Z5476,Z1954,Z1954⟩,⟨(R u124 Z2662 124),Z6680,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z559 u79 79),Z3880,(R Z7704 u128 128),(R Z559 u79 79)⟩,⟨Z1408,Z5037,Z1408,Z1408⟩,⟨Z2170,Z5708,Z2170,Z2170⟩,⟨Z2946,Z6812,Z2946,Z2946⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R Z4206 u79 79),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u93 Z1527 93),Z5173,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2320 109),Z6064,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3181,Z6992,Z3181,Z3181⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3261 u128 128),Z7054,(R u65 Z21 65)⟩,⟨Z906,(R Z4251 u79 79),Z906,Z906⟩,⟨(R u29 Z1569 29),(R Z5211 u79 79),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2359 109),Z6148,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z176,Z3563,(R Z7250 u108 108),Z176⟩,⟨Z1091,Z4516,Z1091,Z1091⟩,⟨Z1831,Z5342,Z1831,Z1831⟩,⟨(R u49 Z2530 49),(R Z6541 u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z471,Z3737,(R Z7545 u128 128),Z471⟩,⟨Z1329,(R Z4935 u79 79),Z1329,Z1329⟩,⟨(R u39 Z1998 39),Z5545,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u120 Z2763 120),(R Z6730 u128 128),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z579,Z4079,(R Z7748 u108 108),Z579⟩,⟨Z1445,(R Z5072 u79 79),Z1445,Z1445⟩,⟨Z2212,Z5752,Z2212,Z2212⟩,⟨Z2999,(R Z6856 u108 108),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3339,Z7098,(R u1 Z38 1)⟩,⟨Z960,Z4296,Z960,Z960⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5233 u79 79),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6224,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3613,Z7318,(R u65 Z227 65)⟩,⟨(R u88 Z1135 88),Z4563,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1857,Z5381,Z1857,Z1857⟩,⟨(R u49 Z2578 49),Z6584,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z498,Z3797,Z7588,Z498⟩,⟨Z1360,Z4968,Z1360,Z1360⟩,⟨(R u8 Z2048 8),Z5601,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u39 Z2803 39),Z6754,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4130,Z7789,(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1472 29),Z5101,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2249,Z5890,Z2249,Z2249⟩,⟨Z3038,Z6885,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3422,Z7143,(R u65 Z70 65)⟩,⟨Z999,Z4387,Z999,Z999⟩,⟨Z1750,(R Z5258 u79 79),Z1750,Z1750⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),Z6357,(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩⟩,⟨⟨(R Z296 u72 72),Z3652,Z7386,(R Z296 u72 72)⟩,⟨(R u88 Z1182 88),Z4671,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1930,Z5445,Z1930,Z1930⟩,⟨(R u113 Z2616 113),(R Z6636 u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z528,Z3855,(R Z7622 u128 128),Z528⟩,⟨Z1386,Z5003,Z1386,Z1386⟩,⟨Z2145,Z5658,Z2145,Z2145⟩,⟨(R u120 (R u88 Z2876 88) 120),Z6793,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨(R Z721 u80 80),Z4183,Z7846,(R Z721 u80 80)⟩,⟨(R u93 Z1497 93),Z5141,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2305 45),Z6008,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3105,Z6953,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3503,Z7204,(R u65 Z118 65)⟩,⟨(R u88 Z1026 88),Z4450,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R Z1814 u103 103),(R Z5283 u79 79),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2513 113),Z6444,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3708,Z7522,(R u16 (R u8 Z358 8) 16)⟩,⟨(R u93 Z1286 93),Z4914,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1965,Z5509,Z1965,Z1965⟩,⟨(R u124 Z2669 124),Z6684,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R Z563 u79 79),Z3884,(R Z7712 u108 108),(R Z563 u79 79)⟩,⟨Z1412,Z5046,Z1412,Z1412⟩,⟨(R Z2184 u108 108),Z5715,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z2972 u60 60),(R Z6832 u108 108),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),(R Z4212 u79 79),(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u93 Z1531 93),Z5186,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2325 109),(R Z6076 u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3203,Z6996,Z3203,Z3203⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3274,Z7066,(R u65 Z25 65)⟩,⟨Z924,Z4270,Z924,Z924⟩,⟨(R u93 Z1590 93),(R Z5216 u79 79),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2363 109),Z6160,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R Z188 u72 72),Z3570,Z7259,(R Z188 u72 72)⟩,⟨Z1114,Z4527,Z1114,Z1114⟩,⟨Z1835,Z5353,Z1835,Z1835⟩,⟨(R u113 Z2551 113),Z6546,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z479,Z3756,(R (R Z7551 u108 108) u128 128),Z479⟩,⟨Z1341,Z4941,Z1341,Z1341⟩,⟨(R u39 Z2002 39),Z5567,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u120 Z2771 120),Z6737,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u16 Z583 16),Z4094,(R Z7758 u128 128),(R u16 Z583 16)⟩,⟨Z1451,Z5079,Z1451,Z1451⟩,⟨Z2232,Z5772,Z2232,Z2232⟩,⟨(R Z3020 u60 60),(R Z6862 u128 128),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3357,Z7104,(R u1 Z42 1)⟩,⟨Z980,Z4326,Z980,Z980⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5238 u79 79),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2420 109),Z6255,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z257,Z3620,Z7347,Z257⟩,⟨Z1146,Z4587,Z1146,Z1146⟩,⟨(R Z1866 u108 108),Z5398,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u49 Z2588 49),(R Z6600 u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z503,Z3813,(R Z7598 u108 108),Z503⟩,⟨Z1368,Z4973,Z1368,Z1368⟩,⟨(R u120 Z2073 120),Z5607,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 Z2815 120),Z6758,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4138,(R Z7807 u128 128),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1480 29),Z5108,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨Z2257,Z5964,Z2257,Z2257⟩,⟨Z3045,Z6892,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3460,Z7150,(R u1 Z90 1)⟩,⟨Z1009,Z4403,Z1009,Z1009⟩,⟨Z1760,(R Z5263 u79 79),Z1760,Z1760⟩,⟨(R u49 Z2493 49),Z6371,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z3672,Z7493,(R u39 (R u8 Z309 8) 39)⟩,⟨(R u120 (R u88 Z1231 88) 120),Z4691,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z1941,Z5455,Z1941,Z1941⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6648 u108 108),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z534,Z3866,(R Z7690 u108 108),Z534⟩,⟨Z1392,Z5011,Z1392,Z1392⟩,⟨Z2154,Z5675,Z2154,Z2154⟩,⟨(R u120 (R u88 Z2885 88) 120),(R Z6799 u108 108),(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨(R u16 Z778 16),(R Z4194 u79 79),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u29 Z1501 29),Z5147,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2312 45),Z6024,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6962,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3510,Z7213,(R u65 Z128 65)⟩,⟨Z1030,Z4466,Z1030,Z1030⟩,⟨Z1819,(R Z5296 u79 79),Z1819,Z1819⟩,⟨(R u113 Z2517 113),Z6500,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u8 Z366 8),Z3716,Z7531,(R u8 Z366 8)⟩,⟨Z1304,Z4920,Z1304,Z1304⟩,⟨Z1971,Z5516,Z1971,Z1971⟩,⟨(R u49 Z2682 49),(R Z6708 u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z567,Z4051,(R Z7722 u128 128),Z567⟩,⟨Z1416,(R Z5057 u79 79),Z1416,Z1416⟩,⟨(R Z2188 u108 108),Z5720,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2978,Z6840,Z2978,Z2978⟩⟩,⟨⟨(R u16 Z796 16),(R Z4219 u79 79),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1535 93),(R Z5196 u79 79),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2331 45),Z6092,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3208 u128 128),Z7007,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3229,Z7014,(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4231 u79 79),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1556 29),(R Z5202 u79 79),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2336 45),Z6120,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u8 Z153 8),Z3533,Z7239,(R u8 Z153 8)⟩,⟨Z1039,Z4491,Z1039,Z1039⟩,⟨Z1824,(R Z5305 u79 79),Z1824,Z1824⟩,⟨(R u49 Z2523 49),Z6516,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3725,(R Z7538 u128 128),(R u1 Z408 1)⟩,⟨Z1316,(R Z4925 u79 79),Z1316,Z1316⟩,⟨Z1976,Z5532,Z1976,Z1976⟩,⟨Z2731,Z6721,Z2731,Z2731⟩⟩,⟨⟨(R u16 Z572 16),Z4062,Z7733,(R u16 Z572 16)⟩,⟨(R Z1437 u60 60),(R Z5062 u79 79),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2198,Z5736,Z2198,Z2198⟩,⟨(R u124 Z2986 124),(R Z6847 u128 128),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3323,(R Z7088 u108 108),(R u65 Z30 65)⟩,⟨Z933,Z4288,Z933,Z933⟩,⟨(R u16 Z1612 16),(R Z5223 u79 79),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6196,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨(R Z193 u72 72),Z3582,Z7281,(R Z193 u72 72)⟩,⟨(R Z1121 u24 24),Z4536,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1845,Z5364,Z1845,Z1845⟩,⟨(R u113 Z2556 113),Z6564,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z486,Z3763,(R Z7565 u128 128),Z486⟩,⟨Z1349,Z4955,Z1349,Z1349⟩,⟨(R u39 (R u8 Z2034 8) 39),Z5580,(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,⟨(R u120 Z2776 120),Z6743,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z599,Z4114,(R Z7776 u108 108),Z599⟩,⟨(R u124 Z1457 124),Z5091,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R Z2238 u108 108),Z5800,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3029 124),Z6871,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3397,(R Z7127 u128 128),(R u65 Z63 65)⟩,⟨Z988,Z4350,Z988,Z988⟩,⟨Z1730,(R Z5246 u79 79),Z1730,Z1730⟩,⟨(R u16 Z2454 16),Z6272,(R u16 Z2454 16),(R u16 Z2454 16)⟩⟩,⟨⟨Z281,Z3639,(R Z7361 u128 128),Z281⟩,⟨(R Z1169 u24 24),Z4619,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1871,Z5410,Z1871,Z1871⟩,⟨(R u113 Z2603 113),Z6616,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z509,Z3837,(R Z7611 u128 128),Z509⟩,⟨Z1377,Z4986,Z1377,Z1377⟩,⟨(R u109 Z2110 109),Z5641,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2828,Z6769,Z2828,Z2828⟩⟩,⟨⟨(R u16 Z683 16),Z4155,(R Z7821 u108 108),(R u16 Z683 16)⟩,⟨(R u93 Z1488 93),Z5126,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2267 u60 60),Z5990,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3093 124),Z6897,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3467,(R (R Z7157 u108 108) u128 128),(R u1 Z101 1)⟩,⟨Z1019,Z4427,Z1019,Z1019⟩,⟨(R u39 Z1770 39),(R Z5271 u79 79),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2506 113),Z6416,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3680,(R Z7500 u128 128),(R (R Z349 u72 72) u103 103)⟩,⟨(R u120 (R u88 Z1245 88) 120),(R Z4904 u79 79),(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨Z1948,Z5463,Z1948,Z1948⟩,⟨(R (R Z2654 u56 56) u60 60),Z6668,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z546,Z3876,(R Z7698 u108 108),Z546⟩,⟨Z1405,Z5024,Z1405,Z1405⟩,⟨Z2160,Z5700,Z2160,Z2160⟩,⟨(R u113 Z2928 113),Z6809,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z783 16),(R Z4202 u79 79),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u29 Z1508 29),Z5159,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2317 109),Z6047,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3169,Z6984,Z3169,Z3169⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3258 u128 128),Z7029,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4247 u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1566 29),(R Z5208 u79 79),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2356 109),Z6132,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z161,Z3540,(R Z7247 u128 128),Z161⟩,⟨(R u93 Z1077 93),Z4511,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1828,Z5320,Z1828,Z1828⟩,⟨(R u49 Z2527 49),Z6535,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z455,Z3732,Z7542,Z455⟩,⟨Z1323,(R Z4930 u79 79),Z1323,Z1323⟩,⟨(R u39 Z1989 39),Z5537,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R Z2756 u56 56),Z6726,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u16 Z576 16),Z4074,(R Z7741 u108 108),(R u16 Z576 16)⟩,⟨Z1441,(R Z5067 u79 79),Z1441,Z1441⟩,⟨Z2209,Z5742,Z2209,Z2209⟩,⟨Z2990,Z6853,Z2990,Z2990⟩⟩⟩,⟨⟨⟨Z35,Z3333,Z7093,Z35⟩,⟨Z957,Z4292,Z957,Z957⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5228 u79 79),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u45 Z2394 45),Z6212,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u1 Z207 1),Z3593,Z7312,(R u1 Z207 1)⟩,⟨(R u88 Z1132 88),Z4555,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1851,Z5376,Z1851,Z1851⟩,⟨Z2575,(R Z6573 u108 108),Z2575,Z2575⟩⟩,⟨⟨Z492,Z3773,Z7582,Z492⟩,⟨Z1356,Z4964,Z1356,Z1356⟩,⟨Z2041,Z5596,Z2041,Z2041⟩,⟨Z2785,(R Z6747 u128 128),Z2785,Z2785⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4123 u79 79),Z7784,(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1469 29),Z5096,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2244,Z5862,Z2244,Z2244⟩,⟨(R u124 Z3033 124),(R Z6880 u128 128),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3413,Z7133,(R u65 Z67 65)⟩,⟨Z993,Z4367,Z993,Z993⟩,⟨Z1736,(R Z5253 u79 79),Z1736,Z1736⟩,⟨(R (R Z2483 u80 80) u108 108),Z6288,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z293,Z3647,(R Z7376 u128 128),Z293⟩,⟨(R u88 Z1179 88),Z4656,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u109 Z1906 109),Z5426,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2613 113),(R Z6628 u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z518,Z3850,(R (R Z7617 u108 108) u128 128),Z518⟩,⟨Z1383,Z4996,Z1383,Z1383⟩,⟨(R u109 Z2122 109),Z5653,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 (R u88 Z2870 88) 120),Z6775,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨(R Z718 u80 80),Z4170,(R (R Z7831 u108 108) u128 128),(R Z718 u80 80)⟩,⟨(R u93 Z1493 93),Z5133,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2301 45),(R Z6002 u108 108),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z6946,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3495,(R Z7169 u128 128),(R u65 Z115 65)⟩,⟨Z1023,Z4442,Z1023,Z1023⟩,⟨Z1811,(R Z5278 u79 79),Z1811,Z1811⟩,⟨(R u113 Z2510 113),Z6432,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3686,Z7516,(R u8 Z354 8)⟩,⟨(R u29 Z1260 29),Z4910,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1956,Z5494,Z1956,Z1956⟩,⟨(R u124 Z2663 124),Z6681,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R Z560 u79 79),Z3881,(R Z7705 u108 108),(R Z560 u79 79)⟩,⟨Z1409,Z5040,Z1409,Z1409⟩,⟨Z2179,Z5710,Z2179,Z2179⟩,⟨Z2965,Z6815,Z2965,Z2965⟩⟩,⟨⟨(R u16 Z787 16),(R Z4207 u79 79),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1528 93),Z5178,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2321 109),Z6068,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3182,Z6993,Z3182,Z3182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3263,Z7055,(R u65 Z22 65)⟩,⟨Z907,(R Z4252 u79 79),Z907,Z907⟩,⟨(R u93 Z1580 93),(R Z5212 u79 79),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2360 109),Z6152,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z181,Z3564,Z7251,Z181⟩,⟨Z1095,Z4518,Z1095,Z1095⟩,⟨Z1832,Z5343,Z1832,Z1832⟩,⟨(R u49 Z2531 49),(R Z6542 u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z472,Z3738,(R Z7546 u108 108),Z472⟩,⟨Z1330,(R Z4936 u79 79),Z1330,Z1330⟩,⟨(R u39 Z1999 39),Z5546,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u120 Z2764 120),Z6732,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z580,Z4082,(R Z7750 u108 108),Z580⟩,⟨(R u124 Z1446 124),Z5075,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2215,Z5754,Z2215,Z2215⟩,⟨Z3012,Z6857,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3351,(R Z7100 u108 108),(R u1 Z39 1)⟩,⟨Z967,Z4306,Z967,Z967⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5234 u79 79),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2398 45),Z6228,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3614,Z7323,(R u65 Z233 65)⟩,⟨(R u88 Z1137 88),Z4568,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1860,Z5383,Z1860,Z1860⟩,⟨(R u49 Z2579 49),Z6588,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z500,Z3799,(R Z7590 u108 108),Z500⟩,⟨Z1362,Z4969,Z1362,Z1362⟩,⟨Z2067,Z5602,Z2067,Z2067⟩,⟨Z2805,Z6755,Z2805,Z2805⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4131,(R Z7795 u128 128),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1473 29),Z5104,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2251,Z5922,Z2251,Z2251⟩,⟨Z3041,Z6887,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3427,(R Z7144 u128 128),(R u65 Z71 65)⟩,⟨Z1003,Z4395,Z1003,Z1003⟩,⟨Z1755,(R Z5259 u79 79),Z1755,Z1755⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),Z6359,(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩⟩,⟨⟨(R Z297 u72 72),Z3653,Z7390,(R Z297 u72 72)⟩,⟨(R u88 Z1184 88),Z4675,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1936,Z5449,Z1936,Z1936⟩,⟨(R u113 Z2617 113),(R Z6640 u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z530,Z3856,Z7625,Z530⟩,⟨Z1388,Z5006,Z1388,Z1388⟩,⟨Z2150,Z5661,Z2150,Z2150⟩,⟨(R u120 Z2878 120),Z6795,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z722,Z4187,Z722,Z722⟩,⟨(R u93 Z1498 93),Z5142,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2306 45),Z6012,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6955,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3505,Z7206,(R u65 Z125 65)⟩,⟨(R u88 Z1027 88),Z4451,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1815,(R Z5284 u79 79),Z1815,Z1815⟩,⟨(R u113 Z2514 113),(R Z6448 u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3710,Z7523,(R u8 Z360 8)⟩,⟨(R u93 Z1287 93),Z4915,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1966,Z5510,Z1966,Z1966⟩,⟨(R u124 (R u120 Z2671 120) 124),Z6692,(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨(R Z564 u79 79),Z3885,(R Z7716 u108 108),(R Z564 u79 79)⟩,⟨Z1413,Z5049,Z1413,Z1413⟩,⟨(R Z2185 u108 108),Z5716,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z2973 124),Z6833,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),(R Z4214 u79 79),(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u93 Z1532 93),(R Z5193 u79 79),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2328 109),Z6080,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3205 u128 128),Z6997,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3280,Z7082,(R u65 Z26 65)⟩,⟨Z925,Z4274,Z925,Z925⟩,⟨(R u93 Z1592 93),(R Z5217 u79 79),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2364 109),Z6164,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R Z189 u72 72),Z3572,Z7261,(R Z189 u72 72)⟩,⟨(R Z1116 u24 24),Z4531,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1836,Z5354,Z1836,Z1836⟩,⟨(R u113 Z2552 113),Z6548,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z481,Z3758,Z7552,Z481⟩,⟨Z1343,Z4942,Z1343,Z1343⟩,⟨(R u39 Z2003 39),Z5570,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u120 Z2772 120),Z6739,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u16 Z584 16),Z4095,Z7761,(R u16 Z584 16)⟩,⟨(R u124 Z1452 124),Z5083,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2233,Z5781,Z2233,Z2233⟩,⟨(R Z3021 u60 60),(R Z6863 u108 108),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3359,Z7119,(R u1 Z43 1)⟩,⟨Z983,Z4327,Z983,Z983⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5240 u79 79),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2433 u79 79) u103 103),Z6256,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩⟩,⟨⟨(R u8 Z261 8),Z3632,(R Z7352 u128 128),(R u8 Z261 8)⟩,⟨Z1148,Z4595,Z1148,Z1148⟩,⟨Z1867,Z5401,Z1867,Z1867⟩,⟨(R u49 Z2589 49),(R Z6601 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z504,Z3814,Z7599,Z504⟩,⟨Z1369,Z4974,Z1369,Z1369⟩,⟨(R (R Z2078 u72 72) u103 103),Z5612,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u120 Z2817 120),Z6759,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4142,Z7810,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1483 29),Z5109,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2263 u60 60),Z5968,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3051,Z6893,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3462,(R Z7151 u128 128),(R u1 Z91 1)⟩,⟨(R Z1010 u24 24),Z4404,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1761,(R Z5266 u79 79),Z1761,Z1761⟩,⟨(R u49 Z2494 49),Z6372,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z3674,(R Z7494 u108 108),(R u39 (R u8 Z310 8) 39)⟩,⟨(R u120 (R u88 Z1234 88) 120),Z4703,(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨Z1943,Z5457,Z1943,Z1943⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R Z6652 u108 108) u128 128),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z536,Z3868,Z7691,Z536⟩,⟨Z1394,Z5014,Z1394,Z1394⟩,⟨Z2156,Z5678,Z2156,Z2156⟩,⟨(R (R u120 Z2887 120) u128 128),Z6800,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),(R Z4195 u79 79),(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u29 Z1502 29),Z5151,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2313 109),(R Z6028 u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6963,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3527,Z7218,(R u65 Z129 65)⟩,⟨Z1031,Z4467,Z1031,Z1031⟩,⟨Z1820,(R Z5297 u79 79),Z1820,Z1820⟩,⟨(R u113 Z2518 113),Z6504,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z3718,(R Z7532 u108 108),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1307,(R Z4921 u79 79),Z1307,Z1307⟩,⟨Z1972,Z5519,Z1972,Z1972⟩,⟨(R u113 Z2708 113),Z6713,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z568,(R Z4054 u79 79),Z7725,Z568⟩,⟨Z1418,(R Z5058 u79 79),Z1418,Z1418⟩,⟨Z2189,Z5723,Z2189,Z2189⟩,⟨Z2979,(R Z6841 u108 108),Z2979,Z2979⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R Z4226 u79 79),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u93 Z1536 93),(R Z5197 u79 79),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2332 45),Z6096,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3209,(R Z7008 u128 128),Z3209,Z3209⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33755 ok33755)
