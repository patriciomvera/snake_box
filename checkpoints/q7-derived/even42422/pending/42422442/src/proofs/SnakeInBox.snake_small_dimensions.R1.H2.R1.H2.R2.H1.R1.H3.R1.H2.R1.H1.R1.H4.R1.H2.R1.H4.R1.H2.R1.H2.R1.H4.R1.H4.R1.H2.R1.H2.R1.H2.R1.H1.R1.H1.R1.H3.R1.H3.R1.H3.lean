import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s29752 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408159) (lf 57349) (lf 57349)) (node (lf 253979) (lf 94567664025616) (lf 253979) (lf 253979)) (node (lf 516139) (lf 8855446061760190873654) (lf 516139) (lf 516139)) (lf 15101304989)) (node (node (lf 22541129293831) (lf 3408215) (lf 22541129293831) (lf 22541129293831)) (node (lf 127004935774343) (lf 900803493190172696) (lf 127004935774343) (lf 127004935774343)) (node (lf 954873085387358340) (lf 15570526312) (lf 954873085387358340) (lf 954873085387358340)) (lf 7047274567)) (node (node (lf 25840603750411) (lf 783715955829489692) (lf 25840603750411) (lf 25840603750411)) (node (lf 15906218125) (lf 131951865233436) (lf 15906218125) (lf 15906218125)) (node (lf 12249124504285802479684) (lf 9395896332) (lf 12249124504285802479684) (lf 12249124504285802479684)) (lf 16175194343)) (node (node (lf 6641530511650192507012) (lf 954862087988478004) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702591025301) (lf 8264952087519248678956) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151126) (lf 129754720993336) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17248985277))) (node (node (node (lf 1597579) (lf 3457325) (lf 1597579) (lf 1597579)) (node (lf 8117414155484147122316) (lf 1080943082922835984) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548349) (lf 123158724870216) (lf 1548349) (lf 1548349)) (lf 141302345474265)) (node (node (lf 92919001325701) (lf 3514795) (lf 92919001325701) (lf 92919001325701)) (node (lf 57728185999397) (lf 131951596797976) (lf 57728185999397) (lf 57728185999397)) (node (lf 14430036103) (lf 891820486613844036) (lf 14430036103) (lf 14430036103)) (lf 15503777959)) (node (node (lf 11745222791) (lf 774708756708950046) (lf 11745222791) (lf 11745222791)) (node (lf 96218744414351) (lf 810734798640676894) (lf 96218744414351) (lf 96218744414351)) (node (lf 7583965257) (lf 107761669537806) (lf 7583965257) (lf 7583965257)) (lf 13577380161132323209296)) (node (node (lf 118207768879251) (lf 548928) (lf 118207768879251) (lf 118207768879251)) (node (lf 65424633159703) (lf 131952938975276) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108003719927611542) (lf 140750776959046) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16510730430))) (node (node (node (lf 13221568645) (lf 3506491) (lf 13221568645) (lf 13221568645)) (node (lf 1466531) (lf 8855139800492854706200) (lf 1466531) (lf 1466531)) (node (lf 4362592287) (lf 882790748243132424) (lf 4362592287) (lf 4362592287)) (lf 1990887)) (node (node (lf 11476770955) (lf 3424627) (lf 11476770955) (lf 11476770955)) (node (lf 128105521160357) (lf 7822194192156302082076) (lf 128105521160357) (lf 128105521160357)) (node (lf 57730333745221) (lf 101164197019656) (lf 57730333745221) (lf 57730333745221)) (lf 1080992019110232232)) (node (node (lf 79724123619464) (lf 10603749406) (lf 79724123619464) (lf 79724123619464)) (node (lf 1080959579624636560) (lf 8855392005370522796062) (lf 1080959579624636560) (lf 1080959579624636560)) (node (lf 14430134419) (lf 91269531746326) (lf 14430134419) (lf 14430134419)) (lf 16443662547)) (node (node (lf 7896026205551489900690) (lf 16107724912) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9076653869361651925158) (lf 8855392014166615818286) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311307448473) (lf 140753058660456) (lf 119311307448473) (lf 119311307448473)) (lf 3482023))) (node (node (node (lf 2617434119) (lf 3227975) (lf 2617434119) (lf 2617434119)) (node (lf 125905692565637) (lf 774702703086764056) (lf 125905692565637) (lf 125905692565637)) (node (lf 565315) (lf 738675561106538518) (lf 565315) (lf 565315)) (lf 7852564517)) (node (node (lf 95118293049483) (lf 1080953530431176720) (lf 95118293049483) (lf 95118293049483)) (node (lf 59926403915789) (lf 8264961085922410414108) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906121) (lf 7969876220142187741192) (lf 128107668906121) (lf 128107668906121)) (lf 16175177963)) (node (node (lf 86321931657363) (lf 1008913530458210348) (lf 86321931657363) (lf 86321931657363)) (node (lf 29140480991253) (lf 1008898681950699560) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704738771093) (lf 135250937036836) (lf 134704738771093) (lf 134704738771093)) (lf 1103514964915290292)) (node (node (lf 10330573028832560988180) (lf 7822122127965194256400) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 11511025036863824265240) (lf 8265096207105371308084) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 104576584825608356753915930) (lf 7969876246530466807864) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3358995)))) (node (node (node (node (lf 548883) (lf 3178789) (lf 548883) (lf 548883)) (node (lf 1269907) (lf 95667175669776) (lf 1269907) (lf 1269907)) (node (lf 94905178124558540946620442) (lf 963886874261880896) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 6510338135)) (node (node (lf 40133852274697) (lf 3277145) (lf 40133852274697) (lf 40133852274697)) (node (lf 8486322024707362447522) (lf 10201071640) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1630279) (lf 16509747227) (lf 1630279) (lf 1630279)) (lf 7986798663)) (node (node (lf 87420906365067) (lf 89620667170844) (lf 87420906365067) (lf 87420906365067)) (node (lf 1433647) (lf 8855193846986918133790) (lf 1433647) (lf 1433647)) (node (lf 12249124504285399777292) (lf 130851279847436) (lf 12249124504285399777292) (lf 12249124504285399777292)) (lf 16040943791)) (node (node (lf 7822230220957683957892) (lf 100059853537315) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 6936804533563976614036) (lf 100067101294636) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441748119) (lf 140749837434936) (lf 119311441748119) (lf 119311441748119)) (lf 140753864851644))) (node (node (node (lf 872488965) (lf 3408175) (lf 872488965) (lf 872488965)) (node (lf 10551960982613777399830) (lf 109960827043856) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4094074925) (lf 131955623329876) (lf 4094074925) (lf 4094074925)) (lf 843877)) (node (node (lf 110511187435657) (lf 3342691) (lf 110511187435657) (lf 110511187435657)) (node (lf 101716168335525) (lf 711654507326717980) (lf 101716168335525) (lf 101716168335525)) (node (lf 48933166964805) (lf 1044942876092203076) (lf 48933166964805) (lf 48933166964805)) (lf 13282160193960349040680)) (node (node (lf 9346855575561) (lf 819744752982736926) (lf 9346855575561) (lf 9346855575561)) (node (lf 11745468585) (lf 819741997895434270) (lf 11745468585) (lf 11745468585)) (node (lf 7583965201) (lf 129751902421006) (lf 7583965201) (lf 7583965201)) (lf 141303419363561)) (node (node (lf 100615582834823) (lf 13423370312) (lf 100615582834823) (lf 100615582834823)) (node (lf 101717107957927) (lf 98967723868206) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348809) (lf 15972810832) (lf 53332287348809) (lf 53332287348809)) (lf 2105585))) (node (node (node (lf 11074183301) (lf 3440961) (lf 11074183301) (lf 11074183301)) (node (lf 55528894341157) (lf 6641539518842936737816) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819292335) (lf 1107970729612066824) (lf 12819292335) (lf 12819292335)) (lf 1925315)) (node (node (lf 7453250302387237781643) (lf 3252619) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8560118005452542083208) (lf 6715398554930970476572) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 48933703852041) (lf 135249057988616) (lf 48933703852041) (lf 48933703852041)) (lf 16040960235)) (node (node (lf 12013707411) (lf 819747502097350696) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 117658348077086) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 118757322850326) (lf 48933972254741) (lf 48933972254741)) (lf 16309182643)) (node (node (lf 1253401) (lf 6715299469142098378768) (lf 1253401) (lf 1253401)) (node (lf 9076653868811560468630) (lf 117659421818926) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008925627905540248) (lf 134156391448686) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3211529))) (node (node (node (lf 10134560903) (lf 3375437) (lf 10134560903) (lf 10134560903)) (node (lf 8412526037914533249156) (lf 94568200896536) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1614019) (lf 11141341222) (lf 1614019) (lf 1614019)) (lf 15638241477)) (node (node (lf 95118293049477) (lf 774708756306296856) (lf 95118293049477) (lf 95118293049477)) (node (lf 11068532865973856059404) (lf 1008892084880932892) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8560262138234951729288) (lf 972852292208951304) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 132507057823917)) (node (node (lf 117108525670547) (lf 11543273516) (lf 117108525670547) (lf 117108525670547)) (node (lf 64325255864341) (lf 8265096200508301541416) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002018649834406084) (lf 11140726822) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1684411688424226870)) (node (node (lf 119307280507017) (lf 6420178585559972954128) (lf 119307280507017) (lf 119307280507017)) (node (lf 101716973658265) (lf 8855446060660679245876) (lf 101716973658265) (lf 101716973658265)) (node (lf 1728715) (lf 8707908139066776682552) (lf 1728715) (lf 1728715)) (lf 3211543)))) (node (node (node (node (lf 1204357) (lf 3326245) (lf 1204357) (lf 1204357)) (node (lf 10478164998020038606868) (lf 8264952072126085890064) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1548443) (lf 1008923970718318656) (lf 1548443) (lf 1548443)) (lf 70925010313297)) (node (node (lf 79791760605869319544422404) (lf 3440987) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1384489) (lf 7896161310237346398232) (lf 1384489) (lf 1384489)) (node (lf 98531217821732469624815622) (lf 828752501791981604) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16577798375)) (node (node (lf 9731956871) (lf 1008913529384468508) (lf 9731956871) (lf 9731956871)) (node (lf 11142328850567594852390) (lf 8264916051025648255006) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16040681615) (lf 7969876222341210996748) (lf 16040681615) (lf 16040681615)) (lf 1958063)) (node (node (lf 30238650343447) (lf 109964249595968) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002857884217955877012) (lf 1080958476085624876) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116164807) (lf 127556503011396) (lf 135804116164807) (lf 135804116164807)) (lf 17249001711))) (node (node (node (lf 1409392645) (lf 3359031) (lf 1409392645) (lf 1409392645)) (node (lf 87421510402190) (lf 131951059927056) (lf 87421510402190) (lf 87421510402190)) (node (lf 12685058205) (lf 131956428636256) (lf 12685058205) (lf 12685058205)) (lf 942147)) (node (node (lf 7379382255801213173892) (lf 3342697) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11342766217) (lf 8264852999531353325596) (lf 11342766217) (lf 11342766217)) (node (lf 57729796874311) (lf 1044953871208480856) (lf 57729796874311) (lf 57729796874311)) (lf 13282160193960214593576)) (node (node (lf 1224988445433233416) (lf 900806791725080606) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 16174669993) (lf 954849988058808350) (lf 16174669993) (lf 16174669993)) (node (lf 1728595) (lf 101165002326036) (lf 1728595) (lf 1728595)) (lf 16175177961)) (node (node (lf 118208171532435) (lf 14362001443) (lf 118208171532435) (lf 118208171532435)) (node (lf 135802102669479) (lf 100067235512366) (lf 135802102669479) (lf 135802102669479)) (node (lf 48933972287513) (lf 127557845188696) (lf 48933972287513) (lf 48933972287513)) (lf 3187075))) (node (node (node (lf 1105927) (lf 3547567) (lf 1105927) (lf 1105927)) (node (lf 88255274414891845003001860) (lf 7895918115857467949080) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564847) (lf 882790748511567884) (lf 1564847) (lf 1564847)) (lf 1876069)) (node (node (lf 24740957921293) (lf 3449251) (lf 24740957921293) (lf 24740957921293)) (node (lf 11611234443) (lf 8855220867485170778140) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147973) (lf 7969732104954111623176) (lf 128106595147973) (lf 128106595147973)) (lf 16040943787)) (node (node (lf 29139004465171) (lf 1080956280485314600) (lf 29139004465171) (lf 29139004465171)) (node (lf 12148170899) (lf 6420241649148895789096) (lf 12148170899) (lf 12148170899)) (node (lf 102762089264516544363790356) (lf 91270471270436) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 13724904574675183108148)) (node (node (lf 31337759301641) (lf 7895891089861657165840) (lf 31337759301641) (lf 31337759301641)) (node (lf 31339772813337) (lf 8264961099116549947444) (lf 31339772813337) (lf 31339772813337)) (node (lf 761931) (lf 140753998184566) (lf 761931) (lf 761931)) (lf 3326217))) (node (node (node (lf 11208351879) (lf 3490125) (lf 11208351879) (lf 11208351879)) (node (lf 56628540203047) (lf 7379508360984463310872) (lf 56628540203047) (lf 56628540203047)) (node (lf 1613893) (lf 13153894427) (lf 1613893) (lf 1613893)) (lf 15906676901)) (node (node (lf 774704907479523466) (lf 954852741401444376) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 15906218155) (lf 109961632350236) (lf 15906218155) (lf 15906218155)) (node (lf 1925323) (lf 81373255860236) (lf 1925323) (lf 1925323)) (lf 1957999)) (node (node (lf 117108525703317) (lf 95668450885678) (lf 117108525703317) (lf 117108525703317)) (node (lf 93091568025198314593337364) (lf 131952670539816) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002017000365523092) (lf 130853024677926) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16577781975)) (node (node (lf 119309428007061) (lf 8855148803294062952464) (lf 119309428007061) (lf 119309428007061)) (node (lf 833265998702641304) (lf 1008906378532094006) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1810525) (lf 1044942872669454404) (lf 1810525) (lf 1810525)) (lf 3424537)))) (node (node (node (node (lf 1335431) (lf 3260711) (lf 1335431) (lf 1335431)) (node (lf 846763051944411276) (lf 100065222246416) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1466539) (lf 15033172032) (lf 1466539) (lf 1466539)) (lf 12987084341976450695256)) (node (node (lf 92919001325703) (lf 3408225) (lf 92919001325703) (lf 92919001325703)) (node (lf 31338833174537) (lf 8265105198911463276568) (lf 31338833174537) (lf 31338833174537)) (node (lf 13490512007) (lf 1044926383417786406) (lf 13490512007) (lf 13490512007)) (lf 16040911047)) (node (node (lf 10671480971) (lf 10940022812) (lf 10671480971) (lf 10671480971)) (node (lf 12819226791) (lf 7895990176750040891422) (lf 12819226791) (lf 12819226791)) (node (lf 15973564558) (lf 6789077437138304417806) (lf 15973564558) (lf 15973564558)) (lf 62129722695761)) (node (node (lf 84022336846697872777953286) (lf 131948912050211) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 31339772698647) (lf 8265105209906579554348) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108004270019068102) (lf 140750642741316) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 17181884654))) (node (node (node (lf 4630814725) (lf 3211577) (lf 4630814725) (lf 4630814725)) (node (lf 319523) (lf 702645109048705048) (lf 319523) (lf 319523)) (node (lf 1548445) (lf 9127813128) (lf 1548445) (lf 1548445)) (lf 1990885)) (node (node (lf 7379454317793767399556) (lf 3285391) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12416524453) (lf 8264898035527627112476) (lf 12416524453) (lf 12416524453)) (node (lf 57729259986953) (lf 81372987424776) (lf 57729259986953) (lf 57729259986953)) (lf 1080992019110461640)) (node (node (lf 79724190736521) (lf 1080953531370700830) (lf 79724190736521) (lf 79724190736521)) (node (lf 16174653585) (lf 10603724830) (lf 16174653585) (lf 16174653585)) (node (lf 14430150867) (lf 118757188632596) (lf 14430150867) (lf 14430150867)) (lf 1990771)) (node (node (lf 118209782210711) (lf 15033172035) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015642742935) (lf 1080959575597252654) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441764505) (lf 140751984918616) (lf 119311441764505) (lf 119311441764505)) (lf 3293443))) (node (node (node (lf 4764803079) (lf 3293509) (lf 4764803079) (lf 4764803079)) (node (lf 99517145063557) (lf 8264898033328603856920) (lf 99517145063557) (lf 99517145063557)) (node (lf 11806492703664705601592) (lf 738675560569667598) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 7047258149)) (node (node (lf 1946263557) (lf 3383707) (lf 1946263557) (lf 1946263557)) (node (lf 15771984011) (lf 7896017197248293535772) (lf 15771984011) (lf 15771984011)) (node (lf 128106595147913) (lf 7969822176946659196936) (lf 128106595147913) (lf 128106595147913)) (lf 7584194661)) (node (node (lf 46732801155093) (lf 94568939257900) (lf 46732801155093) (lf 46732801155093)) (node (lf 16308920467) (lf 8264952085320225423400) (lf 16308920467) (lf 16308920467)) (node (lf 117112149942421) (lf 118758262374436) (lf 117112149942421) (lf 117112149942421)) (lf 16443547861)) (node (node (lf 48929945329673) (lf 6641530507245635469328) (lf 48929945329673) (lf 48929945329673)) (node (lf 35737953542185) (lf 1080962874132135988) (lf 35737953542185) (lf 35737953542185)) (node (lf 1007711) (lf 8560118002699601379364) (lf 1007711) (lf 1007711)) (lf 3408145))) (node (node (node (lf 13356032135) (lf 3391829) (lf 13356032135) (lf 13356032135)) (node (lf 88859811120685952352403462) (lf 819738699360550936) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125908377215173) (lf 13288562758) (lf 125908377215173) (lf 125908377215173)) (lf 9003074085041038983332)) (node (node (lf 25839664226315) (lf 711654507528044572) (lf 25839664226315) (lf 25839664226315)) (node (lf 12684992677) (lf 8855401011470265925660) (lf 12684992677) (lf 12684992677)) (node (lf 7315529797) (lf 91268860657676) (lf 7315529797) (lf 7315529797)) (lf 13503521126143666995246)) (node (node (lf 99516339626117) (lf 1080959579020197934) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702322573461) (lf 7822203208151649861676) (lf 134702322573461) (lf 134702322573461)) (node (lf 48934106488855) (lf 108863999754296) (lf 48934106488855) (lf 48934106488855)) (lf 1007731)) (node (node (lf 972878684850667668) (lf 756683906530738192) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 499763) (lf 116560447045686) (lf 499763) (lf 499763)) (node (lf 761941) (lf 1044943972181082182) (lf 761941) (lf 761941)) (lf 3473693))))) (node (node (node (node (node (lf 286727) (lf 3440927) (lf 286727) (lf 286727)) (node (lf 221203) (lf 6715398548333900709904) (lf 221203) (lf 221203)) (node (lf 516123) (lf 123157516910646) (lf 516123) (lf 516123)) (lf 1810645)) (node (node (lf 40133315338247) (lf 3424599) (lf 40133315338247) (lf 40133315338247)) (node (lf 100617059360903) (lf 954846689523925016) (lf 100617059360903) (lf 100617059360903)) (node (lf 1026930679425286276) (lf 15838961772) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 7047274535)) (node (node (lf 25840603750407) (lf 810737553593761820) (lf 25840603750407) (lf 25840603750407)) (node (lf 130304812884133) (lf 6420223629252828135454) (lf 130304812884133) (lf 130304812884133)) (node (lf 12249052440094292082700) (lf 118756651761676) (lf 12249052440094292082700) (lf 12249052440094292082700)) (lf 1974511)) (node (node (lf 7822122132367603810436) (lf 1008905283517022260) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 103915996881045) (lf 98967589650476) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038939215052822) (lf 130854232637496) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 17248919773))) (node (node (node (lf 1335443) (lf 3506477) (lf 1335443) (lf 1335443)) (node (lf 1302559) (lf 9664200720) (lf 1302559) (lf 1302559)) (node (lf 4362575925) (lf 131954818023496) (lf 4362575925) (lf 4362575925)) (lf 15101296856)) (node (node (lf 110511187370117) (lf 3539297) (lf 110511187370117) (lf 110511187370117)) (node (lf 57727112224777) (lf 6346391615862070296604) (lf 57727112224777) (lf 57727112224777)) (node (lf 8486466154191170060422) (lf 107762542051396) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1908841)) (node (node (lf 11745353871) (lf 878296495940796446) (lf 11745353871) (lf 11745353871)) (node (lf 131403384971407) (lf 8264952079822667284510) (lf 131403384971407) (lf 131403384971407)) (node (lf 5436416017) (lf 9530114062) (lf 5436416017) (lf 5436416017)) (lf 13577380161132188991568)) (node (node (lf 87421443301511) (lf 1597504) (lf 87421443301511) (lf 87421443301511)) (node (lf 93694038668630720082395158) (lf 810743594733699118) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1777753) (lf 14496235600) (lf 1777753) (lf 1777753)) (lf 2105473))) (node (node (node (lf 10000375941) (lf 3350935) (lf 10000375941) (lf 10000375941)) (node (lf 1351717) (lf 85772107743256) (lf 1351717) (lf 1351717)) (node (lf 4228309039) (lf 972862740790706184) (lf 4228309039) (lf 4228309039)) (lf 1892547)) (node (node (lf 13624254603) (lf 3195253) (lf 13624254603) (lf 13624254603)) (node (lf 12416524425) (lf 7895981168451274506268) (lf 12416524425) (lf 12416524425)) (node (lf 48933166948361) (lf 9127460872) (lf 48933166948361) (lf 48933166948361)) (lf 1080992018976014504)) (node (node (lf 1543675923) (lf 774711505823563816) (lf 1543675923) (lf 1543675923)) (node (lf 131953073684624) (lf 116558836432926) (lf 131953073684624) (lf 131953073684624)) (node (lf 8929188018558074372242) (lf 101165136543766) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16443662515)) (node (node (lf 7896026202252887867526) (lf 5756068777307456864272) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651925142) (lf 116559910174766) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622395033) (lf 130857722298476) (lf 123709622395033) (lf 123709622395033)) (lf 3514795))) (node (node (node (lf 4764917767) (lf 3260743) (lf 4764917767) (lf 4764917767)) (node (lf 6641602578041397330052) (lf 7895981166252251250712) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 581699) (lf 1044920335768289302) (lf 581699) (lf 581699)) (lf 6778560549)) (node (node (lf 86321394720901) (lf 10939924496) (lf 86321394720901) (lf 86321394720901)) (node (lf 11068316684945203691532) (lf 100066027552796) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1044953874296258756) (lf 8560172030501967134728) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 132507057873069)) (node (node (lf 99516071190675) (lf 1080958479508570156) (lf 99516071190675) (lf 99516071190675)) (node (lf 64324987412517) (lf 11274813480) (lf 64324987412517) (lf 64324987412517)) (node (lf 134705007206597) (lf 140748495257636) (lf 134705007206597) (lf 134705007206597)) (lf 2023543)) (node (node (lf 10330573028832560988168) (lf 85771570872336) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 101717107974313) (lf 116560312827956) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810643) (lf 8560172056890246201400) (lf 1810643) (lf 1810643)) (lf 3178773)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195173) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1269899) (lf 6715425569931664982032) (lf 1269899) (lf 1269899)) (node (lf 1564861) (lf 1008922871206674496) (lf 1564861) (lf 1564861)) (lf 6510338079)) (node (node (lf 79790579942186610048679940) (lf 3342681) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8486285992611741450374) (lf 7822320290746845429784) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12027736550504451858498) (lf 16510050422) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 7986798631)) (node (node (lf 9731956875) (lf 954852741669879836) (lf 9731956875) (lf 9731956875)) (node (lf 25841409253391) (lf 92369580261406) (lf 25841409253391) (lf 25841409253391)) (node (lf 12249124504285802430476) (lf 134149814779916) (lf 12249124504285802430476) (lf 12249124504285802430476)) (lf 16040943791)) (node (node (lf 7822230220957885309060) (lf 100066497396790) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9002857885867424759972) (lf 954857684640202796) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415303) (lf 108864805060676) (lf 135804250415303) (lf 135804250415303)) (lf 140753864720572))) (node (node (node (lf 1409359877) (lf 3457327) (lf 1409359877) (lf 1409359877)) (node (lf 10551960982613777399822) (lf 116557896908816) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4094074909) (lf 8855446079352376918102) (lf 4094074909) (lf 4094074909)) (lf 942183)) (node (node (lf 110512261177481) (lf 3178857) (lf 110512261177481) (lf 110512261177481)) (node (lf 92919941079177) (lf 7379409283991684235292) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259987013) (lf 972886381565771846) (lf 57729259987013) (lf 57729259987013)) (lf 108807456308923179341512744)) (node (node (lf 44531361898509) (lf 89620801388574) (lf 44531361898509) (lf 44531361898509)) (node (lf 11745468561) (lf 7896026205547059920926) (lf 11745468561) (lf 11745468561)) (node (lf 62128917192777) (lf 135249460641806) (lf 62128917192777) (lf 62128917192777)) (lf 16175194345)) (node (node (lf 118207768879239) (lf 1008922871206674499) (lf 118207768879239) (lf 118207768879239)) (node (lf 101717107957911) (lf 819750793988456494) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287348761) (lf 16375513168) (lf 53332287348761) (lf 53332287348761)) (lf 2105569))) (node (node (node (lf 13221666949) (lf 3473729) (lf 13221666949) (lf 13221666949)) (node (lf 88253503491431971867082756) (lf 6715326495137909162008) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819292319) (lf 9395462156) (lf 12819292319) (lf 12819292319)) (lf 1925283)) (node (node (lf 1155085) (lf 3277175) (lf 1155085) (lf 1155085)) (node (lf 1400875) (lf 783712101364776988) (lf 1400875) (lf 1400875)) (node (lf 57729796874249) (lf 140746616209416) (lf 57729796874249) (lf 57729796874249)) (lf 15906726091)) (node (node (lf 12013723795) (lf 92369916002344) (lf 12013723795) (lf 12013723795)) (node (lf 3691421747) (lf 8855446048566051340318) (lf 3691421747) (lf 3691421747)) (node (lf 64327403610133) (lf 130851950936086) (lf 64327403610133) (lf 64327403610133)) (lf 1108019665060905138)) (node (node (lf 13745439023113) (lf 684626312492679184) (lf 13745439023113) (lf 13745439023113)) (node (lf 1515577) (lf 8855446057362144362542) (lf 1515577) (lf 1515577)) (node (lf 1008925627771322520) (lf 135255903092846) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3227913))) (node (node (node (lf 11208302727) (lf 3391821) (lf 11208302727) (lf 11208302727)) (node (lf 8412526040113556504708) (lf 783709902341521432) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630403) (lf 11141079078) (lf 1630403) (lf 1630403)) (lf 15638241445)) (node (node (lf 6346382602072256233604) (lf 810737553325326360) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11068532865973856010252) (lf 1080949679992602652) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1044953874296258696) (lf 1044909887320621064) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 16175177901)) (node (node (lf 117110136283283) (lf 13087637548) (lf 117110136283283) (lf 117110136283283)) (node (lf 64325524299813) (lf 8265105207707556298792) (lf 64325524299813) (lf 64325524299813)) (node (lf 8117540287063797563540) (lf 118758396592166) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 13798700558169410289718)) (node (node (lf 119309428007063) (lf 6641539514444890226704) (lf 119309428007063) (lf 119309428007063)) (node (lf 833265998702641304) (lf 123157382692916) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1728667) (lf 891820483728162884) (lf 1728667) (lf 1728667)) (lf 3277079)))) (node (node (node (node (lf 1335429) (lf 3162407) (lf 1335429) (lf 1335429)) (node (lf 10478164998020038606860) (lf 98965710602256) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564851) (lf 1080981565829988416) (lf 1564851) (lf 1564851)) (lf 70925010280529)) (node (node (lf 79791760605869320014209030) (lf 3539291) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 31338833174565) (lf 8265096191712208519192) (lf 31338833174565) (lf 31338833174565)) (node (lf 12027736550504384708614) (lf 882795697320525860) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 15638257863)) (node (node (lf 10671497359) (lf 1080953531236483100) (lf 10671497359) (lf 10671497359)) (node (lf 11142328850567594852366) (lf 8855211861385427648542) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16040648847) (lf 972854491232206860) (lf 16040648847) (lf 16040648847)) (lf 1974385)) (node (node (lf 47830836387863) (lf 117653516058659) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002857885867424645268) (lf 11543248940) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 118211661586583) (lf 129755526299716) (lf 118211661586583) (lf 118211661586583)) (lf 17249001663))) (node (node (node (lf 2483134469) (lf 3408183) (lf 2483134469) (lf 2483134469)) (node (lf 104464276209814) (lf 5829873772398985314328) (lf 104464276209814) (lf 104464276209814)) (node (lf 1548469) (lf 698139315229851656) (lf 1548469) (lf 1548469)) (lf 106994141370981130044981282)) (node (node (lf 7379454313395251101828) (lf 3178861) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15637749927) (lf 8855148809891132719132) (lf 15637749927) (lf 15637749927)) (node (lf 44535120453641) (lf 1108013062084804712) (lf 44535120453641) (lf 44535120453641)) (lf 132506789404873)) (node (node (lf 1225023080250851340) (lf 954849988058832926) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 16174669969) (lf 963857187447767070) (lf 16174669969) (lf 16174669969)) (node (lf 5839167571) (lf 107762072190996) (lf 5839167571) (lf 5839167571)) (lf 17248952557)) (node (node (lf 118209782145171) (lf 14362001475) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802102669463) (lf 954858784151830574) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287234073) (lf 129756868477016) (lf 53332287234073) (lf 53332287234073)) (lf 3195139))) (node (node (node (lf 1006706695) (lf 3178821) (lf 1006706695) (lf 1006706695)) (node (lf 88255274414894044026257412) (lf 8264852997332330070040) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1564831) (lf 85221547048972) (lf 1564831) (lf 1564831)) (lf 7315726437)) (node (node (lf 1946296333) (lf 3187075) (lf 1946296333) (lf 1946296333)) (node (lf 15772000427) (lf 95667980976156) (lf 15772000427) (lf 15772000427)) (node (lf 110514274869385) (lf 8560027915313891016712) (lf 110514274869385) (lf 110514274869385)) (lf 1071986469458493610)) (node (node (lf 46731190509587) (lf 11275624488) (lf 46731190509587) (lf 46731190509587)) (node (lf 16308936883) (lf 6715398561528040243240) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726248130400632852) (lf 101166076067876) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 13724904574675183108148)) (node (node (lf 48929945346057) (lf 8855121781696298680336) (lf 48929945346057) (lf 48929945346057)) (node (lf 35737953558569) (lf 100067638165556) (lf 35737953558569) (lf 35737953558569)) (node (lf 1007709) (lf 6789149506826970382372) (lf 1007709) (lf 1007709)) (lf 3162383))) (node (node (node (lf 13355835527) (lf 3539277) (lf 13355835527) (lf 13355835527)) (node (lf 88858040197222780681601030) (lf 8264952076524132401176) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5704851525) (lf 13154607172) (lf 5704851525) (lf 5704851525)) (lf 16443547845)) (node (node (lf 774704907278172292) (lf 10939990040) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 95119232770189) (lf 8265096193911231774748) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663115) (lf 7231790286609372577804) (lf 1663115) (lf 1663115)) (lf 62129856929839)) (node (node (lf 99516071190661) (lf 107214061174830) (lf 99516071190661) (lf 99516071190661)) (node (lf 101716973740197) (lf 6641611587432091074604) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834291348) (lf 135251071254566) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 16577781943)) (node (node (lf 119309428007049) (lf 86871082516496) (lf 119309428007049) (lf 119309428007049)) (node (lf 101717040758936) (lf 12214337590) (lf 101717040758936) (lf 101717040758936)) (node (lf 6510321749) (lf 8560262135479863541828) (lf 6510321749) (lf 6510321749)) (lf 3375389)))) (node (node (node (node (lf 1597575) (lf 3309863) (lf 1597575) (lf 1597575)) (node (lf 990878240020267148) (lf 900799095143661584) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1466523) (lf 16107044928) (lf 1466523) (lf 1466523)) (lf 12987084341976450695248)) (node (node (lf 110511187370119) (lf 3440993) (lf 110511187370119) (lf 110511187370119)) (node (lf 57728185999399) (lf 8855401009271242670104) (lf 57728185999399) (lf 57728185999399)) (node (lf 127008023060679) (lf 1044936279022436408) (lf 127008023060679) (lf 127008023060679)) (lf 16040911015)) (node (node (lf 11745222795) (lf 10469531676) (lf 11745222795) (lf 11745222795)) (node (lf 11745419407) (lf 8264925058224903012382) (lf 11745419407) (lf 11745419407)) (node (lf 15973531790) (lf 90169483231246) (lf 15973531790) (lf 15973531790)) (lf 70926084153425)) (node (node (lf 84023517546404981246148614) (lf 131952334995520) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 65424767508519) (lf 8855401020266358947884) (lf 65424767508519) (lf 65424767508519)) (node (lf 972895731106496662) (lf 13288210502) (lf 972895731106496662) (lf 972895731106496662)) (lf 140753999085758))) (node (node (node (lf 9463472261) (lf 3359035) (lf 9463472261) (lf 9463472261)) (node (lf 1351843) (lf 7379400274593406222360) (lf 1351843) (lf 1351843)) (node (lf 1564735) (lf 738675560167014408) (lf 1564735) (lf 1564735)) (lf 1876163)) (node (node (lf 1138699) (lf 3342703) (lf 1138699) (lf 1138699)) (node (lf 11342749833) (lf 92369446043676) (lf 11342749833) (lf 11342749833)) (node (lf 48933703852101) (lf 82472499068936) (lf 48933703852101) (lf 48933703852101)) (lf 1080992019110461608)) (node (node (lf 9731956877) (lf 1080950779504255006) (lf 9731956877) (lf 9731956877)) (node (lf 16174620817) (lf 8855337962174994251806) (lf 16174620817) (lf 16174620817)) (node (lf 16309199059) (lf 134150351650836) (lf 16309199059) (lf 16309199059)) (lf 7986913395)) (node (node (lf 118209782145159) (lf 15033983072) (lf 118209782145159) (lf 118209782145159)) (node (lf 135802505322663) (lf 11677466670) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709622509721) (lf 129757942218856) (lf 123709622509721) (lf 123709622509721)) (lf 3326211))) (node (node (node (lf 1543626759) (lf 3342661) (lf 1543626759) (lf 1543626759)) (node (lf 125906229469349) (lf 92369177608216) (lf 125906229469349) (lf 125906229469349)) (node (lf 1441222253865320508) (lf 1044920335231418382) (lf 1441222253865320508) (lf 1441222253865320508)) (lf 7315693637)) (node (node (lf 3020136461) (lf 3211649) (lf 3020136461) (lf 3020136461)) (node (lf 8633859947400709554314) (lf 8264952078723155656732) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107668906181) (lf 8560117987306438590472) (lf 128107668906181) (lf 128107668906181)) (lf 7584194605)) (node (node (lf 46731190509573) (lf 107213926957100) (lf 46731190509573) (lf 46731190509573)) (node (lf 8929043885775664726162) (lf 98967321215016) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121510599237829) (lf 127554355527716) (lf 121510599237829) (lf 121510599237829)) (lf 16443547829)) (node (node (lf 48932092846101) (lf 6715317483540607893520) (lf 48932092846101) (lf 48932092846101)) (node (lf 35737953542169) (lf 12080119860) (lf 35737953542169) (lf 35737953542169)) (node (lf 778267) (lf 7969822193439333613606) (lf 778267) (lf 778267)) (lf 3457297))) (node (node (node (lf 7305658333200028598407) (lf 3424597) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 100617059377319) (lf 8264961083723387158552) (lf 100617059377319) (lf 100617059377319)) (node (lf 117111478853765) (lf 1269840) (lf 117111478853765) (lf 117111478853765)) (lf 1892455)) (node (node (lf 17043571204103) (lf 756694358065217564) (lf 17043571204103) (lf 17043571204103)) (node (lf 11611185293) (lf 117658213859356) (lf 11611185293) (lf 11611185293)) (node (lf 5436383245) (lf 101164465455116) (lf 5436383245) (lf 5436383245)) (lf 16175194347)) (node (node (lf 117108525670533) (lf 11678277678) (lf 117108525670533) (lf 117108525670533)) (node (lf 103916265447589) (lf 8264925065921484406828) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426915254295) (lf 12348686392) (lf 65426915254295) (lf 65426915254295)) (lf 1007723)) (node (node (lf 972878684850667656) (lf 7379454313390888255504) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 499755) (lf 8265105215404137693238) (lf 499755) (lf 499755)) (node (lf 6241820701) (lf 1044953867785797712) (lf 6241820701) (lf 6241820701)) (lf 3490077))))) (node (node (node (node (node (lf 548871) (lf 3473695) (lf 548871) (lf 548871)) (node (lf 1286299) (lf 783705504295010320) (lf 1286299) (lf 1286299)) (node (lf 1007679) (lf 131953610063926) (lf 1007679) (lf 1007679)) (lf 14832803997)) (node (node (lf 13745036271621) (lf 3539287) (lf 13745036271621) (lf 13745036271621)) (node (lf 127005875298439) (lf 963853888912883736) (lf 127005875298439) (lf 127005875298439)) (node (lf 8412670170696942895236) (lf 15838699628) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7449927751)) (node (node (lf 9961376916589078724614) (lf 819744752848519196) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 130303739076749) (lf 756691603112132638) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249124497688330010636) (lf 127552744914956) (lf 12249124497688330010636) (lf 12249124497688330010636)) (lf 16175194287)) (node (node (lf 7822230220957885309074) (lf 12080930868) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 134702859460757) (lf 7896026213243641315372) (lf 134702859460757) (lf 134702859460757)) (node (lf 119311441748167) (lf 134152767569976) (lf 119311441748167) (lf 119311441748167)) (lf 17248788669))) (node (node (node (lf 7158066364012550996100) (lf 3522861) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10551816850382935736334) (lf 7822320286348798918672) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362575917) (lf 117661971955796) (lf 4362575917) (lf 4362575917)) (lf 17181712604)) (node (node (lf 110512261111941) (lf 3195235) (lf 110512261111941) (lf 110512261111941)) (node (lf 57728185999369) (lf 6641539521041959993372) (lf 57728185999369) (lf 57728185999369)) (node (lf 1646665) (lf 107760394567748) (lf 1646665) (lf 1646665)) (lf 62129453998121)) (node (node (lf 6420178585566483398790) (lf 783715955963707422) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131403384938639) (lf 8855247890182446678046) (lf 131403384938639) (lf 131403384938639)) (node (lf 7584096337) (lf 118756785979406) (lf 7584096337) (lf 7584096337)) (lf 132507192107241)) (node (node (lf 100615985504407) (lf 13422362659) (lf 100615985504407) (lf 100615985504407)) (node (lf 93696104730989123407855654) (lf 8264952088618760306734) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287348821) (lf 15570108496) (lf 53332287348821) (lf 53332287348821)) (lf 70926084087873))) (node (node (node (lf 11074117765) (lf 3375425) (lf 11074117765) (lf 11074117765)) (node (lf 29140078370853) (lf 6198817661073102192664) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228309023) (lf 1044920334828765192) (lf 4228309023) (lf 4228309023)) (lf 1892515)) (node (node (lf 11476787339) (lf 3277173) (lf 11476787339) (lf 11476787339)) (node (lf 15637881001) (lf 8264916049926136627228) (lf 15637881001) (lf 15637881001)) (node (lf 57729259970569) (lf 118756383326216) (lf 57729259970569) (lf 57729259970569)) (lf 1925227)) (node (node (lf 82814444134824463330082835) (lf 783718705078321192) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 131953073651856) (lf 8265105202209998159902) (lf 131953073651856) (lf 131953073651856)) (node (lf 1744981) (lf 108861718052886) (lf 1744981) (lf 1744981)) (lf 16577880275)) (node (node (lf 7896026205551489900678) (lf 6346364587667236257808) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076626847213796245654) (lf 8265105211006091182126) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008925627905638600) (lf 135255768875116) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3547567))) (node (node (node (lf 4765048839) (lf 3293511) (lf 4765048839) (lf 4765048839)) (node (lf 8412526040113757855906) (lf 8264916047727113371672) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 614467) (lf 11007123492) (lf 614467) (lf 614467)) (lf 15906709733)) (node (node (lf 95117487743109) (lf 9664225296) (lf 95117487743109) (lf 95117487743109)) (node (lf 11068532865973856059428) (lf 954848888547180572) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 972888033719779464) (lf 891787498379329544) (lf 972888033719779464) (lf 972888033719779464)) (lf 15906726061)) (node (node (lf 117108257235091) (lf 11543085091) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339638464533) (lf 8855337967672552390696) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510330671253) (lf 101166210285606) (lf 121510330671253) (lf 121510330671253)) (lf 1684411689229533238)) (node (node (lf 84122774184073) (lf 6198817656675055681552) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107974297) (lf 8265105214304626065460) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810635) (lf 7969885253729721565240) (lf 1810635) (lf 1810635)) (lf 3277077)))) (node (node (node (node (lf 1106053) (lf 3260709) (lf 1106053) (lf 1106053)) (node (lf 10478020865789331144716) (lf 810727102059282448) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1548467) (lf 1080980466318344256) (lf 1548467) (lf 1548467)) (lf 6376054815)) (node (node (lf 79791760533807327459983364) (lf 3359067) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8486322021408760414342) (lf 8855337958876459368472) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12027664485213765386246) (lf 16509788278) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 6912794663)) (node (node (lf 87420906365063) (lf 1008895937198424092) (lf 87420906365063) (lf 87420906365063)) (node (lf 61026049777679) (lf 6641602572536254922782) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040681671) (lf 135249326424076) (lf 16040681671) (lf 16040681671)) (lf 1958119)) (node (node (lf 1237015) (lf 12215148598) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759956) (lf 963864884029161516) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441649815) (lf 13153992772) (lf 119311441649815) (lf 119311441649815)) (lf 140753327849660))) (node (node (node (lf 2483101701) (lf 3391797) (lf 2483101701) (lf 2483101701)) (node (lf 105014031999119) (lf 117657408552976) (lf 105014031999119) (lf 105014031999119)) (node (lf 4094009373) (lf 123159664394326) (lf 4094009373) (lf 4094009373)) (lf 843843)) (node (node (lf 110512261243017) (lf 3211625) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104447402149) (lf 7822131141761518780444) (lf 128104447402149) (lf 128104447402149)) (node (lf 40136939708425) (lf 1044943975603830854) (lf 40136939708425) (lf 40136939708425)) (lf 13282128667113555558440)) (node (node (lf 44531361898505) (lf 107212987432990) (lf 44531361898505) (lf 44531361898505)) (node (lf 16174669997) (lf 8264961087021922041886) (lf 16174669997) (lf 16174669997)) (node (lf 62128917192721) (lf 140747018862606) (lf 62128917192721) (lf 62128917192721)) (lf 17248952559)) (node (node (lf 118209782161559) (lf 14228414548) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015777091751) (lf 8264961095818015064110) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287332425) (lf 16509747280) (lf 53332287332425) (lf 53332287332425)) (lf 17248952545))) (node (node (node (lf 13221798021) (lf 3506497) (lf 13221798021) (lf 13221798021)) (node (lf 88255274414894044227608610) (lf 711652308303462424) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1564855) (lf 10403020812) (lf 1564855) (lf 1564855)) (lf 1990819)) (node (node (lf 24740957888523) (lf 3309943) (lf 24740957888523) (lf 24740957888523)) (node (lf 3154485291) (lf 7895990175650529263644) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745161) (lf 6125057697579801018376) (lf 57730333745161) (lf 57730333745161)) (lf 15906726059)) (node (node (lf 7748434236364146507923) (lf 900812289283219496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7717953587) (lf 123155906297886) (lf 7717953587) (lf 7717953587)) (node (lf 64327135043605) (lf 135249997512726) (lf 64327135043605) (lf 64327135043605)) (lf 2007157)) (node (node (lf 31337759301653) (lf 7379382255796850196496) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953558581) (lf 123156980039726) (lf 35737953558581) (lf 35737953558581)) (node (lf 778333) (lf 140753461313646) (lf 778333) (lf 778333)) (lf 3260681))) (node (node (node (lf 13355786375) (lf 3440973) (lf 13355786375) (lf 13355786375)) (node (lf 1368103) (lf 8264925054926368129048) (lf 1368103) (lf 1368103)) (node (lf 1663171) (lf 12349300792) (lf 1663171) (lf 1663171)) (lf 16443613413)) (node (node (lf 702640716170477700) (lf 819744752580083736) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11611234469) (lf 10469507100) (lf 11611234469) (lf 11611234469)) (node (lf 1044953874296242312) (lf 8560262102494514708488) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 15906676909)) (node (node (lf 86321931657349) (lf 810743601377476654) (lf 86321931657349) (lf 86321931657349)) (node (lf 64324987297813) (lf 117659019165736) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834406036) (lf 127554489745446) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16577880279)) (node (node (lf 101715094446217) (lf 711647910256951312) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717040857256) (lf 131953475846196) (lf 101717040857256) (lf 101717040857256)) (node (lf 1663131) (lf 7969885260326791331908) (lf 1663131) (lf 1663131)) (lf 3293463)))) (node (node (node (node (lf 1138823) (lf 3211559) (lf 1138823) (lf 1138823)) (node (lf 103914386137229) (lf 819734301314039824) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564843) (lf 14362001472) (lf 1564843) (lf 1564843)) (lf 106390194929471084095537232)) (node (node (lf 79791760605869320014209028) (lf 3318163) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 22542605918217) (lf 8855392002071987912728) (lf 22542605918217) (lf 22542605918217)) (node (lf 14430052551) (lf 1044925283906158628) (lf 14430052551) (lf 14430052551)) (lf 15638257831)) (node (node (lf 11745239183) (lf 1080949679992627228) (lf 11745239183) (lf 11745239183)) (node (lf 11745452199) (lf 94568603549726) (lf 11745452199) (lf 11745452199)) (node (lf 15973564614) (lf 8707836057283482812428) (lf 15973564614) (lf 15973564614)) (lf 62129856946281)) (node (node (lf 47832447000599) (lf 123156241842240) (lf 47832447000599) (lf 47832447000599)) (node (lf 1499191) (lf 109962706092076) (lf 1499191) (lf 1499191)) (node (lf 135804116164759) (lf 134153572876356) (lf 135804116164759) (lf 135804116164759)) (lf 17248936127))) (node (node (node (lf 2483200005) (lf 3424567) (lf 2483200005) (lf 2483200005)) (node (lf 104464276209806) (lf 6346382606463792283672) (lf 104464276209806) (lf 104464276209806)) (node (lf 12684992669) (lf 698140414741495816) (lf 12684992669) (lf 12684992669)) (lf 1892581)) (node (node (lf 7379454317793297612932) (lf 3162479) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 101716168335497) (lf 86871887822876) (lf 101716168335497) (lf 101716168335497)) (node (lf 57730333745223) (lf 76974940848136) (lf 57730333745223) (lf 57730333745223)) (lf 128108474212521)) (node (node (lf 1225023080250851336) (lf 963859941058854942) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 11611218065) (lf 1008893184392560670) (lf 11611218065) (lf 11611218065)) (node (lf 7718232147) (lf 108861583835156) (lf 7718232147) (lf 7718232147)) (lf 17248952553)) (node (node (lf 100615985488007) (lf 15033172003) (lf 100615985488007) (lf 100615985488007)) (node (lf 135801968418983) (lf 963865983540789294) (lf 135801968418983) (lf 135801968418983)) (node (lf 12691760790363645214744) (lf 130856380121176) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3219847))) (node (node (node (lf 1543577607) (lf 3195205) (lf 1543577607) (lf 1543577607)) (node (lf 99517413531813) (lf 86871619387416) (lf 99517413531813) (lf 99517413531813)) (node (lf 70922862567481) (lf 1044920335097200652) (lf 70922862567481) (lf 70922862567481)) (lf 7852597349)) (node (node (lf 3020038157) (lf 3219847) (lf 3020038157) (lf 3020038157)) (node (lf 11745452171) (lf 810733699129049116) (lf 11745452171) (lf 11745452171)) (node (lf 128107668906183) (lf 6789149491433807593480) (lf 128107668906183) (lf 128107668906183)) (lf 1941613)) (node (node (lf 29139004497941) (lf 783720904101576748) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282388627) (lf 7822203205952626606120) (lf 12282388627) (lf 12282388627)) (node (lf 119311307530437) (lf 107763145932836) (lf 119311307530437) (lf 119311307530437)) (lf 16443662549)) (node (node (lf 48932092846103) (lf 83572547584016) (lf 48932092846103) (lf 48932092846103)) (node (lf 35737953558553) (lf 963869282075672628) (lf 35737953558553) (lf 35737953558553)) (node (lf 778323) (lf 8560036937906308562980) (lf 778323) (lf 778323)) (lf 3244303))) (node (node (node (lf 11208417415) (lf 3244369) (lf 11208417415) (lf 11208417415)) (node (lf 88859811084653856798556166) (lf 8855247886883911794712) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5704818693) (lf 13154345028) (lf 5704818693) (lf 5704818693)) (lf 16443547813)) (node (node (lf 774704907479523460) (lf 10201096216) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 130303739125925) (lf 116558702215196) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436432453) (lf 82472767504396) (lf 5436432453) (lf 5436432453)) (lf 62129856897071)) (node (node (lf 117108257235077) (lf 900827139535339566) (lf 117108257235077) (lf 117108257235077)) (node (lf 99517816152213) (lf 6715398563727063498796) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761367) (lf 140748629475366) (lf 1761367) (lf 1761367)) (lf 16577650871)) (node (node (lf 828746454143238280) (lf 6641584550441164013584) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101716906541208) (lf 109963377180726) (lf 101716906541208) (lf 101716906541208)) (node (lf 794717) (lf 8707836088069808390212) (lf 794717) (lf 794717)) (lf 3391773)))) (node (node (node (node (lf 1204363) (lf 3326247) (lf 1204363) (lf 1204363)) (node (lf 990895282651873428) (lf 954842291477413904) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1400987) (lf 116561655005256) (lf 1400987) (lf 1400987)) (lf 12987084341976450662480)) (node (node (lf 84122371432581) (lf 3473761) (lf 84122371432581) (lf 84122371432581)) (node (lf 57727112241161) (lf 117657945423896) (lf 57727112241161) (lf 57727112241161)) (node (lf 118210990497927) (lf 891820483057057819) (lf 118210990497927) (lf 118210990497927)) (lf 16577781959)) (node (node (lf 96217938911367) (lf 13087506460) (lf 96217938911367) (lf 96217938911367)) (node (lf 16040452263) (lf 8855220868584682405918) (lf 16040452263) (lf 16040452263)) (node (lf 130855441318030) (lf 91268994875406) (lf 130855441318030) (lf 130855441318030)) (lf 13577380161132323242088)) (node (node (lf 87421443301523) (lf 131954482479168) (lf 87421443301523) (lf 87421443301523)) (node (lf 65424767508503) (lf 117659287601196) (lf 65424767508503) (lf 65424767508503)) (node (lf 1108004270019068054) (lf 118760544075846) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 17181884606))) (node (node (node (lf 10000343173) (lf 3391803) (lf 10000343173) (lf 10000343173)) (node (lf 1368227) (lf 7895909108658213191704) (lf 1368227) (lf 1368227)) (node (lf 4362592311) (lf 747682759421771784) (lf 4362592311) (lf 4362592311)) (lf 1876131)) (node (node (lf 1006739467) (lf 3457393) (lf 1006739467) (lf 1006739467)) (node (lf 15637749925) (lf 6641602571436743295004) (lf 15637749925) (lf 15637749925)) (node (lf 57729796874309) (lf 90169080578056) (lf 57729796874309) (lf 57729796874309)) (lf 8855486620552901755048)) (node (node (lf 9731956873) (lf 1080971123556745246) (lf 9731956873) (lf 9731956873)) (node (lf 95669055717520) (lf 109961766567966) (lf 95669055717520) (lf 95669055717520)) (node (lf 14295916691) (lf 135249863294996) (lf 14295916691) (lf 14295916691)) (lf 111830139851395719213236274)) (node (node (lf 6715326495144419672198) (lf 16107462768) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135801968320663) (lf 109962840309806) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441666201) (lf 130857453863016) (lf 119311441666201) (lf 119311441666201)) (lf 3350935))) (node (node (node (lf 2617368583) (lf 3162439) (lf 2617368583) (lf 2617368583)) (node (lf 99517413499013) (lf 6641602569237720039448) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441222253865320504) (lf 10403086356) (lf 1441222253865320504) (lf 1441222253865320504)) (lf 7315693605)) (node (node (lf 86321394720907) (lf 878297594512916496) (lf 86321394720907) (lf 86321394720907)) (node (lf 1417261) (lf 98966515908636) (lf 1417261) (lf 1417261)) (node (lf 119310502109321) (lf 7305793433487435923464) (lf 119310502109321) (lf 119310502109321)) (lf 7315693613)) (node (node (lf 46732801187861) (lf 954857684640227372) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 7379517376979811090472) (lf 1482805) (lf 1482805)) (node (lf 134704738771141) (lf 129753378816036) (lf 134704738771141) (lf 134704738771141)) (lf 16443416757)) (node (node (lf 48932092846089) (lf 702640711002193936) (lf 48932092846089) (lf 48932092846089)) (node (lf 31339638497305) (lf 7822320306140008218676) (lf 31339638497305) (lf 31339638497305)) (node (lf 680011) (lf 8560118003799113007142) (lf 680011) (lf 680011)) (lf 3490065))) (node (node (node (lf 1122313) (lf 3473749) (lf 1122313) (lf 1122313)) (node (lf 100616656707719) (lf 8855256894083166552088) (lf 100616656707719) (lf 100616656707719)) (node (lf 125907571875973) (lf 14496784472) (lf 125907571875973) (lf 125907571875973)) (lf 7449944167)) (node (node (lf 25839664226311) (lf 774708756574732316) (lf 25839664226311) (lf 25839664226311)) (node (lf 15906218149) (lf 8855446047466539712540) (lf 15906218149) (lf 15906218149)) (node (lf 7315529741) (lf 107761535320076) (lf 7315529741) (lf 7315529741)) (lf 16175194347)) (node (node (lf 117110136348821) (lf 819754099167117364) (lf 117110136348821) (lf 117110136348821)) (node (lf 101716973625493) (lf 95669054717996) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151174) (lf 118759604551736) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 17248985325)) (node (node (lf 972878684850651272) (lf 774698305040252944) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 499739) (lf 8855401025763917086774) (lf 499739) (lf 499739)) (node (lf 761885) (lf 1062968266563715152) (lf 761885) (lf 761885)) (lf 3522845))))) (node (node (node (node (node (lf 155659) (lf 3522847) (lf 155659) (lf 155659)) (node (lf 1302683) (lf 8264925050528321617936) (lf 1302683) (lf 1302683)) (node (lf 417835) (lf 13422362688) (lf 417835) (lf 417835)) (lf 1810589)) (node (node (lf 22541666230281) (lf 3178841) (lf 22541666230281) (lf 22541666230281)) (node (lf 6715398561535624495238) (lf 1008889885857677336) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1026937276495052932) (lf 15973179502) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 7449927719)) (node (node (lf 9961448974183116652550) (lf 819740898585133084) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8707709974640019669132) (lf 8264898036627138740254) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249124504285802479628) (lf 129751768203276) (lf 12249124504285802479628) (lf 12249124504285802479628)) (lf 1958123)) (node (node (lf 7822230218758660702340) (lf 12080144436) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702322458773) (lf 8264961094718503436332) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415315) (lf 135252279214136) (lf 135804250415315) (lf 135804250415315)) (lf 140753864851676))) (node (node (node (lf 1089541) (lf 3359023) (lf 1089541) (lf 1089541)) (node (lf 10551960965571011592206) (lf 8855337954478412857360) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362575901) (lf 123159530176596) (lf 4362575901) (lf 4362575901)) (lf 17181712600)) (node (node (lf 92919001391241) (lf 3309923) (lf 92919001391241) (lf 92919001391241)) (node (lf 11342766245) (lf 6715326497336932417564) (lf 11342766245) (lf 11342766245)) (node (lf 44535120453701) (lf 972885282054144068) (lf 44535120453701) (lf 44535120453701)) (lf 13282160193960349040712)) (node (node (lf 1187857) (lf 810737553727979550) (lf 1187857) (lf 1187857)) (node (lf 8781505959233624260750) (lf 98966650126366) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510223377) (lf 127552879132686) (lf 6510223377) (lf 6510223377)) (lf 16175194349)) (node (node (lf 118208171548823) (lf 13422362691) (lf 118208171548823) (lf 118208171548823)) (node (lf 93696104730989123407855638) (lf 8855247898978539700270) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106603545) (lf 15838576720) (lf 48934106603545) (lf 48934106603545)) (lf 211114890494048))) (node (node (node (lf 13221601413) (lf 3408193) (lf 13221601413) (lf 13221601413)) (node (lf 29140078338053) (lf 6346391613663047041048) (lf 29140078338053) (lf 29140078338053)) (node (lf 4228243487) (lf 1098963530357309448) (lf 4228243487) (lf 4228243487)) (lf 1990891)) (node (node (lf 13624270987) (lf 3162487) (lf 13624270987) (lf 13624270987)) (node (lf 15637749897) (lf 94568469331996) (lf 15637749897) (lf 15637749897)) (node (lf 57730333810761) (lf 127552476479496) (lf 57730333810761) (lf 57730333810761)) (lf 7449976939)) (node (node (lf 10134659219) (lf 810740302842593320) (lf 10134659219) (lf 10134659219)) (node (lf 131952939434128) (lf 8855401012569777553438) (lf 131952939434128) (lf 131952939434128)) (node (lf 64327403610181) (lf 10066984982) (lf 64327403610181) (lf 64327403610181)) (lf 16577880243)) (node (node (lf 7896026205551422750854) (lf 6641512492847125954576) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651826838) (lf 8855401021365870575662) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008925627905638552) (lf 140753327095916) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3178761))) (node (node (node (lf 9597689991) (lf 3342663) (lf 9597689991) (lf 9597689991)) (node (lf 8412490009117514285188) (lf 8855211858086892765208) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 680003) (lf 11006861348) (lf 680003) (lf 680003)) (lf 16443580645)) (node (node (lf 95118293082253) (lf 734172511369134104) (lf 95118293082253) (lf 95118293082253)) (node (lf 11068532857727317475340) (lf 963856087936139292) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1044945627757707400) (lf 7969885227341442498568) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16175177957)) (node (node (lf 99516339626131) (lf 11544059948) (lf 99516339626131) (lf 99516339626131)) (node (lf 64325255864357) (lf 109962437656616) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470204565) (lf 107763280150566) (lf 134704470204565) (lf 134704470204565)) (lf 13798700558169410289718)) (node (node (lf 101715094462601) (lf 6346391609265000529936) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107875993) (lf 117659824472116) (lf 101717107875993) (lf 101717107875993)) (node (lf 1810587) (lf 1044936275599687736) (lf 1810587) (lf 1810587)) (lf 3162391)))) (node (node (node (node (lf 1138821) (lf 3309861) (lf 1138821) (lf 1138821)) (node (lf 10478164980977407000588) (lf 7822230214356251344912) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1548459) (lf 14227767360) (lf 1548459) (lf 1548459)) (lf 1843297)) (node (node (lf 79791760605864921497911300) (lf 3391835) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8486322024707295297670) (lf 109961363914776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027736542807803314182) (lf 747687708499165220) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16040927463)) (node (node (lf 96216999387271) (lf 1008892084880957468) (lf 96216999387271) (lf 96216999387271)) (node (lf 11142112669538808283150) (lf 774706001621647390) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 13624729743) (lf 140746884644876) (lf 13624729743) (lf 13624729743)) (lf 16040911023)) (node (node (lf 30238247673875) (lf 12214362166) (lf 30238247673875) (lf 30238247673875)) (node (lf 9002839869819446395028) (lf 1008900880973955116) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415255) (lf 118760409858116) (lf 135804250415255) (lf 135804250415255)) (lf 134156258083004))) (node (node (node (lf 4630585349) (lf 3424565) (lf 4630585349) (lf 4630585349)) (node (lf 855771350710796430) (lf 123154966773776) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12685058221) (lf 131955757547606) (lf 12685058221) (lf 12685058221)) (lf 843811)) (node (node (lf 6198790635083801870468) (lf 3309929) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12416524455) (lf 7895918118056491204636) (lf 12416524455) (lf 12416524455)) (node (lf 48933703852103) (lf 127553751547984) (lf 48933703852103) (lf 48933703852103)) (lf 13282160193960348811304)) (node (node (lf 44531361882121) (lf 900809546275553310) (lf 44531361882121) (lf 44531361882121)) (node (lf 11745435793) (lf 100066161770526) (lf 11745435793) (lf 11745435793)) (node (lf 12396716473473078722576) (lf 91269397528596) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 141303419347177)) (node (node (lf 100615985488019) (lf 14227767363) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107859607) (lf 8855256906177794457646) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287332377) (lf 17180917840) (lf 53332287332377) (lf 53332287332377)) (lf 3162371))) (node (node (node (lf 7231862348606289805445) (lf 3522881) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88255274378863047984037892) (lf 7822131139562495524888) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819226783) (lf 9396248588) (lf 12819226783) (lf 12819226783)) (lf 8929278100447367282850)) (node (node (lf 1946263563) (lf 3342711) (lf 1946263563) (lf 1946263563)) (node (lf 11745468587) (lf 8264925057125391384604) (lf 11745468587) (lf 11745468587)) (node (lf 119310502125765) (lf 6789140484234552836104) (lf 119310502125765) (lf 119310502125765)) (lf 16040943819)) (node (node (lf 1220629) (lf 1008898686447255592) (lf 1220629) (lf 1220629)) (node (lf 12282405043) (lf 131951999451166) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726248130400632900) (lf 140747555733526) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1675403390463279156)) (node (node (lf 48929945346069) (lf 7822104113566684741648) (lf 48929945346069) (lf 48929945346069)) (node (lf 31339772813353) (lf 131953073193006) (lf 31339772813353) (lf 31339772813353)) (node (lf 761939) (lf 135256305746036) (lf 761939) (lf 761939)) (lf 3293449))) (node (node (node (lf 10134610055) (lf 3457357) (lf 10134610055) (lf 10134610055)) (node (lf 30239724216359) (lf 95667712540696) (lf 30239724216359) (lf 30239724216359)) (node (lf 1728707) (lf 12349038648) (lf 1728707) (lf 1728707)) (lf 15906676933)) (node (node (lf 774698310208405636) (lf 89620398735384) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11611234445) (lf 7822320292945868685340) (lf 11611234445) (lf 11611234445)) (node (lf 1663051) (lf 78074720927756) (lf 1663051) (lf 1663051)) (lf 1080994218402152620)) (node (node (lf 99516339658901) (lf 819750800632234030) (lf 99516339658901) (lf 99516339658901)) (node (lf 93089501971846011145191444) (lf 123156577386536) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9002984002601856041108) (lf 129753513033766) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16577880247)) (node (node (lf 119307280490633) (lf 7379409277394614468624) (lf 119307280490633) (lf 119307280490633)) (node (lf 101717040857240) (lf 963870381587300406) (lf 101717040857240) (lf 101717040857240)) (node (lf 120960373571738) (lf 972885277557784644) (lf 120960373571738) (lf 120960373571738)) (lf 3326231)))) (node (node (node (node (lf 1204359) (lf 3227943) (lf 1204359) (lf 1204359)) (node (lf 121506572181645) (lf 8855256889685120040976) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564827) (lf 1080987063388209216) (lf 1564827) (lf 1564827)) (lf 12986944728738600517712)) (node (node (lf 84122371432583) (lf 3375457) (lf 84122371432583) (lf 84122371432583)) (node (lf 57727112241189) (lf 116558433779736) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503794375) (lf 828753601303609382) (lf 15503794375) (lf 15503794375)) (lf 16577847527)) (node (node (lf 96217938911371) (lf 1080971123422527516) (lf 96217938911371) (lf 96217938911371)) (node (lf 11745452175) (lf 783713200876404766) (lf 11745452175) (lf 11745452175)) (node (lf 13557612686) (lf 82472901722126) (lf 13557612686) (lf 13557612686)) (lf 62129856913489)) (node (node (lf 47832447049751) (lf 123158389325888) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772796967) (lf 116559775957036) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116066455) (lf 135253084520516) (lf 135804116066455) (lf 135804116066455)) (lf 16577847487))) (node (node (node (lf 4630683653) (lf 3178809) (lf 4630683653) (lf 4630683653)) (node (lf 303139) (lf 6715317487938654404632) (lf 303139) (lf 303139)) (node (lf 1548461) (lf 10402988040) (lf 1548461) (lf 1548461)) (lf 1925349)) (node (node (lf 7379454317793767399558) (lf 3244399) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128105521160359) (lf 756690503600504860) (lf 128105521160359) (lf 128105521160359)) (node (lf 48933166964745) (lf 78074452492296) (lf 48933166964745) (lf 48933166964745)) (lf 132506789159081)) (node (node (lf 1225023080250834952) (lf 1008893184392585246) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 16174653609) (lf 1080950779504230430) (lf 16174653609) (lf 16174653609)) (node (lf 5839151123) (lf 9932767252) (lf 5839151123) (lf 5839151123)) (lf 1153054011731837160)) (node (node (lf 118208171532423) (lf 15033720928) (lf 118208171532423) (lf 118208171532423)) (node (lf 135801968418967) (lf 1008901980485582894) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441764553) (lf 135254426697816) (lf 119311441764553) (lf 119311441764553)) (lf 3227907))) (node (node (node (lf 2617319431) (lf 3260741) (lf 2617319431) (lf 2617319431)) (node (lf 125905692598437) (lf 7379454317788934766616) (lf 125905692598437) (lf 125905692598437)) (node (lf 1441187619047702584) (lf 10403037198) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7047258181)) (node (node (lf 24740957888517) (lf 3416479) (lf 24740957888517) (lf 24740957888517)) (node (lf 15772016811) (lf 7379508363183486566428) (lf 15772016811) (lf 15772016811)) (node (lf 119310502125705) (lf 8560036922513145774088) (lf 119310502125705) (lf 119310502125705)) (lf 7584194667)) (node (node (lf 46731190542357) (lf 810742501865848876) (lf 46731190542357) (lf 46731190542357)) (node (lf 16308953267) (lf 8264925063722461151272) (lf 16308953267) (lf 16308953267)) (node (lf 134704470319301) (lf 11006509092) (lf 134704470319301) (lf 134704470319301)) (lf 16443662517)) (node (node (lf 31337759285257) (lf 5829873768000938803216) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339772715033) (lf 1008905279020466228) (lf 31339772715033) (lf 31339772715033)) (node (lf 778315) (lf 7969822192339821985828) (lf 778315) (lf 778315)) (lf 3375377))) (node (node (node (lf 13355901063) (lf 3375445) (lf 13355901063) (lf 13355901063)) (node (lf 88859811120682653817520134) (lf 98966247473176) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681115941660810297348) (lf 13288824902) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15369543845)) (node (node (lf 1171471) (lf 734173611149213724) (lf 1171471) (lf 1171471)) (node (lf 130303739125901) (lf 8265105201110486532124) (lf 130303739125901) (lf 130303739125901)) (node (lf 5033730061) (lf 90169349013516) (lf 5033730061) (lf 5033730061)) (lf 1648379043718709350)) (node (node (lf 117110136316053) (lf 1008901984982138926) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702322573477) (lf 783720897457799212) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426915254343) (lf 107764488110136) (lf 65426915254343) (lf 65426915254343)) (lf 1112522164304265398)) (node (node (lf 972861642219094152) (lf 6715371526736136437776) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 516157) (lf 8265096208204882935862) (lf 516157) (lf 516157)) (node (lf 6510321693) (lf 972886377069412422) (lf 6510321693) (lf 6510321693)) (lf 3440925)))) (node (node (node (node (lf 1335435) (lf 3391789) (lf 1335435) (lf 1335435)) (node (lf 990895282651873420) (lf 1008885487811166224) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 855787295240175770) (lf 117661166649416) (lf 855787295240175770) (lf 855787295240175770)) (lf 12987084341976316444752)) (node (node (lf 110510650499205) (lf 3490145) (lf 110510650499205) (lf 110510650499205)) (node (lf 31338833158153) (lf 123155503644696) (lf 31338833158153) (lf 31338833158153)) (node (lf 15503909063) (lf 891820488761327684) (lf 15503909063) (lf 15503909063)) (lf 16577781927)) (node (node (lf 10671480967) (lf 756694358199435294) (lf 10671480967) (lf 10671480967)) (node (lf 16040452239) (lf 95668115193886) (lf 16040452239) (lf 16040452239)) (node (lf 6510223433) (lf 101164599672846) (lf 6510223433) (lf 6510223433)) (lf 13577380161132323242064)) (node (node (lf 100615582834835) (lf 1335360) (lf 100615582834835) (lf 100615582834835)) (node (lf 30239992635415) (lf 123156845821996) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108004270018969750) (lf 135253218738246) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 17181819070))) (node (node (node (lf 11074084997) (lf 3473723) (lf 11074084997) (lf 11074084997)) (node (lf 1400995) (lf 8264843990133075312664) (lf 1400995) (lf 1400995)) (node (lf 4362592303) (lf 828747552714588168) (lf 4362592303) (lf 4362592303)) (lf 1925351)) (node (node (lf 9597722763) (lf 3482023) (lf 9597722763) (lf 9597722763)) (node (lf 101716168319113) (lf 774704902110019612) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535120437257) (lf 91268592222216) (lf 44535120437257) (lf 44535120437257)) (lf 1049465172316979368)) (node (node (lf 9731940489) (lf 10940039198) (lf 9731940489) (lf 9731940489)) (node (lf 131953073684648) (lf 8265096195010743402526) (lf 131953073684648) (lf 131953073684648)) (node (lf 16309215443) (lf 140747421515796) (lf 16309215443) (lf 16309215443)) (lf 16577896691)) (node (node (lf 7895918115861830975622) (lf 16107044931) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 7010591510958326464662) (lf 8265096203806836424750) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622493337) (lf 135255500439656) (lf 123709622493337) (lf 123709622493337)) (lf 3449251))) (node (node (node (lf 4764852231) (lf 3211591) (lf 4764852231) (lf 4764852231)) (node (lf 125906229502117) (lf 6715389545532692463640) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441222253865304120) (lf 10403102742) (lf 1441222253865304120) (lf 1441222253865304120)) (lf 7852564549)) (node (node (lf 95117487743115) (lf 107212047908880) (lf 95117487743115) (lf 95117487743115)) (node (lf 24741897609229) (lf 819740898383806492) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595131529) (lf 882780299124572168) (lf 128106595131529) (lf 128106595131529)) (lf 13429734148749317144620)) (node (node (lf 83418980840614172431630340) (lf 1008900885470511148) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339638579237) (lf 8264961092519480180776) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311307415701) (lf 130852890460196) (lf 119311307415701) (lf 119311307415701)) (lf 134705544077493)) (node (node (lf 10330428896601853558792) (lf 7379400270195359711248) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35737953443865) (lf 109963242962996) (lf 35737953443865) (lf 35737953443865)) (node (lf 1007699) (lf 8560172046994641551398) (lf 1007699) (lf 1007699)) (lf 3522833))) (node (node (node (lf 13745036271623) (lf 3359063) (lf 13745036271623) (lf 13745036271623)) (node (lf 127005875314855) (lf 100065759117336) (lf 127005875314855) (lf 127005875314855)) (node (lf 1026937276696404162) (lf 14496522328) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 7986815079)) (node (node (lf 25840603766799) (lf 878296495806578716) (lf 25840603766799) (lf 25840603766799)) (node (lf 12684992653) (lf 123155772080156) (lf 12684992653) (lf 12684992653)) (node (lf 7315431437) (lf 108861046964236) (lf 7315431437) (lf 7315431437)) (lf 16175194343)) (node (node (lf 117110136283269) (lf 98966985769012) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702591025317) (lf 810742495222071340) (lf 134702591025317) (lf 134702591025317)) (node (lf 103366625961301253300994070) (lf 127555697705016) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 17248985309)) (node (node (lf 237595) (lf 7822194185559232315408) (lf 237595) (lf 237595)) (node (lf 1007677) (lf 117659958689846) (lf 1007677) (lf 1007677)) (node (lf 1843421) (lf 1071975465952673872) (lf 1843421) (lf 1843421)) (lf 3359007))))))
set_option maxRecDepth 524288 in
private def p29752 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xec41464f3b88c200bc23b4f3788d23cda756c7dd1001215616b841e8ed33ab442a47658ed218ac3b24f3780963cda79cc2390d1a09da041c69501053cde26d84849e6b1f44799c84310ce3aea798c4630d1215dc2484f2f863a39e2796c1f3058602da795c4530a153c1645786ac916322c440e436987320da441b8f049e53003400d86730aba121217fc2ff05de107a793c89510353c9618080ee9e47194c3564f218d5a3b8e74d88aa842b0bfc10a8ee29e3f118432f854708ed3c762dc85390b393c6e2a484769e33172c24a85c69d4719cc2ae8ea29c4f11a471348b1908622c43544f179dd2016478ac8af1e2702443e7c8950f9d3c460f4806901690f1e34e806d09450f161e28413078d3c3e01d81391da13c3633386be9d2b08dc74a4f0584723c1240bc8170fab23243ea4f0b8b1a128a784c011001a06f2783c00d037d3c16341806104ed206611c8143039a0e6413b819b10321fae45c87ea872709640bf838f872610341c74f03892a1662721c0791c853c060b886050ad93bfe38187989c9311447244efd889a1e7277dc03b015e005407741c5838a34c40ec8d7c838b075c0ee8d388383071400b81c09df33be477d8d5b053e35fa77dc2a3054a354a77cccc719820a8465e4ef788823bd63058e889de729dc1ef8bda9de3051c0c04eef8bfe3bb63d68624904322fc4104eeb8a3614540638124904b21444124ee98d021ab2773c2cd06253b9633b826a8ab315642f74ee3817e03aa770c11900490a3e225844f051d3b7e22483be9dbb051c0df4edb9bfe37ec38a8dfc9db303545624ed7908622c23d8c7b11155093e11b803305c2093a76ac17d07193b4e05f81249da302fc0774ec982d23b22767c23d0d3e0a3a766c5e50a2920d646888349d9711a433984870c0a159c22f4ec98c0a117a11ac44f0469087e102821e9d8f02fc0764ec5841608140764ec38a761d2a461c8d511853b0611f82d100493aa602c8ea89d7f1f1c3d8c7b110ba123a75ec0190c9d3aee346848f88c6123a75cc46300ca12423a9c66104a61d4c40688c59172231275bc34f083d3ad611e869b0c9d3ace71187c69d63019c7484eaf811e202e4058ead91aa1f22755ce2311553aa6231848f011e3a9e42e88d30f8d21ee468887a9d4b1c4409285169d4711a426e804109093a8634786ba9d3f002c40488d30f5d3a76213845899e700cc01c8cf28917118c2454e9b91a6217274cc237049d3a5e03480b08e831d042f74e9586ca196401a82509d27195c26086ac906f0f8440988d3106d3a4616780c502493a3e3ae878a9d1b051c0c140f588a61e7a078c0f1001e03d2745c527026538a62258e289d1339fc30c4e878eea1e72742c201088a06441144e838eb21d543274e818c3639fe22d8e7d913e2284426450b840e08ca282c5050ba2142a734c5811c971efc40142bf89e21c1c3cf84150da5062e3c5878d0e7e19b43274185830a00440c540b9847600fc33a837f057e09a205bc0b9001a02da3dac04b09011ece00587b50f651fc646887f0902311443d04083847a0ebc15b828c8007016409780031b35020632c824e800704bc02a8d47025e016402980031a46392c6d4400388d604bc040808300ae014c02880030002348c6b4831b047a1a8473c8e47051636941d782a70cfa35ec6ab865910221ab46c688ad0f6a202c128824f06ca0d9c1708d371b56369c02585671cd139ee226879a8ac715842e345578aae158c2f74e79847a1a54159828a9cef031419081249c9b00140008e4c9ceb0d5c20f4e73869e0f0241cce63107139c646988aa9cdf382c06a8ac69cdb11a411d804d004939ae337847e9cd319bc2434e679cce1ab245ac8d31169399e73188ac9ccb19dc026848290b3225442c4e6391aa202a730c5750b69397e0248387030d204633e86570006000435680d51162093c3dec7bd1021032610580c89cbb0c6418a841e9c9b195c35688bd08ed222645c88888f8b201c30d87c511451ffe72687fe9cb7225c30d4e598ce21bba72bc28f0d361a7c3d04e558d3e0a32729c23d051d39460a581bc9c9f051c0de4e4d91b2225a0bac17b02d200920b2c16502ea009210ec6050439392e2898d9a846b081c09182349c931c443cf4e47847a1a8414747e591721f92722c8d510a9390e350828c90ff236443f48838fba226240fc8d7103d1efe3df88828d870814361482f905e23443fb46c38c0e1b0a45ec85511aa22b2361c439043d1b0636086350d851f063e088bc9c830fe41d34e3f88320c9a71ec23f0482107a715c43d1c5538ee3e087db02651fd642387dd91ae1fd23e1c84d02661f0c3ee4e3986e238de423882d91ae20b271ac46d08de17ba719c5330b0138c61a78e2f859e10bc20f4e2d886205bc22f4e2b86960e9a714c207034a08ca713c673090938964048e2391a6204a710c0cb0265213e3e2884e905722fc415482791b2209a70fc1470049387610382349c3714e42b64e198402110422d822b1c2f211470ac8d90ffd384e21f8e11884e07fc22d80d1109a084c3e187fa9c1f07fc06882131c1b04cc3ecc7f511ae1f62705c0db01a6280210ec20502e2087222fc2050439117622f83f708b938260ff85f7084e0842703c2010c161104114461f815a07f230ec61f0b9a1872702c3d5087a1172701c6d3083a17ba700c4f10a29) (ReplayFast.packedGroup 6 0x15147aa4fd98d060a7413a48338f6e20cc1d34fd780ae0a747c34e53945a28bc2d28a2a864b0c9434d8e529f43051c7d08edc91a70c944694fc3804a06bc0924199828607340cc456580c6159217bc2f70d9a3f0a7eac6190fc222627e9c34f07113f4634f828a9f9f0d5c7614fcd85ae193a7e5c5e90a313f262f685169f8f159c2434fc58da23f0e06082da91772a842d58c2e8e4b1a3c33287250d7509e645d82789df70c0477d4fc18a4a28c27dfc44d083d3ef639683449f771f747044fa38ca61c6435343ab8756070a42ec06110b93b8e01d8fa2891f123c38b8ee29f7322ac7dbce9b1d753c86340848f0cae3c827dac6570d593ece32b82769f6305ac0a641078cbe11da005c00b020d3ebe34886be9f5b01ac15880b29f4b112c1174f9d8e521ae2005c7d500151ac6158806b11ad1abe35886290d5d389e2b38e269f0301b44644f758d1e146a7afc0411ebd225644a851a9e873d0c32b8037115a391423b4f5f8cd2120a7a1c6570d553c6e7938f389c1f383c75d4f178cde120a72bc5e90a2d38ae06e8024902f041c40b82749c1f219c40e827491b33e7c31148d7863a234e34d828a91a3114c70e48cb8d42128a464c6930945040608087b29117073c445428d855e0a32460c4b91e2d1d4e11b8752917f10b470748b980ca3d7a454c23d1cad229e01d8fa49143019c7ce489f896a3e0244ac68f1ee9224e3328f42842b04ec10a4081846e0202108c1ff04210896100822484570804115424d846e0932129c23704a5092e11b824a84a308dc128421383fe084a106c1ff0419083e0ff820e91230f347154229840208a2113c201044d09e611c827884e708e4139449188c6124213ac23904e9124e231849290a3130478d480790a2201a3fec8510ff91f7e42887de90e3228444f4843914221c23ddc8430f751f4642187d08f7322543dc4865912a21923f6c8950fd921be45f886e8fb722fc3ed473d91a21cf23f0c8d70fc11ede46b87b690d7235c435483d91b220f20a2c8d9028920c646c8830911f22e44654875919221d23d7c8d30f5d1cf6460873c8c6722a4319488d914e18ca2f0c8930bc120fe44885e0907b22342f047e1911e1782204c83f08111ede41e8408828b1f840a2400b8f6e002a3d7c7af00151ee63dc800a8f771eec0054f5b840a3d6a7a4c05f1e913ce60328f38878f11ac1e34f47896e3d1a147c23d051d3b9611d8ee4849f19741274ebb80ca3aea679c03519e53a561508e948f6b11a43da4e6b88d239aa73bc0711ced0536104814c85b708fc16d428b847a0a2a144c23d0511086610282188437081410d4221840a0882135c23b04d509a611d826884cb08ec13242678476099a143c23d050d12062348480890f11a424344a388d6128a1adc24106b5150e237854284c708ec1314231840e08c2117c207045d120e234848288ff11a423f43bd80ea0ef27bcc69d1ef1020e03a80829cf301c473c4e87889a3a1a723c0791c8d39962348e649f57106420a83c09f5314e42cc4fa7833a00927d2c2c31f4704fc0574fa18212009213bc6830472395413b4f9f8bca14627cec2c3027a02ba7cdc13d1e593c6e01b8f1a9f33135c235858b078d39c62f2851690271a044098e711dd138c63378f529083112471847fb8ff6102445088409eab0d740c3481d9086207242ec29b1ea9204e11c84631026217413b8491072a15d40e143a98752107a755ceab0d55235602084dd1e211ec634087b086d30a6c1b447ef91aa1fba72aceab0d590ef611e83bd1ca93b8e77186aa9f2f17a42d0428d847a0a3414583a91cb93cf611e8f3c9f2b226443cc8d710f13c6e23086571e353e4e1578e429eff015c3568f7f1f0d3e163fa84568acb118c7c245598aca156223bc46108ed3e4632a86ac9f1f08e413b4f5584721a0c7aa4f8d8866107a75fc6811d7d3e2e094808e9f131a042474e43847a390a7c3c02b03b2024208dc11b00493e162bc84909c870ebc7214f83818617ba7c0c6551dd13cf634f8f3c9daf1f4476b86aa9eff3b5c3e84f7d8e2220427bdc76901213dbe0f68f6e9e1701dc7854f7988d601dc2cb84a29033018440c4f75858e3dd2003c007020d3dde2d68a969eeb1cac35e4f738cbe15343a847d391a61f4a45bc8c9116d3dc60f78f6f807a02d245dc81d108622ea79bc6690abe3cda41dc8d91076102279fc6931e7d3db60a181cf0a9200dc0af4f6b8c7e1aea7b3cf6701193d7e2bc8f5e9ed3199436487250ddd3d9e3e8884310ce1236231848c9ebf118c7af4f6588660e227afc2990d1a3d7c1cc8f389ec701843458818910f07bc01e80b08b6b217446988870b693cce0328f331e713d8611e8e428ae7079405a456f8ade178c2b94f339e662072445c1430a92066c2da87ef1086222a242c46909093d7e79384909ebb123c08387d510c13d6e302821a9eb31a4435d4f578bd216623f3c8d30fcd3d561cc82769ea711a402384829ea319a435d423384663b4a7a7c14303353c2e349846b09aa3c2a73cc31b1cf13d36321864500493c9e79388649e7f19a479f4f4b8b2217ba7a4c685091d3d1e02c8f309e8b1d0c20f4f4385661cc435d43bb876a0eec20f4f4189a21af246ac843119d229646a88a50c653cd611e828c918f234c46340959e6a0232049c6c90ddd0006049800101293cfe26886b89e7b)) (q (ReplayFast.packedGroup 6 0x18f42415141875e0a1a40bc30d0d0e205a89fcc69053a320289ec653053a1aaa89dc5ed2032145289cc7330e4e44d620b879ea083385c22c501980f24062816c84708ad382e265865905464102655c821109532a670589e2994f17b428c4c9f896640b227bc4f710791af633286bc917312dc45c449183a615e424844b5896a44d425584c1195512d664f8ca9096a329a89ad135195944de31d863d004944d62548cb0a26711ac28a51318e5e1aea897c209041611a40208024a25b0a44895c5ed22531c9428a4faf9f5e1672798c5491e61449e3428ea8a1bb012486e4f5d80be3d72892c04b1de13ad63648eb48cff19fc356512180b20a7c8905123853244860ee80909e9b08241058f4c992701540e5808a98833104026804118753106620803f19253d3e30590f0994715d41ca805503963d3a629c44108b1314662984fd09f23142629cc5309fe328a88fc6811d5144760c982269d1f180c2198e8e9e6315dc2da8f309ff71a8403c8ffaa2370dfc132511981b6084a88bc5ad14514456337866d0ad1444e41a88488d9f1b3c2f751118c0a031c2f7510f8bee41fa886c6c3008643220d8c1b1036e0092885c59f0b4214e42e550dd870e4372884c6e70dc2193a883c7570eb6193a882c44b0372142a881c6410c6a1d82880c5f721d543fe22581a5045d43f60d38230a1f7069c28550f9889606d411750f78bee43ac87ac8830c3543ce30e81330fbf1f7c45150f184560bae3ff861885cf0bac1fd82e6a1a716e486950ef81ee1472876cf970a3943ae21680d1042543a66f88ceb095a37e2873c1110942146a872c27d0789438e21c878aa1c314cc2d38552a15f181c85750c98c0e432286fc4252161437633a826aa1b7181c71644f58bba13d42a850d9894214727adc1711eb542ee21890baa1af09ec1e250d58e0a433285fc775217d2fd65ef83cd17e9434e0b8856aa1a306ac0fd50cf889a1dda866c4510f3d432e3008e2c8c4b17fc3d58624a19310e422f50c78d3e0a22862c5410299430e0388286a18317fc31250bf835a0f0a85ec4f3019142ee0b78218a17319c413350598cda416437750b78e8e419285ac5070bae1852859c6750ce21e3a858c2cd05d142be21c878ca15b10e410e50ab829e1542854c66d0125428627990a08dd30a0c76f46e38dd21b8c3275071886a039c10c816102da41c42f28097004a3b0409e80c8a14f1b5418347ad886e1eb2851c0e52145429612a8388a147037c01250a18216032284fc34f071942763378484a13720d440147ad8bfe1eb284cc6730905425e1448e470e1a146a84ac69b05111eb63d69082a1271b0c30383010f19424612a838aa11f14e42cd508d81ce1b0a845c49f0c9d0e9613783a4a113039c10c508788260e322ddc5bb0c4542160bb838ca1071bac3c650818e821d8283fc155042141f62eb8506a0f705f422f5079869620ea83ad0750a0541de34a8288a0eb21bc3fc507388e21402838c0e7043d41be0258f1684c701241314e8b81aa03fc1158e8b20db1f6c402449180ae12dc34680911d4e1242835c1e51db93e0626c8f809e8319a47a05069a05e0d9c1f050678086062410282170bdd387e0378e1e9f1b1d841a78f8ca0cb05241ad5063a09a107a192c0710649102632c802d0f921f1c7318e23010209447ec8429059a1022001c09100060002204c68300ae3f642048f8e905320a418944098696110c189882b0811041e2a68106a0c3049c75448d380e2234a82fc7cf115e417634186aca0b71a0c74950598c8e1d82139c02b09863ffa0ccc04504cd04063e387e71c461f2411c900f0732050c316827302020662821c6772085415e4058250858301241604f558cc63d5282ac74306b53fee33b804d1ff50e0e024838304c610d47785053808e1202828c02b03ae2302827c677009a121a826c6d105b5412e0178090a093191c31b87609f1700a40298f8aa08f163426788caa08b0ae41bf8268a08701342425041805219f4097903f8e2e3b5e76b808ea07b16142f74fe39fc60942782c7cf1e0940ee2af87b4891f19f4247503985ba3b4281bc04d1ff9389e0258e269ffb0ab47fe501b8cd2406a81ac50f0bdd0b06160866b20670df4134502f86ce40ba818c6670d7140be3308250a05b1a14014812f1d5140ae34986bc90730d3c1e143e190720f827f1cfe302bd40a60a3850aa04f3edc3e350258cd2136c35f4b5d878a0e645ae4eb38d0e015c096830d011e3acc13a50238d26135435f502180ea3ff280fd01d051a18d4134826706e60bb472e841f075a0a1a80ec2f906f6098a80dc4d109054066350828aa02f0bb420f501580a63d24753808ca02701ac05a4e9783d23a5a808c03706ca0942807c06107323e3a806c87b107d402e7f288aca0131a4c35f4e1b82ee386a803c1a10299401603481e70169400e3358266a00314e42f747bd8072198c7ff836510b61ef41284fff8a9211da7dccfb90d553e763478f9c9ffb1a543358ffb9e6a0a2c134884104cd3fe633b82669fef1ac428d4ff585f6099a7f9c1cf1fe315942bc85b49fdf01a40f380ae9fdb00fc1314feb8d063fa674a86591ccd3f9e03582b1015d3f9673182509fc71f944064fe18082137c0594f0f8072196435588ad1cc63a6416e8f0e9fbf19643564fdd90ca22bc7edc6831f693d5601c847704a2) (ReplayFast.packedGroup 6 0x205e02e8816a2231a0c89e45d1840a444227ac5d109e9446e02b9122a04312dc890448f8962123a156c2ad2041316e2608c5a9e4312ac79051198ce611fa730c6091cc131163308c44a17f113485f50d38a72434a849c60d2239324e0158c92a12310dc849507f885641fa001c0290005416e14d905a9fff10bc8484fd7899a3f5a792c0371ffd0eae0a583aa8407011c79241458406051239ec7790e790da60e68368a1c710b47e34f418d263d02083c037020d41ae034906aa0f7181483d501d85724072823c077208d08560218214992319c4648414986f20522631c67318c53fe60268ff8a023181c8714f5f89be3d7a465c07911953b960268ee49fb317d4292861a9f8f17f488c4fb38bfa3e1488c4f818bfa11643fa91189ee7087c88680ee9edb117c10f80bf02e93dae0bd82209eb310cc0bb875d07193b7e13d8ede9eab109422b4f4d8bf643aa656c5fd19593d1e2278123045d3cf607390ba9e6306447034f278c1217dc30c4e699cd208a2789c3d308b93b3e218821c9d7b18340c982289d57044c0a04e419c2a2114401883507aa390422b4e9982263872730c5a51c65390e229879c9c1f069422583be99671c0c07a4cb18a5204ca657c0711d9d326e64d8518995b034c1094c9b9da601cc28a4c9988a21c143cd4c97880e10f422b8397061d325601f82bb21713246022830504d5323e0168659118105260a4905498e7015c7ec4c659c8a398c7aa4c6380963f1a630c4d91ebd316e14d8fb298b301a40a381e5038531562b28f27201d31260c98195165d311e626812918ad31161b6825098870ae41c64c419d5609d261fc71b0d5d30f61cc8276938701944e14c3b8072198c74c4c3580363af2619c88b03ae3c4c40749c38d1a383a445c6632021222644489c702ae2762444c15d02b2270a42bc8090fce066a405c15904a11f964058080882f105c20d85eb0e961df43ce46bd808a222a1d9c6652261001e64183b3000d12d602690b887671cc43328291082e3d6439287a0800f320c34a84b50522082410386bd000e090c33890b905fa012488d800d004e09941ae8c3b227e31046228c431866311c32b84c11ffe152442b87e5111223147b68f73186a1cec62483b3037a071c0e48e609877320c00382910d7a42e400684171e7a235c3d04007800e325a3e9c0711e61001e25a8c631876001c006807118b21f4c093812918e631523e9c2910d2a1af425a8c63187a318461d8cb1000e01e46568579096e325401681d300aa3d9a003c2910d2a1af425a8c63187a318461d8c95005a32c40e980550bd63cf4659859d187e001c3e3808d094a12dc4658cac800f15ec0e9805505223a6c3e987e71e8e32b480c8f6106120c6c1ca8c59000e066a61fc4b518c630ec0938f3118b204b46574c3d841217ac1038075077a0ebc7218599038d30ee1518c648d7b12d461d8c3d0d7a326a61ecc3f1e9a311261dc4b5052242e461e8291001a3e0234ac4b50522316c34a867105fa3dac61e913b187530f66488c45187a0a6c61f4c3b8bda1a5414890b9001a451a34acc5b096a0a442f68c3b2276323c61f8f4d0d2a3112647c291096a316c61d913b0bda323c34a8c9a991f0a4425a8c5b187644ec2f686bd0d2b1a5426a85169877323c61d8c3d052630fa62dc4b5052217b464c912b18b61994894512b852210442f3867105fa446c3c58faf8e660d1a639c205041631ca64cc291225644b418082911932003485c84b51f5e318a895c665204644aa896c2911932003485c84b5040a082c0798faf18c619947b54faf80e2050264cc4b50522326485c82fd008a44e419f811502813dae3988f6b22a1326664c82910bda3ebc894d02322513ebe14884b518c63e0646b85ed2276146264cc4b50cca19c462d4c6399323ebc6224c5ba25e30da62ccc5b05463162630cc630546318264bc4b5186d32467c0912c991f324414f8299191d324664b8295192144be63282a31901326e64d82a319211af615286bc993344bc64c8295192944be14e82a3191d44b664d829d192d3ebe61e829718753e06152829919313d3615082a518751af6622829f19291a5639886950d793cc610582070636049263bc1e5015d31ce18080ea911719c41828266896b222c25a8c6911271a5444944b5896a31b4148829322a9222e25a829118da32041509154896b0a442f59137039207b40f981e722ae3ebc11e8f3d225e16747c0888b119612d462f8c7718fa31746398c8b00c63cc2445c23d225e079c0f981ed0412082c25280a31e9a009479a846b072a317c63b8c5d00c631cc63e857911153e060f981e70bd63cf42ce85ed1f0244a27d7d13703ce07cc14885eb225a454c33284d91f5e3e02896d12d22a5455e148806700d601b48ab91538522454c8aad15518c9455e2f687250a39455601f90b8a26f44dc01d8041189a31cc27d8c7aa2a31cc433286eea0571cc4332902aa26f0a448a89155015e3d348ab9139226e1bbc19586bb05223d341459159a2a6319289bc209041644da8abc209041619243258024a2ab01b44508fc8a2a731a414b8c80a2a30a4485cc2fd2171453e3b48f86a08b19d48224fe38cc20db47f1514d90163a528a5c04301d545262ae8760a28f235c28c4eaf8cc600e47578e98a2770c6c03888d72275451614a808ea28701b4020912f09a6))) (q (q (ReplayFast.packedGroup 6 0x1a472891b0a40b350c68f806f1ca248122a1c5430bdd47be8f7829f053235428f7ccbf052632f28d6d1ad05360a6466351ad9ada0a9465f4db39b6636d438a8db0a2eb0f5c54f4e7785a646123e9cbb7166a03fc5b0842f024e2a1c043917504da1f4c8d6834f240e39dc65b51ad96c22fc41eb91aca2eb2a1c2179175069e0efc8d88cb7186e107c03782d1024946c6217806923de02ba8bacb61176e2fc48d89174a3ab142c8ea8e1ca40f10bc7f391ef84ba47ba3e9c7d318ad345e03880751a2d39de73b841ea40b31b468f841f240701bc7484f3580d63cd2900c27f078147fe0c68230a3fb113c7174e338b4e38ca8fdc1b9078547e60c883a69167063428546df91661b7a2d8cc210b62309a8a9c60522a547de21f8bcca3cf11343ba91e6a3eb01d487651f39cae166a8f8c43d07aa11628f7c03d071147b68f581c29c83236c72043dfa3da0f7c1ea8b5ea3db29ec1e98a589153114c45451eb86a2051c1c451e98eea1e828f3c7030f41479654f83df16dd478e1538326a3c3211c8dc8afea3bf104c1a891dd9dc238728edcf85041946d657f8427236947661fd8456a3af05dc1c75121885e44841c451d5833a3b828dec45b084a2e7a16bc2d723091d163a2859a9e9b13c438386d285031c3414087a10d220b22190d0db064134be65590de994f125427244559c2a03fc1cfc39f0bb208aa190cd2f06423922003c007189a034c55c432195fe11541a783e51a5e10cc1908f59217e329c3d18427173e2d3461391bd1e990c862248207034a383c20f83210461329e3d18841194e109c57f4ca7840e2d34616860d1c321c4407b8ca6a3a7466c6564b4b979630ac5a591af1d5a32b28e8cbcd169a46bc61651c59c6a062a83bc75d07211156697845520ee39246188aff0f4647128e7c2590711471621391c5084e1fe43ee8821108e116c200843d170e1b6c06982e8a39b36046a982e119f546e63ee91c6a0ef34bc83b8e48a36b3e146565077a0ee2bfa8b3c7631ef941de19491a520ed346e2178d1a9a5f115469750778f46117442387dd084e4712697caff084e34bc8b78c311f6747142948e0d81a63832697c42708a630c48e2852901a61fe43ed91b50265346e183877d071d115622a83e51f65115632d84548cf710f423a445588aa0fa4093833d08aa0fa43d4842f05ba45cc1e5871306ba1bac3c687890be20dfc1c08cb3239224444868ab915c22b3c8dc826f1a36430c6b78d511a5e1c0c15f865d006a35c488382530d8e19ec8b388089a37346c83b8d1ca393109c22b88470fba084c06587a7082a0c1a89bc7631dfd3ece3d4845511b711343d3c7030f3d115622a865b8f52392223ac4271f6511568e487a30e260d74093865b08aa469489b8aff179a1e9c46d84331d1e398c61391c50ff2034c4108337173e03c416690df05c61b5436e82510f12009c23a875b090e33f276cc1730711196e8b9865b239a211c3ee812701e2471c76c8cfaa39b115c7aa84271589196e16e91c90f461c4c19b8e8f0dd6360432d87031dfe360c86386c71aca1b7c34388b28cb7197432d8d532397413c6bb51c9a2e62bfc213845b108e1f748e251c7884e32b2459d167116547166568afea3872d5c07f8b06a3830b5420f51bf892a146a8dec4412335460e12091828e0b1c1407a51878e22461a8ddc2d3083d0e7e1008e15104e0e7c41d4fa783463e9a8dccab101fe2b3a8dbc453236b03dc70e4e3b9c762012770c11f1dc13c062dc85391e010486223822a8237048408d411d84120d447174117823a045a8d9c25d02e60e3a8d8cbb717e22d8486183d7235546be07f84472275425e8619096a35b347c8618d64a35709bc6b251a9a1be469e41087f8a34b2dbc89bc3d3180539068b98eff0ec62f346018a9f169a06447209136a3473b4c0068ed0a34301d4145519f82ce05e4012519d98060f5454f519b8fea116a8ccc1a51e8d465e70b845a9dab10c476a51959c2e08aa8c9c43f08822c6a454c8a900e238728c8ca99032e294a8c7c419081e0e2a08bc11700492fee53d8bfb03262cb28c6c3530e95462e1c5838d0092099a8c4c7c1109525864af89610c9d461e2289155059e048c7a38329077a0c9a182c42f02fa18141108305071d461627886d2a3070d44012439f861e0e7c11251818d7a0e4289fc773227d1d162f485148b2320442f7869d0e8a16443bb517f88a21dcc3b78fcca2fb36946ab82971ad13f3671e8fcd083d45ee220843d1659400e0229002a2e710fc8b95179843e117c0218ed0a2ef1fd422e517584de347268dcd1b1a4e0a8c14b8cb722be34728b9c43d175945c61a9841ea2df2f3407f8b4ca2db18e431a8776a2d744841c8513388da44ca8b4d0411d09459e45a86f6a2cb385c22b5017885e0dcc80b5163808e121a8b0c01d038538967128250a2bf01ac143515d8f4639228adc0c505b5455e378915588a61e828a9c17d0441451e387864ea27f1dbc3274f6d8c0a3db289ec2511c4a3e3a89dc60d045544e6220822aa26f03fc0c88224a263211422b512f8896107a7fac0451fe941ee218907aa25b065c3068228a2571bc418851298932146a891c3df08b9448620c8306a23b0dd41834701860e0b3c1a246fd8dfa1c04327501f81ee1462080c06102013a2e2238e8a8f63129c3d842a98552407a62ac68d18a9) (ReplayFast.packedGroup 6 0x1dd43b987911f5e081c2f582090bda06fc7018c349f5f38d48bf4ed9a41231324cbce491c8109e60038279068d0c8609380071c8210cc2c8834f089206647128edf1db20c840d4819f132e26549238025189a4702712c00704f232fe093834683330c5c0758cbf0416066218bc04500860e2213cce410b2211241a783950866001c0938e2524720f8c82692090e260c24626841f1f5e1cd43968e5d062e341c6828d0919f233bc34186c700ba09e437c4e25a46a39042c88449069e10cc003812701e24824626885524720f8c72e8cf91d1e10cc7128b6f19e20e041be878919ee454414b8d04a473001c720923524720cc490d4c738f521c122c8c0070b220d747208309246a46749048cfb07e60ae415782c505860a4467b8cf91a0a31cc65a52499d5a438a923cb8f01a22ba22c8ce41209a44343038205000e049c0778ed101861c442c85245883e0b547b94199a3820662921c42505c9310e6218390a4831094174523f8d961472836c43320da1e3a8a5c38d00920e2a0ccd14b033148f600a800d01dd32fe65f80eb0416107a76cc2591db148ee219875d0c061e3a918c03b1f5938969188a9e98e731cc32c802d1c4916c62d88a9ea33b467460c5239824e03c49048cfa9a37346c193522d887a115a914c49523e548960ca81911689483e323863f0eed473e34f8776a28f13c48004cc7a1360e8a0dac70b228d06be0da81af004916462c8851c997f106416a80eb0086473a65eccc7197e0a5c65e520b89e63dca826c007024e03c2062c0c52099482606a8b9e9a5f34bc89552078c0e081485792330d9203d2902c6d50f1147862a085eea3bb38d48ee4e419c82001c09391e0a257109422d4ed58eba3b52136c26d22554806338838aa3f7200c3f881e0a117146428d84f1211506668f28199071139060938007068632cc72051e5871219d41c64e4198320c84720518b88960f02897c34f225d41b61c58671231504c68368130a3c31ea41a151c9a34e0ba28d6c06f037939a60b5838c99af0d3c8fd4cd58cda199c39b4ccd99aa33341508cd6986f46b46608d65053a35fa003c007186e10bc52c4007800e0ca461b91c923c230dc3038205000e10bc2268e3d1c6a39a28f0cc3723c21df484851e1983248d48ce8c37215e1e8c22e884b0fb6081421790c9242e1b0c7658d771b020de406582ff08a613e48b781329cd30d3c2178e69089a46ea347c68f241d47261c090c8986f2bfc0038329186d45d622e8ec5908e31763ee8cac986f30642138c5d246a001c8e387dd108e3b147ff834f186d43be43587db0a0e04cc27790ee9d8b0f8c61b4c5d800e0ca462e4e69889a0d3c3ad9107227e480262ec007183231741e583e322e646d2728c7f508b1317660c8007066e30c457f875d0e9a48d40038255085e109c8e387f90fee1f743ed887b108e30dc1a78389029e2a7c61385fd01a614a48708133185a44148b74c37a33a45cc22b4a3f8a6624463068e68870f1c1c9164007824e0e1c51f89110daa1bac1808345000e210491a83f2947f10bc864838114b124461c383cb085e2444167923507e621042f3878f0f1a0e043ae837f0f4631741838e5108ba211c3ee81271d8a471c01d8ab9186e28fa728ca871ca22ba2488c387079610bc488878922ea30628e1c5fb240d24461c38127068a48d460c837f0eb60fcc1a783cb085e45d43c685e70be211346598efd1c7a46ec8c991c9122244fa8bac7a323c2117284bced3001a3b1a77cc60721920e043c74e5182ae302a68dcf610a3931b60d182308fa703dc0994387870e48d490d8c6d08a238bc68d82350fa5346e21790c906f229623e9c387246a486c63688410fa645ec8da4a598c0e1b0c180878e8fa70e1c11a8387246a486c636884117e2482c5438b35244a06446a180691ca10e1e2178127068a1bac1c392350fa6081c52c834f083e0bfc91482ed0716486c6c0909719f5296691a8127068a0f7c52c8b6122e61ea48ba4a59824e0d1491a83df0fa60e1c52c917322ea1cd468d8d7b19823be409782fb19f545d637590af236929665db920b17e2457c8d543df87be45d45b047d3a46a0e1c09383450dd610bc3e991e518da360452c834f083e0bfc91482ed19f60e2c84bc4ff18c635da52cc127246a0e1c3e991e5085e425c5af8a5923862c1c0c89204a12f48d484b9208a46f17ec213920782ae08421c3cb6f024e0d1491a8c1923ca104c375842f246e181c86490910f1e0e1c39a8ef91aa635fc90382971ac948de91a8c1923ca10ec8da520b96c22a1c9058bf0a44b049c5b08a8717e2489459a523586423062374c1a90dd148ce72180f50d2e471290dd1e5183148561c08220a36310bc1b9921a9a37142c8d8806908324854057825d007a346a918cc2702ae2bfa914c42f083e0bb41c45175a2ea300a8e8caff24524742917c79f0f3a1c1c89f522d8e1a441a915c42f0eb61bb43c4522981a614a471d522781a6083a912c08703220f5c6a191b11981032607080c88dc71b8c8c2864ea4471c4419352218956339290fc5130b3d48761a783bea4370bd420f4c37810e30da90cc50b00de387290bc42f02f203a410c5215807602ba117cee1045d484e2f2851ca4233a8435d920f8d221e82906c4950a29482e04383d719814826601812722ea2d346b2826f14da021c0c88cc11a86)) (q (ReplayFast.packedGroup 6 0x4b16220845aa587109c77b52c18ebe0e2a761c4131d854afe007800d02494af63b4911aa577186495cc8990fba4a565c990e315d9494e3ee90e2925f147c4974c5198a2320a8b1c66f22c53efe59c929516153776226876f24a5376668f8d7b025633ea6eac43f250132de65b8dd51a0204a46614dd5825604b465a4dd380da00fc0594cdb8ffe08a265bcd2319de04bc65b42eb8c160bac1144cd388824652667c34f1f7d33366698cdb199e0a5c1518ccc99b7334c152829b1999333e667829d1ba5334e6698cdb05260a7c6664cdb9bba0a5466d4cd39bb2375414c8cd2a56f05cc0b18ee0a56b10bc023804b22d54a1e9438a9d0b4a2a5a959c419081e0e42946d28d18294ac62d785b318394abe0d385bd0b354ab606a80d3157d4aae70a8e84a55321c430d52a7a22e28aa952c60f1ca54a8e20987a0a54329542d78b42a53f2d242d28b42a53b182c115529b8c16110494cc61b0ffe08aa94bcc0f0b5a301a94ac3d3165d4a4e54485af181d4a462238f4e844f182c113528f8d0e20621d2c44307494a362d28c0ea517088401285e3029943c6305844121e14a262f4851ca50f16ac2d78c24a50b18242be51618b56305200ac01522c14a0e7d78ead1c490e8e223820107454a0687187f5225549fe30182bf0f0e1e34741840b0e1a1e7a93ec44b1d3149ee08988d09f8f036c36d8fc6a153404485490aea4f3180c741878aa4ef385475e8c2c87473854418883b044a0c2c1d15275876a3972937c20524dd49ce0b88220a32308743b04bfba3222fea937c6072389474622291d086bf0d7c09390911c920d0a869c60521a530ce0178c32a44b181410f4c35a3ee30d432751ada4de46b28c8d2252321418e00e835520c50c861908b5f16b20f345b0520788a6081421c9206a4e303a40b68218a40f38f490343b787de36220a5c3b7029520be21e882e86bf0d7c148812724d549be00e8017024930d661a8021024949b628984e2a4d739241a2526988161e2a0a5c14b24cf1d1c1ad4591869611142c85251a192058492890fea4cb09145b04323833e0c8a931c3d918313dae302843501d23daa930c16121912bce0aa8af2a3570f3c8d5525f81961b0a13cc34b04f1191e32386eea4af108c1b85251a21a045a91ac301068547e6302900098db3b8463680248a47148c09b51d1900620d47d9516f859a10a43db4fb386960f448fc4ec5a19244340c34be9903e1edc1b182e486bf2dbc92b835e96970f348b24891886e107a1afc35f16dd20be1e6889084f310ac13c435f95fe20bc1af8337000e2d2c5918ba517ae2fa492880ff084e497a5a5cb4b06be0cdc417842b24c2464c0038fb284f309e47d74b4ba46a20bc1af8337085649848c98ec508b61e8c7438b4b22de4742762c42b1d8949865db8c17166a03fc069925f995a1f6465851f7803e006409251b5889a496c38387a0905f2bfc0038beb06be001c60c882f22e63ece62e91b4905f20bc0d2823101ee10ac7d991f6a4bb1b94376913ea467114c1038e3d24661e328fbc337186120be41791f7236948e63ed9238a4671b949195079888641e292dc64f227e1c343d052598eea3c723a4c7490a820d6a92bc32906bd317660c8c5d180549560a7836ea4a70d5c1e0525181a62b6a927c3d106dd474e21391d2a49b125427552098c0614e42dc91bda06a166a579c15915e53d561ed8e5120fd3b7e3a687888fa714a43e9427982ba09e2529c03b01d920a61aa83c286bf2e7c57f8b6f1eaa1e8c1af8829183245ec8de8a53108d31761e68bea94a710b462e435f90520d7c224827b085a3d543d180071832294c1f392091646110422d8845108e1c4470a87dd21d61734115822901ee063476f8326a4130d7c7aa87a304f620a460c8a5307ce11242168b4d0882116c42288471c2a1f7490490eb05961734115822901ee0634193879121ad294e224842d000e294c5918a730882116c4228e151efa3af43ba8be494a70344216882f08ba211c3ee90eb041a17340aa8a531c32110407b92090596488a922c7751ef9426e0c981e08f871f0c22e4f559c920d7a417cc1907b62a7a414c23506bd05160a8814488ab20bc106435f973e2f3457f924d248a001c3d48f5517d6111c07f80d1085a07fc166882924121bc44008847045617342ec879f21d611343f9835f08aa115c5f84f55859a001c5918b35232648244238f5511b6426a8f4c44d23d14936922924b8f5232ca414c2cd1052482606887dd2412174c8755247a36e0c4a922c12706850d7e214835ea47314a48db81329f8f42c48d38fc6a46b001c5f55209885a07fc3ee881f0f6e08341b0c36105c5470670b8e24a25b113482651139c4a2bda84dcb23079a2cb2826c7a30f4d3b7e20c8ede86470d5476f40c5864603121afc7f30ff220ec410840706be0b8a18ac3151f552246448911308ad3ebe21585fb02ba084276cc43d08b1390601e81809c4b111489649978fba08422c8c1970c1a0e9c84d822886430c845e883d917e10c861e783d317ad09e6417837084b3004400b80ae8333007c00980ec800f049c0038e41086616441a784490332081430392448333049c2c8819907c609e20ccce410b2211241a78433000e049c0cc83211c4a3b7c13d83c1132e41341c6838b04b6096474686031db23eba826c34f08661d5c3ad877d0efe) (ReplayFast.packedGroup 6 0xa7c61948df9d1e171a46ecd731b960c34695464983223372321c7df0c2d18ee6b28d6289eb34246af82e11b8512be02c8eae8037006c89944ab8f464302237c53302ae13d441e446d8a4e36ba235c5af095d006e994862513764cac00d43ad89f613e4683401b88de11b400d85ff261a10443c6401b80360eb42d186f1137612ac2354621888244aa255c46f08da42ba235c9a308d511be236801b075a168c37887a308de18846fb89bb08d711ac4b544a9879620e2235c61d11321f74871891708d64bea237c7a30b4611bc71a820519061eac4dd861d1146213c254899d0db6256a254c4a9127a1b6c49144a9888237e489588fe88db006c324863b0ddd11ae36d8916803737dc31289bb00360eb42d186f10c8618ec235846d066a0cac35d89a30a2e03dc09e934b095618744ba899080372374254801a91bb1c441d685a30de226ec48e89a30c3a228c427892d11be23742138973887e116a496c9bb0b46268c30e88990fba471c4dd85a31346187444c87dd112e209c4b9934d195a0fec18980f701fe24b29a6c3f719594c362ff8e34a5f7268c7e3d2fb0c3927060ab9226935310b47e349759146213c44b8827261a25d2234ce3b04550eb61d686430c7611ac23489a909ca138c16386ba9347268c3d289c0a69711ac23484e6a677109c22d4ea58bee4cea70bd2e91c2e314a2e7c5cf122137e62fb842718a914569818fae8043065c51f401b88d6006c23680211d4a1452513c525144d12ae23584691bf243a425593498972337a6fcc46b08d237ac6728df8a68f21bc44e53458b561ffc9744e7d9cfa11629a1c7a90f4d4d069298898a67f1ea446d4d3b82ba34ea99ec5f7117d24b6468892ca677185c441870a8fff1ffc30b5339888e4bf299bc15503c14ca6235846d26514c168469304a66b4044399878ea65f181c21c932f215d4cce21b86eb0f11420e21b9082a66310fc22b532f8dd63dca69dcd3b1a714c1637790aea1f7114c87d52e38152139a910c433071947be301856a9bef08143038e349bdb09541c74d6599960a546ba4ce7a3de3592670c5271d0112be0ab9304895317fc237c46d08de081c2f743ad875a12bc23584a90976366a257c46b08d20eb46c684af1b150eb61d6846919ce37b41638ce09bdb11ac6ce4ce788d6367425286430c761afc2348ce199c237bc2558dfa99c312c42538df2875b0eb423584691bda338467384a719d137b623584691bee12cc25f8dec9bef11ac2348def095a37da66ec60b088a4b8a1d6c3ad08d611a466e4ce5898a488266ecce519ba12bc66f4ce5897612a467243ad89860eb2996c0d320e9364e27e8d92a65711ac236852513824ca63818514875b11ac23484c9096e37aa1d4c3ad07514c9e31a863f0ddd4c960358f6e9b2b014c09684cb011d15ee02a857a96cb1c645b24d458cb21aaa2bdc02d03a20a7c04845798eba42122bbc5771a8a15ec6cf45778af215dc6a64d3b9b2a34cc2a38d3a9b2b152c2a48d949d3f050c74f4f1f96de30c43528c209d2700e423b4c7780d231da45ecf1f117a3a4a991c05f1f1131661ca857518b14c8602c802b03ae0242819c04920654c7e02a81d120954c7645686aea637195c2628f3a831f063c3d95319a04e3e1a5facbf5180d3c6e78d8eb8a62f011417d8ed182763b427bdcf7b1e754c56014812f011d412e262904aa627195c2558ee8a62319ac15e82fd04c931063418c40a61f32f4151829d1aa10e8e22084230696115c1d18844a61b10fc22d83fb06253156220860b1d0125261498c548ae701a401e85728ea318ac3a84837906e3ce24a3c94912960f344a35003857a400a8a2c02d22894c2e17d8ff8a0070bec8014eb98d1a3ae2984c3951e6935966a98d65052a3302129c03904a54c1e8cd8e08944f149c28f8a26a60b083c981c8830c2d4c060c8844505d54bfe7568228a5fb41fc7568ebca10b0d3c1f29084a5f71c7c3e0889ca5f309146ab52318e1a145252cc43714b1489e2fe9226991f0a8c6475021805a4082191c3e70645443e09f9230988b00d4622470b8856443a16bc70b05ad4bde0168d5688130a74204481380ca204a7d0c06f1f413f0e0378fc2a5eb3c6427385caa5d7109c97552e58b1a4b92676cce1097a33b2979ca690b562e72978c42d04254bbe21d841ea5db2c548718ab4a5d73944109500782c6401a948c0ff25214ba62208ebc9d3b110474e412181fe0482973c7290a354b9603b84a2a5c7336c30d52b5a56a1202371c64f05a61b8a970c4330f1d4b7e2798516a593104c205838aa3bf187473e845c9fa3181c3c74e6980e23f4208fc42f023e0e2c1c7824102fe477a08fc42f023e046411d825d1dc2460c73451538862454a7d8cd071a0213e467e4a29a59228a229ec53d1f6144be103912e9f0310b47c052dd8dd648ea96dd19f08bd286e213821293df27bc8788a1aa5b306342cf528b8862467c8c1928a9e43016479050078a82401a7e8d0c31fa220e296bcfbf08b94b566c68da79b4e13fc68051179cca11fc3da8673071d289688b92c914494b4e361910d1da130269698a830b563022969c5af0b4a2a1295ac04d25694b4621991070f1d150e1a88542a59f1b9c243454386a6150a4ebca0121c6275a966c0d315454b2e28f8a28a59316cc4ea52c7869e11341df4fb186a23ec2803c351200d)))) (q (q (q (ReplayFast.packedGroup 6 0x56448145618c1a064c8fd438588563d521b6c36d07a20f34477436d91d60f544bf433d848208ec1b6833d0e9a0e14219838a870b261419e836d26ce049c009823b003e03bc1c243c7889638f21c2ccf706ce33ea19ec36d067a4d9c1ca881b070a112c224812723ee102c14883c70ac2187c2b3880b094a1adc05682c706861c4c42c883709c5216611e8013004608ec6a88d6d1ace319498e48378e26159c2a281270026007c41b805d10b203bc682485984761a0c7c78e2311561aac6a292d0906f347c6928d271a421a0c4ab46b7847a08ec35b480b8ace049c405823d0026006400f80b1043a20da30fc12723ee102c1e385610c7a08f400980190c9a007c3b0861f090a202c058816f106f07940758cf519f233ec6818cfd00c2316c1638d049017049c11e80130476007c16483430e621cd465b90af01d5187e093823d0476187c35bc2c90d6e0d0a30fc01f024e004c01180ad030603bc3614561824e004c00f856101de004c01186c3030607bc65b43c7824e47dc00982410476007c1c490c901d633dc67d8cef19e20d94405438590360db419e829126ce049c31e823d002608fc32682410476007c1ca83c1077e249c0758cf719f2313467d8f8d0a8a0e142b0855d19e233f46798663111620244078e2310b23ce423b8cff094a3de21c2d367024e004c00f881b124e03ac626823f0c9a18f41ca833d06da090411e83c1077e107c7c68cfb19f208ec67b82911a060e14678836503b623cc0d6861f03fa0f1c41b8cfe870b15141c285671de233f40f280390cc632d426192bd1e750f861b28e9503b60f824abce4d18b5249e102823f048210e420f481b824e004c00f936701de342a405c92701fe25b21b6c1270026007c1ca9367067a0f8c1f380ef0d8608f467c823b19ee0a4431e8013004619340c08cf1006a23a44ab836d1016342c473876102ba0b141618d05196a1a0c02b8f8f102a206c72287cf26363f5c67e855d1a05255e11e8cf9047633dc14882c50586341465a86590d06015c89e480b847a33e411d8cf7052209241b6815502b2342c48582c50586341465a868300ae07640448f8f1a0620542ae880b19f923a64ab88e902aa23f219ed367024e08f400c823b067a33dc67c8953052e0a541a38d05196a3f843988fb0867b049c009801f01d610e40938013003e03ac10286450c7a1934120833d08923f32669ccd308b94d9e06586c312cf246406889668b230f342c853658dc21e7c20584150f1a17943694e7ba14639ea9b1c7710f3109e61e68278a6c3108c1ec84569c371d7470d5041a08208a29afc5fd01a64baa9aec5030bba15428cbc441232e0482182c75d060a48ea9adc5f50a4e31529acc1930b560baa9abc113046104d63ef8134a6ab042400d53538c1249729a8c7710eda193a9a7c5ab1e4d4d2e3058120a65703448e49100a65305dc6f64f95892a166a2a9c5a50a66185c7ca8552a24b15b48928568a61b063497dce151c0d47ee22091fb0451231e24a8516875f1c34383864e86070ebc8af42f585ea0c0c20f4767a05e1cec40488c70ecd4b6e051809b00494b4632886571f76355282fc65700ae0a7482f904aa56f02fc021801aa5173874205821e8273019c09c8886a2ef45dc8754fe58d2e1e34364818a9d2705541ed91770419202e01a8e451cc6202c7494f43806a1aac7a188ad02b23f922a4c6630a923a4a6fac1cb1be91da63318df50ed23a4a93fc6c90d32193a93ccdad1a5604b4664525d8be6186266dc60b19b6185a92dc7a505d5494627887070a310a2634d831d07520a22917cccf0eed387e0239163090e19cc3c7401b8036387a8efc01b25b51b8e00d86e2a3ab006c96851838036460a08fc01b023d46d600d928aa33f006c95b517f803649e28a7c01b233d451600d927ea283006c92e41af803606ba636c01b18d93e9e00d8fa6a27f006c92d5133803646d2884c01b24a106d600d81b4870f006c1c3508b8036422a37ec01b0df908be00d822ea20f006c8ea50a5803648ba08dc01b02353b8600d8ee0822f006c08b4fcd80363f32851c01b227d41c600d917e9edb006c7b64eb580363ad20d8c01b0361059600d8164a017006c8844ffd8036441a0bac01b02e93fee00d90a29f87006c8384fa180363e82782c01b1f853b0600d8ec09d07006c741418b8036062a327c01b0c9d009600d802483a301540e8808a9cab1a0c02b8659053e00b472a8f8f1e0a02441e8900b20b93c1632c8f049cab1a0c32c829f1ca93b461808ed08813015c2048d149f77010426984828ea319543a88f909d5304b47544f0780923ff2757c075045a0ee47274e35854e3fea715d14f04e51ec634680650a521ec46a24df780c6123a6fac02d00aa02426f7c14703ca00f46324ddd909e35961e68ed89abf0ca419580b29a2b015c8a24d1386364502620c30d00ba3102688c13f1e59320e8b788469867110421385f71817466c1094b5b87b6385a107c157041d2a1e2968e8094b7091417349bb8036038c71549a394b62d6c1ed8b628b4f30242d3499d80223c1a4c8c01b1bba06d24bac9751322344c27c8d10932313f427f8dee92eb37f468a84fb1be9169e6058c110b4e2a1a4b5cac50db62bf24adc3d908b924f60b790a490db21ec436492d8a5a477a491c52d0c3924767dd8898922f108c1ed845891ff) (ReplayFast.packedGroup 6 0x195c16182bb0562361c6b08d7312de1ef482d8d4d1a7a37bc4564d2789f623fc6868d25a56e34f2690c06f00e615da68ec1d903a634f495b8d4c9a3310e47e84d0b8cce19943c3467f80aa074c78a867e9a1300bc7bd4d03802200340e14cff82860e740e6819a99eb00fc8094cf38e16220c9a74cf1884e3a22677c427108a211c70a87dd1c0e073c1084ce5854a41424b7c06112dd2d6e2dc8e1a8bf7108c5ad420f8bf6083a64bc20723f931de152931e98af12f46724c3d835a49625f4c60b1d152d2e3d49364937b00f463b4579886615e215ac2b5264926de258932284a7198c129498b88522fa24c1c20723b90fe61fc8c9692f30824831496f853630f24b3c43f1a5d257e73592b4886310c48ef46e38dfa1b8a2a1c41b0a8520be211882e92af113489f494f888a3eca49cc437246524d622690a4925f4d443ce492b8a164d5446849299cfa186247ec451083d089e0c6822691d318042dd48e7847a35d411d8d63061a34b419c833b027a04ec6658d0f1b5e0a5402b8e0b1286370417087311b8d13d63128766876708ec27a896312860b1c1d948e3847a35d43ca8d70903708ec47483ef239906f600c8023092a48342f485a11e0616f40de47fb884a109c47e45bf8c0e1e3c31e864d0b7d1ade94089548b7f3be48c883ee8957267c4de87a5095626da210c441169638921cdc0eb0c9618f498240eb81d6238a0ccc3cd0696495a075c19901d610e43038127003e3dcc185c7a92121066607589270b7e0664185839b21210c2e07584390c0e049c00f8f728333255c075c199046a06648ae8919133e066418580eb0bee109c0698c33042624e43ee852d108e226422d861b11ce182492289348733109c220860b1bf2116c095919483330c2c0758399033224244cd852d01a6262a0ccc127073247dc18580eb08421e940cc86b71226034c677442187320c2c07587fb087e0c2c1cc85bf01d61fec21091d311ed108609391f7047e090430580ff232e315c6968421083e0e6c1a147fb920225e449789248733206c0758127086e0d0a185c5bf136d03ae2df81270026007c185832d01d60e644b3833c8733049c009801f01d608ec48680071306257c0688cf7066209144a74397879a11d2185d24b06150cf62938d008617049c0cc8cf112ce049c0cc8cf1067a47dc2df823d19f233bc6258c4f061603fc4bb8971120225544b7860b238e239c23a839925fd0c2e495892511ee248449491c711ce109c1858475072e1fea678c23f047610dc3758306990f08f411d8cf719f233bc6828d09061a0a5c4a24c6998d2315c1868c86997b034c48f4c5b884e4c1a4c6c5e90a1a16624c5c971123e24aa35bc6b7127125ee21c8607266924fe3ee88991fb123ce2158cac8f5b090411d8f648b7f049c00f85ff0b7e10e447987ad1ee523ce2df892708a232f44c588f30046262c00c85bf124e11340de899f11de1eac857812723ee316c21c85ff131a24fc4bd819101fe34641f792352429316e2df812718b532f64ab85be98b729641a1498b8b7e10e42ff898b024e007c52c8f72989b0e041f7498b8c7a19348659190930b035486f47b181fe188e2948e0d238d16fe2df90c10f46262c77786230866246406987b1133614a468046238f46188a3d8c23f0482034c8e98c4d25dd188e48c88f3133e261406985c3884e3a4a2dfc98b1dde17fc2dd89190c8a18f400980190c46034c2df85c3090a1ae4251823d047633e467b8cfd1a0a33fc6808297097a1ec24d6c3ef1a61262e093819892af114c493494781ee38821cdc1ef0f2a0e6a497c52d1bf12416211935a87371e8c00c801f08a21e4c2268125127e26dc471860b0a4e0e6c4b8899b2696385444b8fd8873737e41cd89010d86032c497439b9bf2182c11e88dd01fe247c6698d1d01960e6c3618904925f238c4bd891fa69603fc71d41ef8c8a102c3d1863d047a08fc11d833503de0c1c073813f0f56114c3b386bb10151d9e4a58951123e23ec4b6894e8767370c6d487191b7907be4ab830107660cd43ca908d0efa3e7c31e851b02823eec7e587a30026006411d8793089a18940f780b507e6135c964898a83df191431e86bb1f7608f400c823b0152128c2ba89812592262c2d181e903de25fc4a387671a9635c46e483691b051d9e322863d0d7608f411d867d125e355c6d68dab1ad2351c6bd917d19e60e843b34947847a08ec6b68d7f1ab60a4c4a3492f9e3e1c5c2fa892f13364b0c489498b8026008c2b489ad0312246469d89849303079c0f9859c92ff33c469b84fb1a6525f621385fd042125b62928df892af112c18083b3066a1e54485c2310c8a006401181410a36242c0e180a90945242e0098019034e125405a43b3866a102c09e813b047e08ec183908d01ee044c48c87a3121617dc1d9894b12a2247c292929a8767191411e823b0765242e322823d04761eac4a783b38766202a481ce15253923c690f915491df23cc1ea898c91db19143268eff219e1e9a40dc207103523ae2138e51246d239e220843d125120de068820c9037114c71e461f8c3e20dc478461f8c3e206c4c0421b8c0e086a1b6c36d12fa262c1ed88ec91c30a4442cc6450c7a1aea41bc8eb02ba239a40dc155121506fe11e8019004609040df918b0385202e9878cbd1ada0a546ad46b791c203fc4bc461f82ae)) (q (ReplayFast.packedGroup 6 0x14be03b8dbf03fa3324151865906ca367c1f08d8709a234f46db84cd00563e4c03c82af1a9a235c80c80551b960c6c6d69279207d1346341867d1ae6372c03c84b7855e235a1f0c3651b3e01dc6df8db703fa33242668d3d054a12dc6b08e551fd20f846b9867d072a372c18e8e46896f01dc6df8db703fa332415283651b3e133469e8c8b1c6a35cc3418fd70f9e22bc7c88f230d5e373c204cdc51b5a1c6c3be8dd086cb34f46db81fd199201dc6df84cd00b20d946c382a506fb3afc990436580ee36fc3408d3d1b6e07f466481d9099a00ac64583651ac201348228dcf0caa152c4608ff3053a35346b9807505510d960ec8c8e83fb36dc0fe8d610812367c03b8dbf0d020d9432c8d3d06fa12dc6c384d110ca22bc35686a7052e35cc358850f9b96137e38b8dac89a301dc6df8681008215946a68fef027a36b44db8d2a896f0a847f4437d85220b0c1be44099b6e07f46b0836500ee36fc69e840905220ac41618d731fd6361a204cdb703fa358403b8dbf00820d9426984091b0e0a845b3440980da02cc09e80b516ce0a5c6b986b111963f2c4c0437d9fd2361a1b2c0771b7e080e2638dac83fb32546e2867705763fd41be41398aba410a080c4cb1b59022e0e18d6080ef04e4334807709b6022c6648c611129022e69e813900ee36b4695808b02023dd4812412da02a372a080c6692045022e096802b00a60a4416282bd0566361c6b08d7304060d9404587c90202398c6a682511e1618a46cf807b89663aa203bc13900ee3324630866909be225203bcdb7027234ac69e807d00a600ac0ec8077012a0a4416282bd1b0e07f46b083651b5a49e4264808d00f61f246cf8e6309a209444e6865d1b52050204acd2b00a601f46d69279099202343e5887500f6367c7a087130e6a14bc3098dd080f7014c04687c71d363aec80a8d731e5e372a03bcd3d1b6e076401581391a56014c03e807b1a9a01dc03a8d9f1ae612dc93c809480f734f46db81d9005604e4695805300fa06340fb807b05220b141598d871ae6040493c808a80f701f46db82151ac20c7c6b9807b052a13446bf8a56863f34ac029807d00f2367c2bb9279096e3d9a10ac00d00fa36dc69590031a1a04a480d859f0aee05044e841399a7a04e4037806700e601c46a68cc91b3e35cc0e5802b063e35842878db71a4212dc10a8ea71d7104e609c8d61081236dc287c4db1cc9102664581391ac2070c6cf90371ae634f47af8cc90056076425b9027042b400c6868057011a04bc6d641c3809a406a09ccd3d027239e46b941398272332414a84091b3e134446485130aea372c6d68687038604ec68684fd1b8a40ac1628d87042a20642648d511a99102601a8dad078f1a3409c8cc9052a070c2599060863f04e46648295005a19a4006806f00e635346cf84911b6e136c79b8f29090a34f46e785450396050c7f141c3817e36fc09c8cc9052a070c1628d87063e129425984c91b3e36dc46485131e6e16342ba8dcb1a7a4a3c6a6431f817e36fc09c8cc903860b146c38203052a00b402b80910f921f1c731902f1b9e0f1c69e8e2709a20c7a1e3c0bf1b7e070c1628d87027233240168057052a080c04887c70f92398c1b282510cba37143988f3f063f3edc6cf421582723324016829500ae080c04887c91cc640bc6e787c71d3619a464585751d72367c268850f0aae11fa101c1dd03ae36dc79b8d3c838702fc6df8139199219a4101831f09a2136c6cf84091a7a012c0e185990a72121a0e1c0bf1b7e04e46648295005a0c7c2688d9f09b636dc2488d4d0406102469e814700ae322c31387c7262a024468681c91a3a085476e83c70385189e05f8dbf0272332418f84d11b3e080c7db4409817e36fc09c8cc9052a36dc02b9318863f02fc6df813919920a54101866913f604bc7a98d0c840719a425984c91b3e408c6db413980ce04f41638fe0817f0c7c6868047017e04ec1018dc50e32102466480670c4e129426380b31b6e0b0c7518e97027238846c3462780ce04ec02382970d06196435588ad1156398c7118fb71b3e134c05980b10586361c74a900f1b91102618f8d0d027602fc1018dc50e32011c14b802d099644444568e632072020218fc0f71912323418f8cc900ae132c0978e0b08110c7e14b86830cb2019c09e80411c1a367c032848f0962372c18f8e3b09ba36dc31388a11b0e25247f48d4d1a7a051c40946279b6e0a5c6cf80650cb2123c6e584b1015a386c6c381e71f7a167c2bb8dd10c4e184c5b54e3b808202cc05882c31b0e386c6db8ea31d2e221c710cdcf1a9a0da469e4e1b852e1a0c4a48fe91b91383602084d309fa3c5c6e24dc99a7a07946a64dbd8a2634aa6d4ce311b8935fe2648dac9ae312fc6d64d6d9b2e356e2538dac98b312c46d648158d1a01946f7881510be3e3c62c8eb89aa316346db45479b0e0a846b08c951b8a151c26e88519b2e13e46d645478542358464a8dc50562073c985837d9b5a13f468641cf9b6e1a8c6cb885109c502e63408291052e0a6c6b08d87007e325405c8fef1b8a373c6a685471fe2073c69e84ff06fa343417d8fec90a312946d688511ae60a5c6b08c951a7713e46e2485180da195c14886b12032372c18487170cfa13ec3538d0d115a22ac7718e45116a214437c8d3d0d8e07b46e28d870d7a34ce1508d609a5f) (ReplayFast.packedGroup 6 0x34348b18dc4800708f401a84a50056322c2678db71b5a02c46e5867d0e2e38d46b082a3005a351445787cf1b2a34ac18d9019055e361c0ee857b0006353495b8d0c816302c414888d6816302c425b8d86816300d42678db70056322c0ee8e35063a3584723802d072a41a403acc631b9d00d6015804b1c4e373c01a8075016233247328d61005a40bc73188ad016e42746e281010d5e04b638c8dac816f39946b080750056389c6e7803501623324016902f1cc622b440688c506ce15142af8751099a36da058c0b10056012c03580b71ac219dc82182ab04d205dc05a40b7816e36dc0588075006a00ac7138dcf06ce04b42a28139101a398c46288ad04061d4209cc02b1c4e373c8178033221e3432096c7b5005502de81d802a816300ac81d8db7040601d4351802b1c4e35cc3418dcf006a19540258f9112de2d9c45688af1a9a398c3e780b7199201a40f280b1057604fc6b08d0d006640ba05bc3cb00562d9c6db807d03ba0b240018a8f208634340bb82fb1dc901d60158d8700ea358403bc2b9009901d66c380771ae60abc03a40779b0e02dc03a80350056389c6e786551912323434182c3199200b402b80771b6e417413b88ad115622bc7318e230f9e0204128827501220d8c1b58443059a074c419407780ea0b0c05b802b0096157c84e80771b8902de03a82c306c901d603a8cc9020200d45b340779992015c341802d006a00ac7138dcf0caa36b405f871924f23b5a03ac237006a00ac02582b5200a3dbc0f68d731a9a0144033806d016e34ac6cf8463027e36b468684b1136e02f40198a5710be063c799403580560a4401a8d87009a3584151829719920ad46b9404d8cee40ca01ac2910056012c15282a1053633246b08d7319ea19dc821817704d100ae03b8dbf03fa00ac6c38075006a0a4415282a1053633246b08d7300823a8c67a86772086099c134806b05f2357c842915e806b00d46cf8075009a3534031812d0056361c03b8dbf1a7a04e46e78ce506d233246b986b11b96123c6d6413980ea00d46cf802b1b0e07f403b8dbf1a7a3a8c2ae8cc9208612e4990914d1ac101d601a8d9f0056361c0fe80771b7e34f425284dd19920a9402c837c809b00ac6c380771b7e04b403a8d33009904b60fe80771b7e196432a8d610272373a026c0351b3e00ac6c381fd00ee36fc69e80751ac23a5440787cf009a373c7518cc909724c82026c02b1b0e01dc6df8d3d00ea358474a8e63115a00d46cf804d18b23e4203ac0351b3e00ac6c381fd00ee36fc69e8ce519920aec46a4035809a00ac6c381fd00ee36fc69e8c8b099e00d46b08e35208635cc2ae855b0aaa0a6c6e7865506d235349728699206a372c46e8d2b00ba36b413a8717116100d60fe84cf009a00ac6c380771b7e34f401a86591d2a0a8473188ad00ea33247518dcf0d5204b46a68369039a35cc83486a105624c22096d2e50d32143a03ac02b1b0e01dc6df80751ae60f8472a40758056361c69e80771b7e3a5440787cf03fa411c6a681010af501360158d8703fa01dc6df8d3d19161a04341867d1b3e35cc6e584cf1c6a411c46586b1063a35846a685751992391c74a80550396050c1ca8856805701dc6df802b00631a042688d9e805707f403b8dbf1a7a322c0188d73055e093c664822d005635840268677203a38d41548ff504ce367c03880751a1a0bb425c8d2b1a9a0a2409481cb025908b60fe80311ae60abc1278cc900ee36fc32c82a30812235c6e58485045a133c6cf8dad00b2123a242c0771b7e07f4157824f06c908b60188d73055e07f41278cc90812235c6e580771b7e0a8c1168d0d1c62371436387150cb234f401a8237129a35144568e63114a311412887391b9e0d743399148881301dc6df82a31a7a00d403880791a56367c03d8dac849f010426e81f3202508b60188d73055e07f469e822d1b9e3a8c66483e1049e37d47c58d4d1a56345c689422d806235cc15781fd00ee36fc69e8c4510121f9c2048485199201041164485894a0abc25c8d9f1f263d844658ca31a99102669e8c451cc622b403b8fdf1b7d00c603b8dbf1a7a08e40188d61052e14bc2a58cc900ae12140238d0d0812189c6e74409890a011c68682390062358403b8dbf052e14bc2a58cc900ae155c127c0771b7e19643e487cf1cc622bc12784090d55189e622880f0f9e155e98a8dac890b08e40188d6100ee36fc14b852f0a96332432c8d3d090a373c7338c44890b01dc6df82971a7a00d40fe86730aba12142678dad1b3e02fc03d8d2a8a9734f401a81fd0082137475182c31f3607cc46a80b51a2225346e78d2b1a9a01446868c45017a3a7a297c1fd00ee36fc1f08cc900820b0c11643e180ee04046df403183fa01dc6df804d057200c4116836582023322116c4a503e602d40368dad0962367a018c1fd00ee36fc018829d199213747324031809a19dc15c8267191609a480b90b91b8a3fd468690451b9e07f403b8dbf1a7a00c466484dd1e5a0ce45b28dac8063195402b80310d5a09dc45588af072a388c3e782750122023c7c583090392072c0938d2b1a9a08b48d641fd80ee36fc69e8c8b1b6e07f466484cd06ca367c1f08d8709a214bc6b0804d208a38d46e78d730caa0a747bf452f80ee36fc1b28d9f07c2361c2688db703fa33242668d3d0cb20a8c2978f7f1ae5))) (q (q (ReplayFast.packedGroup 6 0x46cb8039000636fc14b8c8b1cc6020416e807500e2371499384a31b5a13ec686803b027e03bc07880b30186432410b8d2f207a36da03ac0011b2e022c38980031b7e0a5c34180011b2e195c3938dcb1b5a13ec6208d0d1e1e34aa034c0011fb6365a032c0011b2e000c6df82971fb901360008d97000636fc14b804d10ca22bc989404d800636fc0328f88800701a4664807b1a7a000c0f680790002365c6d684f91b8a13ec686813f1df5000e03d8d3d009a358403a80691992000c6b980011b2e361c149808d1b6e020c26c8d9f129220546a64083809a35840018d731b0e0a4c03d8d3d00ea01e40348cc90ae6020a046c04d1ac2000c6b98d87052601a4664807b1a7a00f403a807909c23c44041cb5d1a9901ee0018d73009a358403a807900d233240008d970106361c149888b0f7a20246db8e9b09c201ec03b4083800635cc0268d6100ea01a466480011b2e020c6db854910a63a6c04684d900ed02360008d9700f21b04398808b9a7636b2041c07900d233240008d9709c234443608dad0e620eb203ac0790002365c03a8db7097636b203cc069058e332203ac4a500ea358433580792012367a03cc0011ad901d603c8d87094a00046cb807500f700046cb8039000635cc1498069199201b43498f0b1ee23c346a68d3d1b9e07340a1854d1fc501e62528069199200046cb8d11006901d66ad8d9e80d300046cb8d7100d23714038c00110a101a603880691b0e000c6b980570002365c017807505220a546b082c10e624c4417e8d3d06fe07646e7810710b61f4465f808c80eb01c40348d87000635cc02b80011b2e01d46b082c11a7a38ac32f8dcf06fe4c4203acdad00e2000c6b980570002365c3318e2b1a7a13ec686830100e901c60348d87000635cc0008d97005e36dc0268d61052a0b146d684fb1a1a01c46e58eb31a5604ec03c90231b3e270c27c83091b8a1cc4180834080f300046cb86651a7501c60348d871b5a0b140008d970e4a34ea034c0691ac201360008d97009a36b2034c0031ae60a6402b80011b2e01a447f8d3d00e21f247318c3b05ba01d46d640779d76367a03ac0011b2e000c6b9802f09f613e46868dc500863da47688dcb1d6634aa038c0031ae6015c0008d9700d223fc69e8299079600bc03e911b0af602440478db71a9a07240a38f0b1b3e36b493c8d27002606fc632857510be3ae2034c0011ae2365a026d00309f6343201acd0d005713ec6d640039b5a00046cb84f911263712000c0031b7e00047af8cc88007000c6cf8001199200ac01a84a5009a3584038807510c21f5403b8d2b00be01ec03481e5137a3b8c0938d0d017a0414111906b1c9e15d41ca80791ae60a5c78d40798006367c3408035094a01dc6958001199201c4015807b137a049c6d68069009a35840f28ee31a1a02f47ae830900be1964358830300f101ee0008cc9000601dc03d8ff71ae501ee0018001199200d426e8db70aee353403a8865115e219c40e8071009a35842528d9f00560a5c42e8f1b113e361c1ca8dcf03da0e041f840799b96151c2474077809a35840018d9f0002332401a8dad00e21964015804b00ce02fc09e8d73015e26f435881ed1a9a372c2a38df680eb01c40008cc9006a36b426e8db7094a000c6cf8681005615944db8d4d1a5604f44de4071809a35840008cc91b5a000c6cf807111563a6c4db8d2b017e0ac46b94071852201346b08659006a12940018ee91b3d01360158075006a12940018d9f0d02000466484dd1b6e01346a6856510ca22bc6d6889f1f460a4425a8dc4809b19dc0008cc9006a12940018d9f0d0200ac0258c8b028e01a40f28e6d017601346b982ab015e099c1348383024e3b041ba841f07723abc8af8d2b06123d72026c001199200d4015814703ca01c46e7865500d212940018d9f10260a4414d804d1b0d01c62b38e5e800700046648c6109a600d46df4001800236fc0018d6100e2070c6cf40718056000c6b08c8b009601c46a6823b00ee34ac00d80c70ab2413a03bc0031ac200046df8c8b0056012c0388d4d055a35cc34682c11b0e0a648018d0d1b5a00a403d4071805600046df8f371b6e000c6b082c11b0e077403e8c8b031a07ec03b8d9f117235cc7838071042901de0008dbf0116000e016802b000236fc79b8db70096406c6cf8dad000635cc14a84910d1a353403d8d2b00de0f1a001c02b000236fc79b8db70096406c6cf8c631b9e000c6c3802d056e020c6a681d31cf20c7c04a40038cc200b48108367053e415a000c0011ae6000c01a86a300fa00ac6d684eb00ee157c8278d6080ef00046b980031b3e1a04151802d00f634ac03880b0800300043e788af053a00d4252802b18c6373c32a905c800300d4252807d0002358468a8dad017e49e2000c00100ee00aa000c29d0d0600d4252802b1b0e39546b0823b016e01e468682fb21ba373c32a8f9112de22ac6a68e9b256e129403e92791d7600046cf81dd099e36da05bc683006a129401587cf115e3e4403a407980ae12942ab400380f2000a058c02b0096322c05882a50546361c1548d608163000c6cf8681047a00d4252802b191602c46e5869b063a235c1538d61005a36b403d8d2b016e049c0978d0d256e08cc1478ed2816f00b488f40b18006367c03e80350d4613ac02c802b0abe36b42478c9f0ca6) (ReplayFast.packedGroup 6 0x1bbc0798dc71a1e13f46d7401980a600ac07580230f56013400c813b02261b0c0328068803303ac015805300460064009801f006203cc0a040658bea01ac3fd807700ca149462a8921250223da032c9132502258a018c9270f2619143ca8439040a00c4075927b0056014c0328d190046013419f8019047a004c11d8ecb0b7e0b2428d903109aa01d40fd807b11de267a03dcd8100f335dc27c8d7a809b0454026406b933624244ac89a912e1008e01180ea80cb03ac325863d00c90066029802b01d6192c31e801900cb1bbc011d08d03de0cd474c84f4803303ac09f813d00323f248a18c50803303ac015823f04820194075813f027a18f400980230d8601e471e87951f3e3f2c28d8fbb00320b0c053807b0f5a48ec0c1401981d604f4029802b00d600643b3407b81d604fc3618645047a004c01180ab0586029c0c0897f0c3e15ac7cc92e5078a0db440d407981d604fc361813d00a600ac31e823d0026008c120840b08661e143c0807900f602ac16180a709060604040879107820db440d8d308103004c01181811f9615c430f897e80f7254436d894280f303ac029813f027a00ac093823d1a0e35bc69480bd102e0ecc075813d047a09040268791067e0b0c05383c106da3602036d2d5075a364a00cc51b1f3e1914009801911b2135c05a85bb094501960f7889080a703ac036813d00a60a440158859009a019419f823d047e090411d91591121019603280ea80eb006401181bd038d01b6015823d04762384405406b81d608d474c806583de0cfa02ac14101d5014e148802b047a08ec42c8d631b820a5c6ba402b81d608f411d80650056014c09f863a80a71b0c00f80eb0672004c079805500a6246202ac02b1a1d014e07583390666014c06d895480a700ac03280eb047a08ec6ba8d6311ce0a5c6e6872b1b8100ae029806500aa03ac19c833b066608f411d872d0e661cd47cf806b027e321c8be806d00e201d403b802b0d6d01de21f8441124901d60758333120200ae27e802a80e3256406d890880db087c205892680d71cd4032823d0476202a034c64b0c8a18f4326899512c225dc6ea890c80a703ac93e8e9900ca015419d823b00a604fc48586f10e5a1cac4718d63052e3702032c0eb00bb0cec4a9405581d60cec4a980eb027a014e11e823b0c761cd4405404d847a08fc2289222806b017413b4031889a38f2017c42f199d00ae11e823b1aba35bc6948297061a36ec3958dc280171de43b5400380b602f40054001800636fc0008d97005612f46d6402b8002365c0018dbf0cae00d40268cc9005e36b40188d8700561f243e78e63118622bc27c84fb187e37146868dd10efa373c8178f911ac218ac3a7835d192100ae0188d8700060004026802b09ce36b46cb8cc9005e00d46df86571b2a31dc6958d4d00aa015c6b9823d0d420c6c8d08053054e372c6b0867d0e2e13ec3558d0d115a4adc7318e951a790156001802b0002013427384ed199200c46c38d971b7e31dc6a6858d005e00d46d68d951a56024498a81c903ae34340df8d248063000c0158001009a139c6d68d97199200bc01a803100aa019445787cf09f213ec0478dc51a1a14a403d927880cb000c00080311b2e00d47da8dbe80a7014c6de404d8002365c0458dad192a35840268dcb0d6235cc03280031b7e1a0c0008d97007200d401580691b9e22f46db84d700ed01a639386c90cda00046cb84fb1a1a0c04377404d8002365c64a8d61007200d401580031b7e195c33e804d0d5622b44558e451cc63a6c45a8c3b05ba36b427d8d0d007604fc787923d01de34ac00f8f491882367c6b984d70d420ac479a8fe71b6e0a2c22488bd1e4a0c246e78d3d0df219b40f68def0d8a193c3a183c2809b000c26f8dbe806b01c46e2804d006a3322026c04d1ae60a440018dbf19160a941518d8700da358201ac0711b8a01346b9802b000636fc0008d9700d601a46b082a11b0e00d40e7406980e232546e2404d800636fc14e829700ea332201ac1f3114e00d2015c04d199200ac0348dac80db19c417e90b904ca003c006837b06e60a3472e863f05b60ea414340698002365c27d8d0d00d234ea015c0011b2e000c6df865700da01e46cf802b09a21ab2015c0791b3e01b40008d97009a332401780031b7e22bc3e7802b1a1a36b427c8d951b8a34ac2898dcb0cfa1c5c03dc0011b2e000c6df865700aa4c5c768904b1ac2010c7a18d3c805700040158d9680f300046cb804d1992000c7908dbe80db013466480031b7e00046cb807900da3c846cf40799b5a000c6df87cf115e1abc2928625184101b66d68d870002365c0268cc9005e000c6df86571b2a31dc6958d4d0a26372c33e86ad09f622b46868e4500da36dc139911b1a7a35cc11e92b680db013466480031b7e00046cb858d25ca232c3228d73256e417c0eb8d3c80d3000c6df829105461af46b0405580ae01546b98f931a9900c600180311b7d01360268d730002365c8878034809b00046cb804d1ac232546e2806909fe3432034c04d1ac2000c6df80690536361c14880011b2e01b4688813f1b3e02e46db406980d237140268075992a3582034c04d1ac200046cb84ff1a1a01a46cf82bb00db04fc6e940698002365c0018dbf0d06195c7dc8003025a36fa026c0031b7e0a5c02688ad00d101360268d9f00da)) (q (ReplayFast.packedGroup 6 0x454c7188570853f458c68c407380e60b1a047c775060647a2039c91b00e626841a089af0556250404789bf04671ea485786e10dce0a7a047c4410c1617cc23084670f4a496c119808f24ba226443c8551061a073447a434192360d0415589408683181c10285390bde0c7c4d083411e0223d41b1898f0eea47a41b2818d06050d9622085f505d50d8e2fa930086832684220860b063e1d743aa8759130e108c0e591e9131e0f348208191215a23d218fc2f30f5242bc80886e100d20c6e37f9362861b42b418643038a1a168215ac6070a721d740be85b70ad901ce03989b2855b49ec47242a588a61dd466b429d88ce1194100860b1fa90a6e3d2892280e7246c03982c681c71ea477f407380e6038c47285272192053c0b886c301960a944d740e380e642b403980e3051e0a6c156829d055624ca14ed0c90d86087c04b814f0196118423384650aa221f4437829d054a1424292851f0daa24ec4988111215e126497384e6853b432436180dd221a0a62086c1090461038e08685f50c1a038c846820108c22574864828f029e31d414e40e3821a18340718869112e0ad2071c60d0402119c232883d01c60c0a186c28f18e90c0e230846318ea31e463f8c4f209e133c6338e6b05c23212071c46108c6038c63a8c7918fe133c240410d8c1a0804312846108ce11944d590c9051e17e40a7855110ee31d441e4109821a042401242a188ce118c15042f393421e944df429d88c2119c23285f3053901ce03988f484cb043487c423388ce11941008fd480e708cc0c9807311f20654483844b1165023e23384650c320c0c44b83ff07fa20f2039c233032609944d78941032a06344c78fa508724324047807305e50c0e23384651252100c2028fd485e711842318d8b0abe3672119c2f3058e08cc48d42f987f20e9a119c609221a1e8c808843908c23b2c63a8c71046618446c642f3858e182423184670afe1efc44d82b78bea1862147c4390c0e387c10d804b18c6121c3378d1884cb0994312846708c60a3c48788f90c120bcc3d182b685e7189448785f30c12099447c846708c6390c3b192850f7e226c30b852524962452163c62513710b0622c89a0856f497444b887f0afe0634795428f88c2119c3038439055a18242f9828f10fa21e44378899056b18643d190af0daa1184232925f0a110ab6312893705573cac36190c903b22342132c46708ca0804306819304ca22143df8807045210142fc883e854b1184233846505490aa63d58e48854b17e4151c50310da1542119c46708c608ca150c1971c4a392c2bf429f838e3bfa14ed00d0aa10a6e2fc89ae85330584096429581b641d48714293884e0f6c7c2907e851f42ac22f428d937e14a413a428b869e0f9485f4289892a166c3a291f30a7e1504394926d018e11f405842778bc6166a119c233110215fa13ac46108ca471c2fe932c84e7329c33484ea84d3080423384650bc2201c114426781520502132c46708c6064c2bf42518cc6130c684424f87620c743d0424185e603ba11fd23b0eba460211ec7a51bf108ee1a79220846f220c479423388ca119c3f0422f845e0f441ea8bda845f29dc1e68a88845b307c2d68c2480a701b4029421f82c206fa10bc21719b20a546eb421785260a646684181804a06040c380e12449085621a821e8407104c71f41598406056451d815d151505660aa815915dd080e56b8a7102ae2f720fec6c9247d07be33686cb00b9004e009892e83bb004c49541d980264ada0ebc0131cf5074e00992da839f004c93f41cb80260eba0e3c01326a1070e0098fe4837f004c4dd41bd8026264200dc013003506d600984308363004c37141af802647520c7c0132369062e009919e82eb004c8bf41658026453a09fc01324dd04f600991448273004c8a0412f802606ba096c01318d9046e0098fa6822f004c4ab4107802644ca082c0132211040600981b481e7004c1c340eb8026422a063c0130df902fe009822e817b004c88340b98026260a05bc013126902d6009811a8163004c77040af8026045a055c0132145025600991c4811f004c7b6408d802606c2045c01302c9020e009900a8103004c7fe407b802605d203bc0131ff501d60098fc280e3004c7d0406b80263c12034c0131d050196009818a80bb004c32740258026009202acf450f1501363008eec80631cec3a940238e6a1cc4857401988461082009c031009a008c00c87a301d618f400987310e4e4b3c24186030f4e102c3c588ed0aba125428d813d09d501360758031067600643d1804c804700643d18023006203ac19d804c80a70eb467e404d8c8a18f438187a70e6e102c3c68ecd11da125435f402b87b211d2011c0eb00460ce4018402381d6192c31e802300ba1bba011c0eb004604fc11e823b005600c6255801880471b54075864b0c7a008c09e86ef22a20ccc19d87270d8600c411e823b190e45f427d823d047635546b382971b21008e36a80eb0c9618f402a811500461bbc19d86c30063250c4a288fb003e252a015c7311015008e325823d04764544405401f81b646a487140198032014c01580eb0046430493d839b01d6007c19a8766803f0e6c11d8d630c96191431e80130c9a007c37780f31b8e1e3468785f10bfe01c417084fd12c21fec62a892080470064015839b0c9618f4009801f086e) (ReplayFast.packedGroup 6 0x2104182832907e50d2637686e500b900be516848f005e0d2454c8c1106be2f140038b4517ca2bdc1ce87a307c203fc14985cd19a50d2651684a309561e941a444ab945a128c25584b78a5a12d657c837f168d12ae516846109472ed45738421166511865a48df915f50d265e38af908422d1a017c205212243243618a590f46053c06582ef0e9a12ac226802f05fe0d242518a9918222f941f084608947149c2518be7073a108c22d8847105a495c9ad83db14a112ae3a686c3019643240a78205038231340a48891087612ac8ce84b197f6350a255c527185e128c182842308b6211c416819926b62caa251cbb5123e2cca248c43707c60d3c7ff91bb0eb61d5c08b448f985a28b41558c2f182a1e94242cbc9053e2bea241c6f30dae1c7a182ca9d17ce0e9c18292871259119e45184231bb911961dd8747239d118e0b78dec815f113c1d98463015e3872231c19d0a15118622e8e3724ad10c621582128843149c65e44119106471a1d9c43524e10ebe1d783b288133ab488043f999ce0fe461b440597922e745f48b48880703540698ac287f319ac908439b8de20e6a17cc44107aa06441128805100638544158835108a0be21f8c6db12cd0f861ed8be6870711041c140058156390a001c00500050f1e00287ba877300143d743b3800a22321d8c0050c650ebe00287b8875300143d943a787aa2ffa1cec441087e2c62029c05325a902260448522819313cc064439ba3b20c4a1ccd171245d0e1e1ea9168870710f4595437f873230ca1becead0e150d960c88cda817b46cc05e414da1920764361412da42e38b485d816f0bc6038408d850b08260534096429981c20a62163d1d11d090b062e685d70eba48ec2b786d520e50ab694086db01b6438c20091a724810a862e38db8853b1ea4903428d887e3a0213ad3330dd648ac3ab80c703621acc39b41cf84be0e2a0bdcec1217904ae9a08fd880e71ea4841400593420014039812b051a0ab2095d24b000b00144a040098cd2072a002c073058e17dc13a82a10582001429c86030b460024094911500161e2c3aa812b0f324d8c1b6412b8386073c2cc41298a72180c3c3878d0eb2002e205841100261b3c3cf400993420dfc3d482c704ea01cc2fb89bf18aa1494163400580e600241be8004801311044d0400593420b1c0028e071c2a21141b24005800a26842d182c70c1601cc2fb81ff08c2119c2318465031a00241e5838303f207ec0a782110fe620f463a8c7909a61ed2004c5a3058e182c13a80730bee07fc230846708ca4bac22c8845108e213470a883d0fba21c41158c750422186c0a7812b02f623940fb809d01521202002c2c1058e182c13a80730bee18942308463053a18647a782eb11321f74109821118fe31d463c858b099e16142e58575191a002c637846318f2002400281c9130230e4094838703360e541d08c6b1efa391a1c3c46318f218c431687ed0fd623343e6876b19260e541d082911ec231aa005c0050c5a0e7467f87ef00150e0e0bd82c686cb09d496242f3886e11fc73586730f110b0616382f306ca0b1c305827500e617dc0ff846708ca0dfc160814f04221fcc3ee883d108e101422d89a086ff01cc1bec42713410b0616382f3136616ac47a860b04ea01cc2fb81ff08ce119416088a30bc20df42028413089a26844c7837b07960f347ac898685830b1c17989b30b5623d42d1860b00e617dc0ff846708ca201c4278e25131e11341be8897107a1014114818d03f209d41e582c086fb09d41638fd9268626fa179c073058e17dc13a82a1853a0ffc30584051d12268213ac275058e413417942958c0601a43c34275858e0bcc3d1840b1342114c2268941131e182c13a86130a3e0a844d3837d136509d616380730bee1184232827511ca0ce414a896886fb1c0c77f849526c62d2c766806486f7109c0cb860d20810dd63d492690f4d0dce29f918c86db1e7c89a840b012a17bc1b5c6cb0f190d8e21b8771038e0204376825f22d50c8e37d8b4a863f10dc1868069038e1bb43c7430d89e21b94701429f887e474a039c62500e626e2134c43501ce08820b4c0a106460264012407b91e208c2039c91b00e601ec0b441bf861a446414f821a82d3168c0bd836521f625041008607134211043058439040a17d41478169063e17a413484951e9612840df92a706c6149c3cc87a3203e4a6a1b1c46108ce119438182f3144e32941b141bf837e1b0a134c46108ce118c2328c9d19421f84400822b01ee4a241b492d904d10da63c881c2863f05a414785a306ca05ec30382050bde13cc278831f092a3c0c0e981c709d20d9e33386651a310c7e2d1817b06ca05a410286070bde13cc361831f1efa16744c681ab0f3200940df87a901d20d0a18fc36502d2081430385ef0d8613c421c877100ca1ea43c88365063e439c0df431f851e11845138d8c82d349840bd407b80e642b430282050b4641ec47a85b30b56269c4c389b321921b0c29c831f02d217bc4d089410186108c1ed860b088201ec820849d031a423a0bdc17b11e9077622981dc86cb26cc2d289ae82f716bc4d741698a7205a40bd83650ba20234012849d211d0d9629c8605040a08c49458f8301190d8e41e8e5a868310d4844430d8096389c84e8d188607081480090e709e601ea15ac5390c0a0ad43ae923b02fa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x368a2fcc43508bd166e3059298836f16740db85228a1f17fc24e850f0a723dac2dc859b092a15c2287c5ff093a1b0c28785a30bf2143c2d185ff0d8603a4070849d0c0e10d41b4874509424984012450f8bfe18c430886c3093a143c2f085f98b3a167c2a084a10835178624e830b0c0e10d416e876d0ee20da40e383490ca20d9c3a28495144e37fc6fe8dfb1db61b1c33e86de8a1f17fc36180e901c2127430382050bf21784250903d0a1a00943d081610a1d17862ff849d0d8617e418585bd144e032c2d085e11cad0d6629f85a1094200940b08359218917e618585ff0b7a289c36180cb0c0e10d41b4858b0bf112760d581a1093918c686d85ff8616181c21a82050bfe14e47b582b50bde3b2486486c3076e0604250862d0c56168c2cc90b705fd18b60dd808e8c5708bc1f78d7d0b6e289c6bd4629845e0fbc6bd45ff8c0e08142ff90c91d8a148c0a385ef011e189e11783ef0c3f149c6bd46138d86081478c85a105ff1e4c17f46118dca412468c45ff8c0e0aac86486c302ce032c20d84a10ba217fc94992a10a4e110430584690bea03dc30d8577261a225a2ffc5270ba243240b386c30836128406585f98a36178607b90f28ba3181c21a80f30e1a34641a4836906e515de876851d0eda1dc42788379869206ba064d0c9040a1144717837914b102fe06480be876f3a1c1db822f8aee08bc5f944f5892a13d22dfcb390a4e182c30d88971c2a4d2c5dd425784ae0d122bbc22f0aed15fe0dd81b3004915ee000858f1a9d0ede74383b68aef29fc1ed8bd28acf234c2b3449d88361b0a0dbc59f0ae612740db82148ae315c48694547886a05bc80385468ae7178c2ce4571a1323c022b2c56514550f0e183870108320f2415783c28ad7106488e4567869e0f222b2c5af13a90dde1bb8890826b04d430e4563a1d2315c9a48dea8abf0fcc1c7455b816215048de45598c3a1f7c09b449b89360172256c4ad17e9155e1a48d188aab12848f9454da06a16820c3c00f030e086a2a5c53f1e0515262118d648a1306ac28445478442106e070841a8a5f1bb43b0435586aa2242291c4350bc6150410a845f01d2061a289ca55122e2c9a287c413218914260d080248a0b127427244fd8b7a00940e990d089eb3bac0d58744836f03840da40c9816206dc0468ec10191137e1e689f689b310d449e44d78c161f149a54497953a1c2c5f344859ee6030420f84058292419468c86390c8d005e0558c98801b005c006818682634d2c07f8130817340a405c42a9903e437a017c02f1dde0aa2201c3db02aa476a1cdc49724610be670a842307b644c2154c02f0552100c6174225887e064417c839b0449100e5168c15080610145168c15090a2bec5e487b11691121601785ff15f62f244d48939173910163d18484880700bc2ff84390f561e3491a86c28737201470a8763105621141cd8798873b1eac848402f985a28b4017839d080a135c20180f10679135e1ce802f080a492c516832d15f62d242108bc8880b1e8c516829d080913560a78198880b392420244d38bea16b4239861709a34d1c28244058c0e420c20244cfa50e0a8225ac427181512ae2128e88894717d42128ce0873b00bc516839d0f52128c07884031a1d128e1ce802f0872181c3d487031dfe2d2c230c13f0d3a1b0c8bc8f73018614721cec02f182a28b4196830b2496149c1ce41a5869e0f9464b90ff034a112c7348e0e86c3207c211843f059a0d848b7441b81d20092017c02f18590ebe213842315b1091e1238249075d0a66864816d05321b0a017c02f049f12dc60a402f894600bc51684cf049e304c57c85f7096a461c5cd8e11087a048c87f8bfc849f128c0178a2d0a5a093c20d846115f617dc213852d0806286c3fc87dd0fb6211c099845b01ee10f411881a5091e2e1220dca2d049e133c251852d230e1182127ca2d0a5a128c57385f7049e2e34068910121ee1fe42eb886f0db6141a127c4a3099e28b4296843715ce17dc51691871666182c30d88971132227470a87dd0fb6461c5998711059e11440698cad11e6489c099813707ee2f540a780f709560ca4193841b0bda311c17d8d1b049e0e22267cc15145a128c242439d873a17d48e98acd09a22aba25ec18d105d128e5168527182a128c25bc7a5185d128e25b8c15145a0aac25144b7899e11441028439059e107c60a82ab145a3df438884b708ca1b0c1aa832701960e0c07b8133097a240c3eb44cf982a133c51644d181fe4a6a267c4bd0bea4a6c07f8bc8897b0aac5a444b99c922ed225bc451040a10e4167841f1efa1c442328327016a03a436144ab88a2107c11580f71efa1c442328326805f30b460a8a2d095600bc2938c2f0f4a1182017c4ab145a00bc46880f70a4e2e7499e8afa8957305401782ab145a30bc3d284a3973a1094251448f884a14b42fa80d50db612ac7ec85d70a0e21cc4278825091d12ae21288991146207c427848f85d2100489543058ac636e2174c0d50db60ba2017ca2d060a123c0178a9918220d7c0038be515ee2d143d183db08824d7a017c48f005e0c1460a8a2d22ba12dc2304305945a00bc1828a99182230ac1af800717ca14a43d183db08ba212c3ed86c3019604dc043832916d50c16516802f091e39243d18c2f182a0c145f3842309474d6c5a4448fa30e00ba182c20506ba) (ReplayFast.packedGroup 6 0x1f740258038808722643ee8a2b0073278c7d78a12806f289c6d7401d8a7e0d22008c03b007216f40258a2721f636bc21b801d1b3600442408d8d006e010c3b887910eda146c1a48ec700a5010e7be85a10bd214fc72b92310692425c6d340378b7a06b40f581e91af612b4661401198f60b740088037248a3df493380be806f16f402192bf035a07ac0f480611af6330c2568d8c803b00ec01c85bd144e012c87d8daf18f60b742c685850b16351c0008f7d0086120404d801d212e1534680878300d900762de84811b1a162c000858d1a8e128463d81c90aea348c035805b01da007405d84f3031240f469b877f028600dc6d5873b0121026e1ca83a11c8e35a2048c19b0fd21fb41d488cd0c5e1daa035ccb703e6221c0598fad1bb234dc1488f631ad1010e95f80611b1a010c65b80a10689010e6a38d2300b6003c0e4804314a607d46618345058a0f9c04d84c51b4901868298041196d016610491e08073018474380610072125401d804b0aea02447ca85411b72368402c83ed00d5028e7ca853f0bd617a42f188d10ab6028c0044091892a15d40d08db91b4249ac02cc4a503920a440568ccb00b2123443387d101223e1c01381891a7d01ae0fd81f901460622030c039092a00ec03081ad0eea167a030c039092a01842cf87910e89018621b84950076068403084511efa1c443b8876d029601ec1a4820b0bce0b5c0e985090f1e071c23e806a80c300ec0d381ab092a01843c88eea80f71db43b88349034e06ac0d08437092a22448dd8e9105a23b040e3921303a611f43c7806b8cce13a2030c03b034e06ac0d084951e0614fc1ad85eb1cae3bac9018795112100e65138daf144e00ec21b8061248a06b48f48775089a1c3403d85730b3a14fc6d18d4700020d24083878f0ca219cc33a90311b1a355c1e18da50072032c1a284c105222ef459e867f0261018621b8a270bea00ec63d8da321f605340308f7d0e2202fc3a29267216e12840088d5f03ed01866a38da3252e00ec87d81c900960b741a2806b0f221d147238d6900c2026c2d68af506fe2d0a04dc29117ea35ec16182b9058a330c6ab92f701363692035cd470aea00042cf8e4700d635a20a6cc7b086e0b740c68159029a3df40a580be829b2fd46bd8345029a0abc6b441598b5a2fe466e8b42829b0a440e48bf51af6079c15c82c51986355c97b8da500ae026e3f2809080d7018434583a10eca233c40e8f8f05220d12033c52d169d018e2ba848b091a1a24031857a807f109c146403b809606142ba809b072a1dd4000814d094a125401f803b00cd00fe69a86890916218c44787648077012c0ac809b029a10dc24a877523d21c342269105248a00ec2d085e30a7e072c1a4878f0cea0f0c84b8e56807710dc8f4870d089a4414922803b2406425c95f806b041639d40e5834904ae0c1a01dc437092a11348f49245007613847e48cb7068a0bbc35a8e75039500ee0d981bb0c1e125401d92df004900ee2c48e87086e1dd48f480a506ae1d2c3be816d25ea00fc01d416d808e137465b40a5886e1c340e5834908fa098497a803b814a00ec38041598136053421b849523d21c343ba8f030bc614fc0e583490f1e199c33984e2829b026c02591050c1e172c0c28a271b4634dc94b92a102b216b46fc8af48137012c0c283ef045e34c430f8067911227844e78155141d012e21a804b00ce14e43028f6b0b7205c42b8822101c214247ca40678096019c14581ad0eea479c361860701c2053404d84a10b3e16f40db40bf859e23f2033c30b00cd026e21a8025083605b2033c04b00ce16f405f81811f2a178c2f4853f0a8e026c004c495241a329c00484ea8303143c02590fb0bea06344f98a191f82337205fc067092a012c2de90fb086a081405f8f950b3e1504933818082db05b411041819f2a14fc24a859f24521d143cb81cb083e3ac41394067809602fc03381810eda1dc430385d10692151c0d784a11c01060602590fb02de3df430385d10436151c64d84a11f2d019e28792a7017e012c87d84350bea289c0db8607051e18441b486c3038e0d9c2f0858b0a3603dc0ec806703010766930841a836f3df428792a7009643ec2fa8a270c0e0a3c30886c301c203a41ac814d004a12842d085e91cae48c407b8c3500ce0d9c0c0c56313dd0536102854102c247842d090c50a1a4a8a05fc49d0095014602884df13e901461ec83d31415012e05f8713009618147b584350aea1c0c8f3907b1d92117c1db822f07de06046c18051094235e4342849310c222dc37b86c70e66360205fc04b040a14e430285ef1ed6143c21a907b1d92117c10a83b703021284316862b0b4628a48478f0302960bfa025c30b0c1e012c21a80bf0b963c6430390c9029a1dd43b687710b0e0da41b683491a320524309414d8b4217a429185d1241902fe287804b086a02fc7ca81b70bc614fc291877106d20d2473b81ae828f0fbc1178d7c817f28942ff404b8096183c78c8631028e3b140a685d10a35012e3198495094a18c40a3850f0aca07643ba876d0ee216540258e4f1b7201bc006879124260c341bc404b85ba114c8c380bf115205e401e804900960fbc1178ddb1bae37846f28cd9042e12ba0ecc633092a18c47818f570bc6148c10a85d103b21462319c50f0aca17fc3d48db88c63181c2fc45ff944e)) (q (ReplayFast.packedGroup 6 0x1b043eb85a316723e5470a822680871ea4021406d8a4e368a021c0090086288a025c60316b5010e02190fb001217d42df4043801e010c00492930c1e003c02585270c3a225c44c8e150fba01b4037934b17662b2c4e08a6a80df2cc455489c1149901b60378da280831bc480f403789c601042754009806e39240044063871a452c74640378012003c228811d059e10bc7be92450e221ea43b6877106920b5c0d78081038e179412f83291a360c1c05a80470cf248343604029a6660c8c18d8080801300240318037005216f49658dae806f018c007803704ea003c00480630c1e3a3c2e540638f5200de00485a3009600a400780370b7216f451380b10c3a363414588a300da213c515933b08e6277a01bc00f0012183c03d8037094a16dc78c8da100c6217c731834506ba0b7414882551ac6093461d86591b32136c6e0407b801e01ec021c75d24761b9437681c706e60d2402180a280f7183c00485a30052003c78c806f00f6110421f89e880f717d44f990f105d603dc0c6807b0f22484c2bb407b8b4243b42f1853f01e61c341a492e080df172c4688f2b0232163c046915501e61c34383837300ba029435a834480db10f421f8a0280a73c247464009801e014c050800880a7014c6dc8009026a00a495390fb0115014e3d48009826a002401480370096278c02989f31f8208f40364009826a00a4007814721f6053400487930f221db43b88349085e125403d9185035e071c2f1921304be3e540378ed3060d01ee24a876d0ee20d2420c841d05a601ec13b81ae801304d4014800f028e053424a8f031eae14fc1a280ad0011053695385fe826b04d400781478a721d7491d86030dca1bb42b4856d038e41bc2cc8373093504d601485651b721ea401485651b72003c2ba85ff094a12540a38d9d0f2236d43428134828f000401485650bfe12940078575092a367434481358916217c731834506ba0b7414882551ab2094c126824b1b1e1944013848681d71a7434884ea816311fc339895e814310bc38187a926864d8c8f483370f32104c3b681b104be1d7c1c8838b02ee0fca014c029001e02843ae923b0dca1bb40e3881106e60402050c029001e02843ae923b0c061b943768b5b038e0dcc1a480a38a7201840e5849f0b4246b407540a1808600a605080a300520dfc2138cad0fba4914423832925ad0286014837f0146109c0508973163d028e11a91050052109c050845b087a10fc5d840a18052013e8dc88468053013c24a804b0052028444e87db112e38540078527085e028c16787111efa1dc43b6834905ae071c0d7825f2426251c18340a395a64d2c55a404f809602ec0a6804b0176149c01480a11146213c44b8e15001e10bc2ff8c7b009e0b3c3888f7d08a245c43b8858b0692380476681ae809f149c22e83cb222e3634027934b15a5013e5558473155900a605088a3109e012c11a845d0796149c0278495094a003c46880a3054a03dc08c88a921e604d403e80291e56023412e8ce715a603dc451884f112e209c21f845b07f60c3c189915706ba0b74795858f011a367412e8fb71ab22024125404f8096003c05088a3109e183c05d8527024a401c87e80f7031602c412e845d21e604d41e580cb00fa445c02741258b96368a050c5f500960284293861b0c162ad2050c52701421874051c04b0b4604942d78a43034e028a092c04b15e9028602580a101772bc42d68af4812b0dac04a409b8eea0f12035c5f70be62b9201cc4370bc614fc3c5852f0f19004687d91050c51003e008806b024a16dc025800f0a72026c7ca400f8b6e14e47ca8495255e06e405d862907de08bc01c800f08f6329c2718d7714a61cbc1d6409b8dd6180c21b878f0eb21d5404d406b80d60534008406b80d6049400885a30dd6180c21b878f0eb21d540d8849f211e026e0d8849f018e03ac196806f1dd501ae035812500221bac30184370f1e1d643aa81b1018e127c28d809b220a18a40a383ef045e15746c084f91aed026e10381a7241101ae2d18207024a14e404d8a29034e423c24f84a100d5026e2d1812500221bac30184370f1e1d643aa81b1093e026c847414b81a62bb2092c011029a00440a581250b46022a0a5c0110296053638187a90f32420c6dc858b1d99052e008870323ce1ea45a5879926660bcc6cc8337038e0fb43338d891b8213045fa41318f520eda092d24b002103b65158faf13c502ee88283ef045e3622059c22f08b90286293861c813706e40d38626812316f427a408b8e06483427984950a361d14037832d0249017e29384d680731254144808d02324b7a008c04b0aea00442a2853900be0edc0e485b9006e129424a8f95035a36e46d085b5007101ae301806b0bdd01b65188c1b16020a7c5e7405f8a72180c01d805f0b723c742cc81ab093e01ac7818a2718f64002035c60309e213cc034808b0ad9017e01d806100be168c3154061886e180c8f487070e1a01a43c78fcf069100ee21b86030a721db43b8879106920c3401d405f8c0614e42ce8599224a127c3ac875500d2072c1864043886e180c29c820711a217bc278851122aa1db43b88349007701a43c74039891a3aec245805f1aea1a1469683251b990046025803b002200e40218053834e16f405140438bea27cc30580431f82186a01cc011254e289c30e8a2b1132) (ReplayFast.packedGroup 6 0x6ea0b6c7a3154200445a78e87180a3cc440087dd02da14e42db8603027a3c0c88a87710eda072c1b6416d985248dc0da8b00806f00fc046800b0a4e1e8c65987a3006e0042098ccb31541049621f8441163d0236098800b0a4a147c611808d049a002c292803f02da2d3c24a85f504ae2c041028261180a1dd474381250b4616bc7ab819b185109863059301070e16bc2118c29056a2fb212bc60b179e17d42138dd517420e1c60287751d0e018409285af185105b621f8441163902369258256806f01bc7218453092a044c28b823109e6163c0468037013e1ad40b6425780161494293927b14610936005852502622a820fac525154107ae3d483230866063c04085e30f121b9c04181c7231906c61ea81ea831f10cc040878a807f00fc3d481ba824b1e8c1758f4f031a03dc0a6403f8016149460d400b807e1e8c09287a5001606ec5e741259776002e01f81f5024a1e943d1818f087e09340d885390c0604a4747825706461b9c00581190c8205d212bc60b1d0e30145f685f503220b1c66d87630b4616cc2cc8495184506c60c7824d1d0e10fc2fa81bb180a06c4614424d83762a820c7c1bb169d05e68a38068824b00fc3d1818f088e2a242fa8179040a181c80890af0cda04942fa87a31d0e111c3058bf317b6064416381b719b61d8c2d1898d0f3104963d18e87056a4a4c09241798f463a1c305817925262fcc5768e8f1d0a0df45ed41798bea1e8c7438447024b336c0c88bf2820f109c70481cd18a502ce2118c54807f0494126860b0bea186c44b8e15007e3cc40bc80b30f523a1c5d840b382f2093430585f50c36225c70a8125007e3cc42208229031a228c42780b304ae1dd42268441122e18840834257a2562dd20bcc131024a00fc126860b0bea186c451884f03e6110448b88971c2a3cc4114818d01662e243ba844d020f11742548b828167093409285f525361104305861b1146213c01f8917112e38547988229031a03dc307800901663a1c3ba8061029a172c9588da28167301411e8ae301662f4a01fc03f14dd02ce0738178807f0494126860b0bea186c451884f03e629a42fa929b0882182c30d88971c2a08a40c680f70c1e002421b803f1d0e47a43ba80610e1a053488585cb094214342ce857300b214fc03b810706921e3c33989751eee2a3a01fc0090c36228c427803f01ce02cc0bcc5d102f109360fa8b1f026206e409281f5049a095c098c70306461ea43cc93630eda071c041813084af095c8f486f1169e2c540f9918903cd095e12b8b4f04962c54425884d1baa1b6c3e08871156a259c0f3861d0c0e032c37892a10606086a12bc43f0bea292c5238425059a07cc6ea828d108e213451985d90bb621c43db861d0696292415a92a084a71094146424d824a07d4126877500c24a8430e88a3109e295489183351615093652a843704962134438861d0b4616cc9508b3d0a72180c781877106d20c7a125ce05165d063e0fa8b38824b2eec0c791e7183604940fa818f167247a430586f11fb222743e081e7172504960fa818f1672111c3ba8e870c1e01842fa92930b360bac07b818d029a04920c7c1f50bea2ce4305861b112e3854544817b9d0a2fca0bcc21b0c0e15dc0bc8167094205ec0c74227955241fc59042218f4a2f3a10bc43f03e611641ea8b88842b09bc3528dde83ef438c83f8b7e83eb07d4925927b068507d62298e99001107ce21f912a826307a409841eb884e3b6201fc03f148507a6219875b0f11079e36d871e83b302043c441d3a4f62ce20dac6c301ba42343038205215e404433681d30dde13c43839147209206d408890d883a73bfc3b68118838b2264877889c83773bfc3b6870326c61e9c2058083023233543c441b980120d0a022c26b0092011410d41b7833642020d9c4391ee5003600685ee836316bc1b241ab86ce1ae202ad0af0c0e01520d3c5090149015602a834883431e343c486032205066e3019000831717dc23541898a7247ba0c0c4eb09ca19a4750414d892a05320b6c49509d6329c3478f5082b347a43ba921e829b146c72b87910b41051e0e28cb91982076c66241358bd60032051ce472186425414390c723e900a630587ff269500363a4841e801300243d180a30052003208cc323038e017437f8798814b16f47ca40a3801200343d193332106180c8248eff0e0633540e340a18bee16b428a4095899a130466f407b888201ea006c009001a022e51180118f4a28c2006c00d00121e8c21b860302521e2c3728069001f1c349b1400d80121e8c007800d1c9248ac03780a30115003600780090f460044724800d01172eec57684211671003601c8e87040a10d430390110bde440c04a87990a1a168424e85f9001a393a008c5270021003e00487a30f4a003c050808b00121e8c051c5d1202242bc9b186e501010286915806e8117149c5a78b0101a6392448f8bce801f003c00487a50f462fb45a7842308823a1c7248c05179e0f3403dd1652695003e00487a50f46481c743806f180a30a45f68b010dda09e421b8ede80130024511800f08d901be07a8e430eda072a023cbb926962cda007c009001e288a021c0cb21e5003e021800f08a20474004842f046a3df438887a90eda1dc4293834905ae06bc04081c70bc6179412f83290a321c0407b80b50196011c33c813321e6))) (q (q (ReplayFast.packedGroup 6 0x78e086847d085e17d400581e3005e28544ee86090b564c049a789ed112e2264103845311a23cac90c87dd10f200546819183075a006c50e875d24760e448d8838c83c7125c17784530bea002c8b0832b066a22a41f98c150c12186444d8bf30fe206545b1833507ae078c03e83f8894b114c103842f1c8603d4907916d0d2e01741cc873f05da463a24bd24b05dd12063d493330646390c07a869701010bbe005832b05dd09962d58bf3032a4c0413242ef8bea120417785ab03ab07549808b3885df17d41778525182512060e085f504be07540ca87a91a9d099658283d707e6350a12fc5f517de2ccc8b0930083ab2eac0ea8b28825f00bc4ee8cf3141904362fa800b08fa0d3c0868841192e0814195802f13ba27b42d5934f06524d6463e889913f20fdc34a87dd238648ec50e410d88fa17d4005810d182a18242d586191132226c3f88a2310f208141a7842f089a17d4073826522a6097c10d814f21c21d3468c82f507160f2c24b410d88fa0d3c21785f50016305430485ab0c32225c44c87dd10f204344ee8a05075a075450e89ed225e05ac79582d1025e05fc83b410d8bea16ac3048619113221e43ee8897085e1204897816b05a2043460783ad15d9122e1a7844d07c6122a086c34f0eba04341c844818bea16ac3048619113221e43ee8897094a0eb412f875d090248ea12fcb3103aa2eca0b5c25504bd04360bf816b025e043212fc42f225e0b44226834f040e46ec12f825d015604bc8aa85670461129656581d51551122e7ff80810ee609fc739447d88fa4234511447d88fa17d400584a50c1216ac30c88990fba0cac24544a5865628b223fc6ed0efa11fa250c6090b56186444c87dd044e12840ea870b1595126e0058c1488fb002c23e849b1829128659081d51745126e15584938bea124a24bc30d1671124e59c848d83aa2eea23ec00b08fa3052245c9dd20fe28321d6c1ff0a66470c107815707591206376847f8dca04e47e7811688fb17d430485ab0c3222643ee8bdb0e162bb2236c5f522c21862235c7dd092e2bea231c6970731108616a81b084cb039c21a9217043209940b38ec1225d0b0630e85a30581103e20c840f0719101e7ec88ba85433a3c15043c58b564aea1d6c55107fe13da182c30521910ea63ae823a861f149c1ad8d00861b16ac84d42ef966619245f742e588520f741228a5b05ca032c20382ee83172afc214818b156d07562239358839b109c2fb860b0882075430c8929039a0baa0c5c24505c903be3d28aa08083180c88a81288017002c11a804114aa002c8ae8041075a0c3c18680090016182c2fa861b0316443436192d301de030c3888518861f002c8ae8041075a118c187800b0a3e14942368a8c84c309847b9437d94ce438c520405980b23b121abc42526b50c3e30585f50c36228c4278a690c422a220c5c8a3109e22643ee818b21c6188451c418b938a28d41bf8a60808301043d18e49001505ee069818a808305ec0058041061e196c0048b15169e123c59c430f861e01060bd80090bea002c30583570a4e186c44b8e151d0a0eb41be83a90bea182c293861b113a1f043ed889910d601021d6c65b00150ea69228b8886fb17d430585270c3649141d6435782f6002c1ab85250cb628c21abc60b0bea186c44b8e151d0a05ec005924514310c7e13d82c8861f05ec4f9404181aa1b6c28381330e3e13bc0204261818614620d8c4491d6d05ee00581b102f61e8c22890cd0f3a1c24387808c82f7002c0bd82610cb60df41ab42619146213c130846b02f6092a177d2550435098659c817b836217d430583c508d605ec7ec8c0518361114130417b88d6182c44b8e151d0a228c427817b0c42118c5c4417b88d6182c44b8e1502f5076e30390af264e063a0eac42703b60bbc62987f303aa4bea0edce09084e0bbc0ed8c528363002c8ae83c50016118c235831f08420c3c3ee884703622aa45518aa7087a44aa0d8cb3903622cba187c30f0a4a0d5e08a87110c3a46fc1ab431f8bea182c1d4861b063e11b638883b688d7491400541079146213c44c87dd112e38542fa81f7020e381a231c32b0015117e7ec8b4e884322643ee92ec8753182c44b83a91c2a2bb47988ae2878b0ccc00543c387ba3bca1dbc115237d0eb644b8e151d0a30121d4c897113238543ee8e8521c62e221d1d07f21c62e0a1d0cb4f02562c521c3d07f21c62c321bec51f0a4a045438891bf167506de36d8525036e208c85841b78bea21c442190b4818f06dc3a085ef031e031c24f928886f7220c0b643798a3e185a1b5d0e301b64722044c5b30c8602221b2c0d501a62b1a0e2c49503890d6e06a92cc86b32e9c3858ad086af2cf42d98a54864b2b248718b74863f147c2928c228637482c28c41c58de20712187cb1321c62aca186c5250a4e274a0e6c1cd123901863ba8060807314e401c43038a4e3f0217fc7a512590bce222837a847f10cc11f42ef8bee33ba12bc60904ad0b5e10291f882331ea408c408f8bd2023a144c42f0ad50a1e1f484d884f30fa423142778b4a4d4a139c009005d09ae1e683a284af17cc2a9424d888241020dac42d2655066e306934482db17dc30b413f8966449a046c439027d00fe2fb92c2806f17cc255400b8016149428f808d0f4600dc0dd8c22806f002c01f85270a4a023401b816d0f46) (ReplayFast.packedGroup 6 0x55e59c8027008e1e8c2fa800b02ae1494576860b182a16ac0c986171d4a336c44c83f70fba470c5ed8e8f181d055e2fa8aeb182616ac0ca8e491772111c99c8ebd17b2200474787dd10f23034107853302ae13ec2a84195832616ac30585f50c2e3a9466d889717b2111c747823f177105ae55985ab0c1217d430b8ea5112e226459287dd10f23a3c0b54027808e1e8c659802682fb03d437d87051c86114c103873f0e8e4ccc20f82db22b605f2013c0470f46002c3078027005e16ac3d3844d0382065409fcd4911be073204fc5270051009e02387a31c92002c023809f182a16ac3d18b3903261e9c3818eff089a009a04fc00b008e04fc89686090f462f6c5f9809f1671061e0eb86ff12f205d40418e751f8a061c16d413f8f462ccc5ea860b225a2fbc04fd137058d009e3b181c11a8e352c6a48609024e183c2e385c917762fcc59c853d1c4a200c3df85830912146c0858111195e00946a08027013e09bc09f8cba839b08bc1f78d42832b06540c98b28810b21ec0ff846e80ff3ab494a404780fe0aac03f80470bea002c3078085039a18242d58619112e228c70a884f25d2075458a8b4f03e6448c58f848f16160cbc4f941d58c0e1ea41828374839b00bc08685f5173a2d2461781b3884a062e2928c54821b10e430387a90e060dd43c68eff0e7e020c34e851b02761b0a042c2050bea0c2c04286090b56186444b88a31c2a213c974912316160ca48918b0b024a144c125844d092102160178b49185e182c7ec88a3109e448c042410787c6487200bc3230f52005c373878c810b0cd45b6407f810a01fc02385f500162b1c57d86090b56186444b88a31c2a213c97481f3156a08d45694085808e109c03f85f5001602149a7889911461f7442790e320fe25f491b91f1029e041c0c582350219062e0428609269e22643ee85ab039a17d4307838705421ea41d0410d864a2dcc5bc843322461d745a883e3213d041e4be814f246e438c21385f5087e116410b83a3172e0f2c1d440858bea02149258b9d21c6036c3fc886f185e0226292818b025502160e68b4880ff011c00585f500fe16ac30486191146213c04285250112081c2299187020e2b4c8c385f50b56182430c88a3109e448c44c88790fba225c21391c7075a25f48f8814f03660434501833516a506ce83f91871751041e891843f051a245c702842715c62b742488aba811301fc2fa85ab0c12186444b8e1525d22ad42fa807f010a149404485ab0c121864451884f2246225c70a92e911321f748e3810706560ca44f240898b56182430c88971c2a4ba414684271569021603f85f50b56182430c88971c2a4ba4451884f113221e43ee8085169e081c229918703660d640448ad0836716ac30486191146213c0d98427160106ce21f8917224647c45b88bed0922301203fc02f065606cc5e485250bea10fc03f8afb084e316c146845b029e055c423884d184a21ac43882c083670214617416b95660eb45a0410d88a6081c21b834f02d646ec1c8848b0eba2d52083cb03066a27a2044c207084e471c1d6897d23e2053c044832b1082285a044c43717822ebc3ae834f02d60e4203fc3e1075e01fa042c7a92106180c097407f88b211ac4234047821a011c0838527024e17d4005802f22c2182430e8897113221fc43581d5053a01fc7a38f7d031a1d8c2c085dd1726035428386db183501fe0058107008e04340ea9161053a01fc37881b280ff002c0838047021a0754093802f22c20a74293861d113221ac44b887f0c1217d48aa8763044e035404490f30ab203dc042807f0462063473085810bba14dc28385030db61b7423b89991772214c07c83b8844f04345c941d5a2c2149c46880f7255a43ca0d9c52718362e4c36d8fc682fb0054118410d808e0aac02381070a4e049c13985ab02fa17d43048617113a1f6c46880f71836052c65840479672075408381270bea04342d585270c12185c44c881f0fba225c43f8e15235e4d640c99093080210ec1fb80f7195a011c32d87111efa1d8c2c184892426147427981b3157e0ba4575404796ee0ba49a1804683ab2ce42fa81070a4e049c08684370b56182430b88971c2a4d640c99093087603dc0ea82cf0e223df41938329077a099462f83ba83ab46bc5dd417d8f5236ba086c00b005d041e086800b020e075415585f504bd041e24d8107167217d400591610c12186444b8e151c4a2fca083c00b020e089c24d9161167217d43048619112e05f443f819305de3df43b18e33181d08fe43f823f18190bbe2fa848c847f459c730417d869e05f48a98ed507c608fa113c10d0bea002c113825f8c120f12113cae716662e3430590e30fba226423641e393c2438c4ff412f8c1e133a083c107055604ba0ead27b145904be59c85f5021a041c24d86090b56186444d87f1112e21fc70a909301ee124c0c98607087216ac3048f7d0e221d8c2c184890a3a13cc7b990c9029e0c341e1832f1345041e005812f24f6041a0c5c6db20f9041e08685f50016075408386090b56128430c88990fba207c11381f726b22b5455f8aeb08021b6c197818a820f2b9c5998c130c16041c7ec41d58bea075419984a083ab2b9c599860b020e11b2086c10d08fa078c511842f0016039c0ea8f2b11a2340c038821883ab002c0739153181217d412f832b03a9)) (q (ReplayFast.packedGroup 6 0x1c7418883130a4200d211fc05d0672046602e833300ba04645cf410386461ea40814119a67e45cc086811915fd07ae3d48eff1f963e7c28d869d06d9046623a833b2349040e02081190026071c3aa8ec281070c8c3d4829500d21b9c08180828347081c46884531c8603d48ad8462833b1ea400781ea82270c8c3d48efd0ee6044a088c111004901de74c9357082a06740d1811b00ee4282117d27d169907e62fe84b4839f2c449408ab080bb017460c4173869e10dc3b980ab0102073a09fc6030f1e04fc0acc2d31e9901869318b6e80bb30c40b9832b02b2109c12f805d00c22f345f58c0303f20b0419a8b6e83f349ec5a68845108e38543ee8e2512fa08fc616814f0196012c19a8181184e02c461086c11e3e07e20c0c0a90b7a125410b81810ee20d3210bc0a90b7a12547ab822e83f311cc6c84061a4f6109c5a68beb024a0f942bc828b185a018422d87a3019f48ac05b40618c1a21144238e150fba44ec114823f12fa03dc0c680cb029e099c2e281f880bb49ec213843706ba2d3409280611806317400c8457061a30b442387dd105a25f410b814f0dca0174007817480c32f3493d8b4d024a0d7419a8b6f24c64d841868845108e018470a87dd185a08fc3068229031a033c05b86ed0279085e30184370f1e04f43a684d500b905668468afe829b05640a64173986205cc11a817304be085c5cf8e490f460ab210bcb9f1c921e8c7be871108a2085c3108b4c842f1b6c08a8847103e2bfc10286070d86432471684390196058492082cb083e0c9c93a926682e7085c1c6825e82c7058c0b98024871b0e3457f439f9c2a0e7a1c6c6070d8638b485680cb071a1e8c1b9438d979a0fc45cf43878c0e38b48568373a15e416480840418b7214e4020436b8e0e03cc0e58363838e0dca186c427061a3e144be4355886e04a4372817485a30b44850434d8eda0d8c1a48e7680bb16e43018539007606242b6834d0ce61df43aa849f03960d5402e43598f3a03cc843435589e2380a1a6c5b91f510d062ec826a864b16f491442f59c9230c410bcb9f13522f320a8c38f0efa4482081c0ab1f9d036634782170d75033e30187a3084e10fc22d88470fba25f40a7884910961f044228e15019e036421b844d17d626d46168151227603dc08182f5078e308478f852109061c8c39086d50db21bc437a878f0f420ec43a68763069a14d439e42f58b820bd2186cbeb02ba309a182c3050bfa0c345c78b7b084e286c21f919a861b0c345db82ad17950c364d48dd5182d0c16574896b158a259c56742f5a4a204fc301844d0ada15bc29d8fcb1cae072c3c884790cde232c3c7840d07910bbe12e8024858f499c3d042c1887e0a861e9845684db10fc1e6834b19060522132c60704d2081421b925104ca1e5438681af06920bc48b842658a32146c279849902c9097e3128a9e821f043c388912884970f34179423f8bfa286a117c1812419089e2398de2842f10dc37686670f1d083e6f88dfb098633aa0fbc2cf08920d520eac0d319621f644794187840a10d405f416ba15e1b9c1858607064610e4102844d02d6005c0c3417d9c8605f43bb419b85fa0cd42af418f88a63cac90c91ec82d71ea4191818f010b18d40424157889a1e8413683c8827f1d543ac811682271dbc055808303d1021637f81d680ab48ec3ae86cd07160bd472c40478c061d748364027808e1e8c02a920700aa002c0238027027e1e9461785ab0f4a1e8c2fa8b4f215e4044974819b0cda3854181884522ba02dc5e78c0507aa15840a4814f06822e8202ac047004e04fc3d285f5010a055c02a85ab0c121e8c72187630f4a2c047478c290a6648dc3f987dd10fe22642c08617031a4d5c18140558b5618245808bed0e163a943fb83030fe2044c8ff805482af011c0058027027e12da042c00b008e009c09f87a50f4617d43078c2f0c1216ac0ab816b1d1e2c0461485c7246e31fc04241578bea055a0b5c5f5033605aa0abcb4f1602055c5f6413f808e1e8c0bd813e832b0f6c211845682f710e4303830b06461c0c08684611dfd04fe013804700161e8c30787a7196610ec22681c102f616ac624813e82f700bc57d83a7067211d45ce415788824bf20a4c425266101561ed9336804f011c3d18055240e011c0058149004e1e8c57685250bea065430485ab0c2e225c44c87dd10f207dc87183ad1d1e2e2a013c14900aa009c02387a30bea002c5758c13172218242d590e3085a1fcc3ee887f1132185c2938a210226390c72482310ec62ee40c682cd1c66303409e86d506d5052602a8047001605242928aed0f4617d449c8603181230543048617112e22643ee8879075a303a0a4c055004e011c3d1800b15d6304c30489390c06303493d8a210a4e05ea042c7f3010a1fda02acb39004e055c02387a3215e404433686d50872181c10285f50016182c02a86ef0d9a1b2c36481d50a4a30542d581930c2e336c44b88990876111c70a887f10d61e6c20f90930ec603dc2c085dd0a0e032c10d8149076a0c9c5dd41d5982616ac0c9879f0f3217bc21d87630a62244202ac157008e1e8c2fa800b03aa149485786e5202219b421c820522c230540c98cdb0876111c2228bbb17e60b3c0eb870f00a907560058027182616ac02385f503aa2884293802922ba2ee20ead08d02ad06565c689a90971) (ReplayFast.packedGroup 6 0x290412a849105fe0f2c0c7406f8866081c301875d2476114c2858e1d2432047c8d883ab072205fc05c406d8c1e4b742e3928700d9014e03780850f4a1e8c86d843324962e8458080f500a603cc902408580de436c2fa829f158e123c9258084812b2e5c2d68b94810b2c047098ba080f30214550406f80de10fc005802f0c12009c2518a6880df1e8c3d280270261014e16681b480931e942fb8427150d00f612a842f07123ffc0a7874d04ad00d62fb8cf08067067c4144031869609bc7128197198d00760888140800b0014009c013012a083a009c4bb098e1324671400599da33a2000c0350656004c11281cf039200141f981cb006a48ac000806f094900160e58013006a48ac0008207086e0d3c22591bb0009004e0f58001039e072401a81cb0062004c3ae923b033605fc0ee4013800201e401888a9039e072411283f31e56114c3d1921b006a423410381cb003a004c22180530efe036401982ed06ed00ce3d181c902a23a34024803d006501e609d88d080a700047958453040e072c01a805304ba0bb4448835102122342029c00108a61e8c0e781c9243600d484681cb086e47ac1c5838f030600f407282890f0603640248033999a2ae44758b68806349f4000401d976e2b3c5df917311d5004e5f89173045d00060e781c9019e08941ef83f3023208fc00081cb1d1e00d49158437003a3604009803101ca121c03c40319b0233ec1228306802710541698012803b073c0e480cf047e072c7478035245610dc372801d05fa004c6a1841300a60e22000c1cf0392033c11283df07e608fc0e5835d006a0b7410085450eba48ec6c286e50dda0bf418081c71aa633ec00080330061080608c87a3039e0724067822507be080459a8ab1167e45ec475423f838212c2100c1cf03920464067822507be0fcc3d181cb006a10dc1008d81047e092417d838f1af61dfc27c8e1f1aed092667d8151048b13fc8e5423f8392014c60c8d4322f60644117cae111d62fda100c0cf0396073c0e480350dca1df417e801d04020e3a112c335006908060298d42803b063401a80cf039e072400e8bfa819f00d419581cb006a033c0e781c9006a0cd490d87a3023211340e5834f15fe080444882f124763064613812511d50806089844d006a179c2f680d919023c7c08b8159073606ba08bc6e50dda04e420b811683cf181c68c81af07021dcc1428faa8397079c195803480bb0d2c02e401d8dda071c0e585cb2216167424f801c839712542d085e90a7e072c90641eb867200d20f3cc19039e00d45f58bcd087e42340f38afe82fb17f41c2416b882a10641f383be823716f42824119a11a00d204ec09d023500d65cf8035183102163d4811302f900d608c81c902d608bc0428035040205f621980f5033a1bfc0be41db81ee052638181ea810b3064112816b006a08048ce80850292196c5e64149a2f6052442284751c2a2ac40ce81da845f1ea401a42278d221cda112c1c9023105ae0b581c9039f08fc60c416b973e2fac60c808502d62a7c60183db03be2bfa0bdc7a90646390c07a86970529021601a87a902f5020e3d48323010a020a0b5c16b044a0fd490d8a9f173e2fac57f81cf16dd05ae0b58034844b0cec01a4201a67e00d20b5c7a902d50126024803d059233345b04035806a30620efc43d084a115c42381ff02aa0d2c0ef41cf82aa09140e78d30838710cc0e1878d1d6a39ca0fec65920ad07be0a1815b000507863ee92f1041a174c1b041df905a1f74108820d06de0dc42e982e105be262a0edd11315c1073e1318d5280c301845f541798f161e3433680b6818b0b340f98cab2485023642285d9255501761ed8e39032900d6618808d006a0174062927b22f6073a062c03505562d32046c035045d01763d18b9f169a0aac57f89a91c922f3201acc3100ba0724046919d006a110406287a31c922e7c5f58c03179a11d4219822515fe03dc1028607215e40440ed93270eae03cc0f786cd03fa1e647a5922e818b2e7c062805d039202348ce8035084a0ab470b8aff0e223df402e81c9233a2fac6168771076e0ad419781bf0356308461383f31e3e089a062cb9f055a2bfc220805d225621243f881c9011a46742128e17006a2fac6168c03179a0ad40c883f1051e032c10d814f03c2077c2d185b100fa329a046c0c50f46113417a80b70f3a18d431b808d15fd0316618844100ba0724062832f248a486c22e927710890316062830515fe036c5cf40c5973e10e410280350882017436d912b108a211c4258e15103e1f0475e8beb199e0b2c9218243185a47a437880f30e0e031438e918f05b60f8c27988c71e3d00d602e844103ce017401a87a306ba092457f800f040a181c808817906e500d601a820100ba110421183db08b221144188f7d0ec6253c601420180ba08041ed80350882108c22c88451c2a0a4c5e6826718050a4e5bd8b871d0a06441a042679d0a176413640358882017401a85fd070a1e8c17a4249888230b417c8ebc806b092401a40458872181c85980448493108c02e83db0882392419792450f4611642fd884716d630ac57b8b99103e20b436d82e4806b110402e803503cf17f41494035979a0e5402e83db088230c457f8b9f0db605241668845108e212c70a8827103e20b43e08ebd05ca490c61682491d0e47a43d186f103ce)))) (q (q (q (ReplayFast.packedGroup 6 0x1c603880ef81de2a22038d07b14aa01c41028a970aea4a1c223842f0be609dc17588a3031a065c427845d079629fc1a7844d237604ea038c4470c0e10bc2ba860f0b4e2a0c2f982770a660bac7a792911132065c07b89cb10f229e41348179029e09942a88473150100de0088037086606042ba817f02ca111c0e1834f089a0d0c19f812707c6051c301923b0eba0e4c0888c4307160a9c96383c100e202ac1b486cd18d2333a0a3c3e3089a0d3c2ba860f250e171c63e8ccf028e064c0c6899d1d1a47947e982bd054e0f043b180ab147e1b443668db31529064e1f18d7d0522352408382a705620acc6ac8cc51b6200b40fe81d0828f0f8c2ba81931a922674746814705763f4a0e1c4470aea075c74787a3004e070c979810914fe470489541c3888e18240e1822905d638542fb8845146a07cc51c41d78aea070430792870b8e35240c981c3832e29fa0b2c0110283009c52a4037886606040bf8011040a181c01b81410f464044857875b0eae05942268ccf05ee1b3410d81d70702070a0b2c5750c1e1e8c74785c7250e07046a48193032e30143d28a78828300440c0857502fe00dc223820508660cfc83d928703de333c1f18141258e3eac0c687630b9e0baa0a0c3e3069e10cc153827d04fe0e2c1c4814102c907be2ba907b250e111c01385f503b907ae0138fd915290776304861905d6228c0cb884f14f206d63108a5e806f18242ba81db036a4a1c013803683b72d3c3d28b38836b48ec8a980270daa032c5268967148d00de5268a47149e10fc01b41a7985216b46114181830200bc035817f0022069c0da8b4921b6044c57d8bff03b20ce45ce41d9884e10fc16690e30fe6052407b839e839f10fc01a41a7830230520cfc4470337076c115418f8f5209d20c0c19d00d5042e0138a50817714b426b406b82fe01ac12787a30176306c0cd8b01001e042c36a801f174248ac372834901020d8a085c433057e076205dc7a30f4a066c57689a91726003c915836b0f321db40e3834902b101ae0358c2f02fe063c008819f030201ac60a81a315f502c629c84950152139423d81a709e6042c28b406b830200440bf818f033e01ac05880bb0b462c04005804b185237542d68ba11846125405484eb09ca19a419a821701d61aea05dc4470c1600d458040b182fe02c405d81a38a4a08f205dc5a30016012c2fa8447034602ea058c00b0bea111c30580351dee186421288a3109e1174563828b15c60f4c19a8aba80d7306c0bf8181088e00440c7819f0016012c03580b10b464a5c0d1c495015213ac27286690a4a166c07b836b237d02c60bf800b009601ac223860b05d63d3c30c818d01ee22643ee8325181e4a54603828b066a02c42398bf301461b0410a8b62830300445a4801102fe063c0cf81a3169e072c21f800b039e012c5a18ab50b5a316c0fc8b3d029e032c19a8180839f10fc55a842708b6213443885250c39072e58a8dd51569068e0088b38833f068c0cf8f3d036b009c54e41a38346066c30590db036a009c5318a9b0bea149412941b98be63a242128b9c836b436c0d2c0271509068e0cd8b48833f3cf4005419ba1b6002a0c7c1b9005d060e2d2819719b505fe0298ba882db17dc220860b112e226470a87dd1c0e08ac70481ef1435052e28f84d282830b64040405380a605040ce8bc90b4a047c5e1414180a600440a08b1f02961e8c7478bbb17922f0c2208113176205460cb9137147d052e5dd8bc90bea1104175819702262ec20a0c19d00a504ee0b9883882630f941a78433040a05bc10d8ccf07120c5c060824080a7004458f8053025a2f3c86d8bbb12da2b4a096c221177502e6092845a813b17dc29691b7117d004604e801117b502762298e990172004404e924b144610bc096821d21f600bc3048e8f18362bb43d1852d0bee052c30d92391139033e1f480ce825b43ec0178609251a288c60d852d025a2bb40b6889d0fb623440a587d28233226413b40b9813a004492580b911a203dc08c411f8f523a3a08cca231726306c296933c8223096c96041098b562a2206ccc150b52301a067c75d24760bf48eb40bd8b4a2bd205cd0db15d902760088085804e2a2203cc52721ed01be2d28be280db3a6420a93571d56428404e4011a4f6004201ecdd514d100460088ba9002200f43d28bcf090201b201ec0111412004401e82730c12492c5e7852d00a6436c56985f521ea471a01ecb7d007a2b4c86d8053804e29ba01ec5f7220238448bb87dd080210f41e5924b113206d45d88bcf0daa0a9414d923b005e16945e14011802200f43d187a519662fb201ec011007a0aac56e403d853e284a008c03d00a6492c008406d88660c8c0ce87a90345014e01e805300da120400490db005e18242fa89e3084e0c0c146406d887e436c4f18ca903f1014e01e802713a900f60298273007a1e8c3d28e8f00da436c24085f50f4a182461483031602471c2d2930280db009c03c403d80a601b486d8481001210fc03785f504e618241818e810c360a7c1ff83fd11462bd4580884f0b4a14cc17f8fd5079613bc01e81a515763c4c571403d88a600f42a180bd0efe03cc07a406f8af21d741398609060617d4740861b084e228c571884f1e26117455d83cb265101b6029843f055609cc30480090866081c013806d00de4a1c2298035068a) (ReplayFast.packedGroup 6 0x43ac4eb4153825e072c0a9416d8286109c01580f702da182c70c416d82ee04bc0a1802b022a05b49298846828700ac07b81430c1611041158e15108a1884563402b825e000c01581b1037217dc0de8b0f13fa2dfc30581018a4e04020dec12f005606c40dc81bd0c1601e451141bd811203c44f6835b03a102260018089161e27f45bf8b910c1624fc47940898112182c03c812b144102262fb808913da21cc3fe90ea83732bb40d8c02b036206e40de837f025e0d6c07881d18f52343a0dec1b9025e06c40de81cb86fe070e2478b4e837b0dfc58a41b9805628040dc81b108824a020dcc12f005627ca0d8c02b025e06c4078830f00060d5c4828abc8363278c015c149005506be2128c54805700ac60d81af0c1600ac0d841b5a1c62e420d8d2b91fb106be0978b39005706bc5d0802b035e2c046ea8bce828f14ac11e402b828e06bc0d88ba100062fb4220802b065e2dc20d8cb01035f051c4b6860b0006069455e81671fb106963058621109a21c47ec4177825e2c52058c5b9016105b60f98b1e82cf108c2208e7e82cb04bc59c416395522c3c59b89a9162d057e7d78bda81132c3c59b80db0111056e0018b8282130f340844147828604bc0a38b1482a3438c5c58faf16fd050e55a812fa49649ec11a8342820b39bc6544101846e186a077c44f040e43243038105087205847b982d5083e41544bd8404818b1dd4025c3e721ad000e02580471d9e03141ae80030022014c0e58b38818b0d740018053088e012c0c080470eba48ec2bc86d51d9e03bc08081f3018a21141218e1523ae38941e58f8115c50406023857917e601fe03f8e2481df011c0258ecf17262b1c08f896d1741035e181861a809717d41ae8003030215d4025804721b6044402986090c32228c42780d703e62bb206bc04b008e436c563404b86ba000c0c085750022035c94f8f271146213c029804b03e62ce206bc35d0006014c0c0857501ae03bc6ea928c81df035c1ae800303024d0479340d786ba000c0c085750216014c2238609006a2e4a066c409235d016e17581971431012e1ae800300222c52001c04b008e000c11a8ecf156a03bc19982350096016c0a88b1480b7012c11a8b38809703bc1998047000615e402d84410096011c0018ecf0c1605dc301875d2476035c2d180cd2256213443882b6819b182c066812f0c31035e228856f0ada19bc29d81010f42483c37740cd912e38540ad8b8880b7011c0018579008e000c7678aed0bee011c001923b0eba10cc301804b17260594767860b02ee016c30c85a30ade15b47fc85eb0a764c9c959922f1ef9016e44b8e1500b62b7c7128ae680b722643ee88971c2a182c2a2835d008e072421682130422035c0668163045608a402d814302be1f8c1dc8989032e264a0b2c32f01dd058e2228bf28097011c025800281df000c3ae804702ee03bc1f483931eb2475c207841306a60d4412d8101016a478a097c5f7158d000e02390db046a000c58a860b00062b1c32d8b93174204bc7ec415b9c4a2e72097c00306120dfc5cb896502d9000e32d8003025e08d455a412f825e08d4001814682a70ab44f84151846a051e1568b4e825f08d459c80038cb6000a08bd3410c31000e001811715ea10942f9818b1601045e5768003822e000c1568c288007045c1848047025e16942d6837f088217dc305912b18b62114423815b02a638543ee8e0704564bc40c6800301ee269419289b0825f10b42fb8ef6822f182c0958c1a822302f457d410b973a16945cb4109832e0932083c34f0dd203240b140ef8cb60d1a064c20b0841011e023835d006e0cac038c35d006e011c0138071065a03ba038c35d006e011c16780711082179c2f687111efa045c3698773035d01c61ae803708a24d0c013804704e605441ae8037019218242fa8107112e38540388a551c4a075c51b89c9009229f2023c35d006e196c02341078c12002c0a34055804e03ba023c04706ba457401b40478866002c0a8835d006e183c013810908920d3c023820520f6443486481b110aa4a1c2e3812f0216059c16a80250506079c6b5877d0dde0d9c3388db1231e35641e583e3052e069452240478212009c1ae803702ca18240da80470796021422e8847109a1f744388fd906f9011e3ae834f089210cc02380550476452c13d81070222082c20e81bd00360c9a0dac1650c12009c2fa800b021205441ae80370c1e4a1c2e3861918fa22643ee81c300aa0f2c0d24055869e10cc72e81b108920c5496390710eb601520d2c609004e29a40059287010a1174212884d1dee21c42f981ea8217002c943802702160694548860b088206e2084c027001605440e88165036a295408492f308824a0452141d182a241ec0e841b5804e17d40b2860914aa186444b88a31c2a213c0388e25036907460059287004e074452a85f503ba075e220844514f10746013800b02160694548860b070606e20e1ca3321c6291a02ac43300aa107a0c9c99711310596013800b1536069451e82ad14c5018e2628d8e80ab10cc02a806282a30d7411a8036828f101c30c4037830205fc0088037004e021421f81470f4615d452a81131d1e29fc9438151152d051e0c08037023e15d43d4812e806f009c077803680e329347128a78806f009c550801102fe060401b802700e22a2452a896d1485)) (q (ReplayFast.packedGroup 6 0x16942d1818d185e0534743406d80a6007406f8bcf12da2eea029c00d00a62c7c00e85f71672109c03681170c1201d40a58b4e80eb00340c7803480db003401a8053163e2ce421f801d084e04bc06f80b918b621340ae8871168602c40448b4880d711341f2813a80a701dc072806c806b00d400e805301be308c292823d180d014e01a927b167900d6006832b006900fe222844117e500d600e85f7001a037c01a807506ba01ac02985a9088e0bac0c68197007e04cc5f94075806a182c00e80df0bee003403a8bbb18362f6c223852b0142186c60788971c2a08a40c6813f17e6389460a8f1d0ee200ec1aa4075803a00d406f8075028e2fb203ac01d084e00d430580df0bee003403a85a90b5a02540738147180a1524426851f2551039e09f851f022a30a204acbcf17862f242958c3d0c36119c5d84075806a00fc00e403581be007400680e706ba01ac04a80750c122ce4092803481cf074c06f801d0bee07fc006842724f62d3c58f8b27024a14ac08a845b18b6175c2ec8609108a211c0a7815d16921f7443580e7168616e42188b2f01960d2c41d82cb086e06242388e65214e1402097c095164d039e7148b49187a2d0a06fc339001901d62d48117164d00760068339025e00340738435043205841d9807501be0072097caed160204bc0a185f50c16108c006832b15a6052e2928114828749ec55a412f825e2c02099c3e5089a04cc41c412f825e2b7209fc4370c0605e423f8437027d04be097860b1fb2228c427814302fe11741e585f50a4a04541fd8441112e3854114818d104e003408b8e2515c60d3c099815682870cac0064133827205640b9412f801a025455a410787ca041a095c20903ed046e0bf8ba4806f0d7401b411786ba0602029c35d00a5037e06f82d0804f072401341158f4a0a32087c41908c903ee1b68798812f1e94543409586560042009c5a3002501a621580238be60574011405f93b2017c552402b8c164bfc7d740238c16064c30c400d80d22e4c0958003005601a4011800d012e02540978045021d02562a281c90bea182c5118bdb0606306c06a861b0db6226444e8095103e1f6c52d82e7026604dc07d8250812f00ac0068545004601a409781c900062ce45118bdb008a025c60d810f8bea043a04bc5f50c16186444e87c11132207c214852701aa1b6c1748a5b012a0b9c3918559080213143b482ea801b008c034802b025e025c59c860b0bea000c511852700be186c5dd8899103e21ac32d84390c0e2f6c214852701aa4a342fa82051836114436d82e90a0e0b2c27792450019025e0158003022a025c0348023025e17d459c8a230606303c60d860b01aa186c36d814b1f8e0714603409780d217d409780230056000c022810f012d045621c8607022d043e59c8a2317b6149c02f8bbb06624be45b14097800604bc0158069004610e42fa820501ba186444e87db1132207c44b8e15005e2ce45118bdb0606306c71280d500be10a436d82e917e62eec7e381330596113437880f71efa0eec1934023805642b4034802b21921b0c0a780cb0046046c6078115180d008e01590c90d86087c04b828f00d2043c36180cb2192053c60781150046301a087c069021e050c60340238932008c273410f800601a401590ad21921b0c10f80cb251a2f6c2148c1b036e043c5dd414380d200ac85690c90d86053c0658115181d04ae097806916710376304860b1665025629284d11fb101a604a80dd0c1601a42fa812b02ce186c2938a00812b00ac06e8069215a17d409584230286046c04a8ef68287108c0858ef6825701a40ad40dd82ee01a609583570bea10940c580dd00d200ac1198a30825703742fa8425005604bc3038439028627cc06a8527025606e20a1c1c313e504ae423884d10d621c430d85d70a0e1b543d4878c81bb00ac2fa8069084a000c85690c9221a1b0c0a780cb01ba087c284812b0316046c0a18151035e147c60e41518882182c2fa8115184605446298929108a168c70a822b01ee15520a8c3d906762d9a0a1cbe3022a2f7a095c02b21921b0c03480cb029e42b4097811b1686045459e411ba1921b0c10f8097215a0a3c08d41158bea147c23985ad022a226430a85d70baa0a8a08ac86b10f24d72044c60908bd01a601590ad01121094015828f0bea062c08a802f00d230ba08ac5f5084a02240c5802b0872000c3038115022f0c8c3d490112206019477f41159dee02a62d28c28811304bc5a4812f00564a7c2fa86090c32228c427812f0006181c21c8089164e15240f989f3163e2cbc2478017169d02260f98b2712b62c7c1978b0a80d33bdc2d1822d0d86432410f8097004613b2015c02b011203c43d481051a1d00ae01580f70286054c044811502ca04ac305860302060c8c3d4837517263bfc03481170d3a1a442d180d9015213aa095c60b000606c40a841178bee045a044c153028600ac07b812f011204540b1860b0256111c11588010fba06d4015812f0286054c044811502c6182c07b812b088e17dc292859a82572ddc0958bb882cb050c0b241b18fe638541158447177505b62fa805e82a72bb40a1c02b01ee050c0a9860b088208ac40087dd21c6050c0a9837f02da28020a9c12f02da050c078815313ce034c19e4153825e050c0b684270bee054c0d887dd108e06e632d80b88363) (ReplayFast.packedGroup 6 0x1dc03f827301ea1bc45d08c0500ea45745e74021a2ba18242ba801900ee1e8c01c920700fe01543d2852d0042180c49c809d1725015630480190f4600e4903807f0bee01dc02a89390c06149c47980a92605015600c87a30072481c03f80f50de201dc5d091010fe6209c5e78c1b059a10fc92340398f4639243d1801903b601dc00f8055005e09cc74380390f4a2eec5f48b928073306c5e78c05084600e202ac07b0032076c03b857500aa149c2fa80830f4a2eec48f802901963d6c9464083979e247c01480cb1eb602a203dc7a31c92006403f807b03b501fe58087a515d901ee03b88f30fe638549a5812c80ef007c045407588860d2c21581ff2202034416687f30ff241e441388210bbe1de43bd8ee706220b8c07b80f901fa08e41388231048e06340a240418bea00a42d28be9158100663d18cb30f46236c00c801f144600643d180411c922eea020c7030612006400f8041005e126c08180910bea2ce42939297005101063d187a70816009c77f870306120064191835d003e15d4304803f1672048454488010fba01040ba869d252a05c410d91a30a3501062ba928d0bea027a00cc7a31966006400f87a30082236c50c4041803e00644f984410f460f3477f87630b2200bc1398233140211d44f140198f4632cc00f87a30f4e392477f843b089a1d8c00c8bb1163e0f342c8802f04e608cc5be847515a500663d187a70816113421d8eff0846007c00c802f04e608cc03a80f1020a0f346258c4f00f609b458a40198f460d742ba803f00ea0f3400c8041162a1b5423a90af156901d65978be9171101061e6801900562c5442380d5055100fe99986eb0e7e06843bb4039879a01ea018c42307b24cc2015c4232459007e03b80310f4a007c01f80310f4a01dc3d1805500ea2c0400f8c2f21f6076c2fa8e87180a10f4007802b0c0614e4094804106aa024c07d402b8c1630a40158faf031a1fcc3ee8e15113208ac07b8325034e0de461140318072007c3d18030807f2fb48ae8116806300c45ed40398f4601dc02a8075003e305487d81db0c160d747438c1b007e14945768e49001e2eec4d48b9300720d54607802b014206340528c0680ef007c3d18077037600c45f3407780ee007c3d181bb004e2a7403f8b490e0639240868339012a2f2457d8b9d03b22ffa03fce431c521d8c5ff84bd1e5501de00f87a303760434573927b1c920ce406e8b33176a2e34924819e8063392408b40218bee303c9468514803f457400f802100a9007e01887a5004201dc3d18bcf160249ec21f8b4f00fe301422680b70f3a020c3b18bed010a30a409e813f0daa007c5d040858bee18242d285331f5e05743f987f70fba385443f887b113208ac2be85510c2e03dc2448471094e39c46118d0b25c501fe01080310f4a49ec5a780771602109c5e787a31c4a200470a87dd108a3824160814f16e201fc6148e8f00322fb203fce2510061efc0cb92831cc22fb43b1843307d20d643cc403180fe008403b87a317762bb493d81db00622fcc05b808317b6021409f89a9172502162fb86090aea303c9468faf0fba2264042403180ee2bb42ba87a3088638940cb88010fba02c47478bdb00622d8c053813d15da17dc94a84370dca14940ba8cdb0e1a168c06c80eb0f3102c67128e15112e17dc3048575251a0216292861681070f941a7843303d21d6c900407f8042306a018c3cf088e00c2036c04714ee183c2e39287030a2a5c0ae8d38804301dc3d1808500fe02c40108e490f46020c059817f00da2ec2059c60300e6047c0418eff027a1d8c36a801f171216445c14021810a01fc3d18077016217dc22086090aea008419c810b01b6286c3f98e15033500863d188db0f4601dc05885f70882182419c81491dfe03dc3b1822b10021f7450d80db172e00845c440b18162020c08f8ae300322b72058c4410aea044457a87031dfe02543b1802115c501fe04280770f4601fc0588333177501fe041860317e601cc03f40b1888e15d49468c0f0e063bfc04a876300422fca04ac44d0f3d02163d18077010a02542ba924b01624a7c0418603023e2cbc0398b27087a02ca058ce49024a02c45a180830c06047c5978073164e02ce1cb8b1481632c7c304853301620ce458a40b18bee438c00f87f70fba1b5443d88990c2e13e42a787a70e9a102c3c44095a4962ad2042d24b167101de03b810d00a901de08687a300eb42341c3406da26e1642029d0b7219100f600e8085007a014c00e8047004e01b42fa807514ea06cc1958a5c80eb0ccc01e406d803a00f4199802703ea17d40598052807b00740238053004e01d401e806d14ea069452e406d8c16108c013806c807b01d4013801d021a00f203ac01d008e009c53b84230672014c3058027003a01b62fa8aa1029629ba01eca6f007a290a029c01d24f6050201ac03700222922011cfd916490076006832b0046037c60d805300da111c01a860b003a17dc0068fd90a4a225c44c859b1c2a1f7407b822924a206341928c151c4a2fcc09f806b02be303a011c023003a037c029806d0346109c2fb800d17da045c03b85a5185215e403a82f3180901de2238ef480eb15e40678c0507a62dc2011c01d00a625b400e842701be014c0368447006a00340118c050a92092c4238c2f0fba02c47d78c28804704fc61480230056))) (q (q (ReplayFast.packedGroup 6 0x44e496b400d8016007c00c8003230e00640058003008e0074006801f04e6010c00c800308a204740238021003a00247be8711004603dc01a40438c1200647ec40358032011c00e800304e62ce444c87dd112e38547128aed22764d3450a4023859e10bc19383290d3e346c2f68398804310bc1f280c9020e0d3c7e986e905dd003600580190006007c1028451023a011c0c3801d001210bc90b80b5006d002e00c803d00d22fb4005802f0c1200d400f8069001a00840218071230e006455284110045010e034801914260dfc56e400d8032009c0068a5d091e271a010c02700d229dc03482ab164e10e402180210196007c00580350882061c21c8205005e182400c813f006e03dc1948cd300a214b423440438556007c0c38439040a002c017803500d217d4037804913d614b402140498016006487880f7006f3df4388809c806b01a45ed401f803e009c035801900d200dc01a800d04e601b40bf801100ee019c03d8b4f003200341398609001210fc0248ab5026201e203dc019011101e60b7821b01c2032c90b889d11461f6c427813708ba01f41e58fbf04f20a1c12a841323061d5c07982810eee1e8203bc069006e00444f9406b80d200dc0088b26806f17d4034801102fe00a4139806d008201a40bf843f0c16225c70a8011005209cc114818d1c4a46bc451884f0032117422d83cb084e01c401b807713b6113441c806b0272056203bc8971c2a09cc71291af02622862038c069142501b6034801900da007401b8bda80db009c0348011167201b42fb806902fe288c00c80bb183501b6034817f002201b400c8aa902da2772036c0690022020c0348011010101a60138019007a01c40348019001600bc304806d001a29a44ea8079148501b60368423001600bc2fa8603003201cc020889911461f74427807712e601fa03bc019001600bc30180730082228c4278549010901b6005802f0c1217d400c8aed0202288a034c07100ee01a400c800b00f600340368a4280f7002c0178091249618246148303160202a403d4091801600bc30484230bea006438983030082045444c88a30fba213c076807f88ba0f648e38ad306522aea03bc01915122bb4607800d1f5e09cc3ee811880e30aac034c07700fe01a4301800b012217d40178073008222643ee80711602471c51840718c0601cc2fa800b005e010444c87dd0c12108c03891c7012501de03f80690c0600645448aed14462ce400685f70c1609cc0398c1b0a5a01dc30d407f80d2020c211801900160244017830b0c1202545a7810900fd0256034808301220c2c2fa8303001600bc30484230032010462a811511462c7c427845d07b20ca45854093801600bc3048423003227cc0848085827e2862041c01915122ce4006860b04e60c2c60d8fd900ef225c70a8e25027e2fca034c019001617d40178609010601a4211808500ee196c092845b1d12211c95291b9017901de5188b01015201da042c4230c1217d4389804111321f740388faf0862034c5154071956a01c44f1406980322bb459c8c0f251a01a2041c00b005e17d4042808101220c2c5508a3106062d3c05480430105020600c8a8901020c2c0064085801600bc30485f506ba00643898041112e228c70a884f0102152404280910872081405f8f7d0e22022c04e8b2f01ee44e2048c019001a29a452a835713a9022e7be876f0ee61c4421c82050c2202fc09581390652155c055809d016a19d40748700810b108c05c408180160c0c00c8a8914462ce4946800d02da010c5dd407f827e3012021c439040a02fc00c8f7d0e22027407b80430d8500ce1f38033083606a4872407780321044793400b8032002c004800c80e3110404b405582da2ce2020c6090032035a014c0190006003452e8a4917d2271a00fc03d0033007c014801903b64574008401f8f463924020801f003200a404289f30f4605fc038819d1d1e045c2fa929f0c12149c30b80551132471c40f8ab5061642bc58a86d5130901c600c8029010a2c9a020c085167200a602080770a4e01043d1801901023a3c00f80710bea00a43d284411852022c03f8131012230145d0818304e5022e02080770032034c48f808a8123010400c87a300ee0b745f490a9219a05fa014c0410f4600640408e8f0bea01dc00f80911726002494680290129024600c87a317d20252045d15d02fd02065f687a517b5010600c801f0f460c8c020800900e64ccc375802f0be2180c86a817f0116020400c806f013d022e3d180410dd64ccc191808b0103020437f82270f3101063d18e4900321e8c0bf809301223a3c0ce8117006e01040b7821b0196149c48f40418a4e17d49a58e15112e182c0208617019a042a048c01902fe024c5f48090812700640bf801f0f46022c0898117006e02847128801103e024c0b790af04361b540658a23003e437c5004093803205fc223808b0226045c00f819d0f463a3c95280a1226e024a050c01f143102760878202812b39240bf40939c4a065c4008a3f0fba078a048c0191705022e00c801f1425021600c87a30e0a004203dc37b1f5d01d61e6802a80ab1fcc3ee8e1511324d2c94f861680730b3483c40218c0a49ca00cc019003e1e8c03b8039240e01fc2fb802104e6234407b80550f4a14b445f8b9280ab00e400f80190f46481c010802f1d0e) (ReplayFast.packedGroup 6 0xa600781c90052001c05483ef006d01764688080809b09b40ef804c806f000407b80f11bb100a6022897b0e9a0a74035807f0106029c21290c9000e053c02e8080801f00040588029008a06440e4865b001e00dc04b400f8646088c00381cd038246b477f87a70e06003c2cb840b2426019201bc09f004e00dc03d40b18f520112047c4f30afe023a043c1ff084602c2012c087004902c606881e080930f541ed8090808f0aac92580b9220a234487d80b1016a03dc091804707a202bc3d180b707de002c052817d009202ee2948d7a808f024c0ea80468073022c0258069189e00e2051c0a32355021608d804d1f5e0212055c8470fba008c7d78018811b471c049402b8fea00aa03ac4270805018e21e82a0806f064403a808d04d500760aa8455003900ce026809f00c602640438007023605541ee80259a62330412c8e40803b0d2c0aa924e802702ec0374005817601bc0138013001600cc0028331007a0084213802512e621143d4801c804b004c89680aa803b02ac743802f002600440198331004238548d78e290069004e1e580ab0016009c0088033000a02bc01e87a3084e0a7c010827b00264664017800b015600440198035015e1104306801d004200944228e15227608a407b818d006d02ae01380aa8177002c1ed80b9804602de00380b580020042001c003232502ce0018af28003000c00040b18006097a057c00306bd02b600183208157000c62e40a980064672003c003000d029e001917a814b000c8b940a18006299204fc003140d02760018b7a8137000c58d4099800629b204bc003143d02560018bac8127000c570409180062f42045c00317e102260018a92810b000c5df408380062cb2040c003164501fe0018b3480fb000c5c0407b8006284203cc00314e501de0018be080e7000c5eb4071800629ea037c003153d01b60018b8680d7000c588406980062e3a033c00316b1018e0018b5680c3000c583405f80062d7a02dc00316c101560018ae880a7000c56d405180062ae2026c003159d012e0018bb68093000c57e404780063002022c0031861010e21688368083109c7c29236807b000c57f402580060d7c3d1845a801b003401788e9000b001400b800d005e081430386c306ce42b4012803d2022440c8248041035500f60028367004a3e7400b86c30872181c9698260804b003401790ad000a0d9c00b80251a3210e430392d31ed20c6a012c5bd20921d840e3854a802706b404d4005a19200940f681f1215a004c0df8003000a3082012c00d005e005c012803c80834cbc96980c3018d00f61198386804b432401e81e502c2443400b86c30872181c006802f040a1ea41a38099004a030c06085ef068611440628134807b43240b08017008a10e410287a9068e0b241a18e5d063209ec18e82c6802742b421c8607001a00bc2de8013202242bc88190490cda01942a587608027003401785bd21921ea400981ed2499004e006802f0b7a43240b0910d215a005c36184fd0186419c1478347015a07ec2c984e8800b00140098063041e12fc6f9403b80062e3c9328bd68067000c0304017802e180400685bb005d005e0088607002e000c019800d005e1274167843508a20c2c9228f7d18ba04d401d87710eda02941478557069240c419483ed1e3e378c6f384f91bd100ce001860700661e8c00b8a2e8067000c5e6800306160a6400580110d86032c6188b4d0a5203fc0198c5d0f8500ce18586c3001a00bc3ba844d00660d1200bc003002d003600690cb004d00de224827b009605ac01b400d8c4a003201bc791064d0036001800d17d500a60018c02803f000c5cf4017a1060d7a006c00d002e02bc0774017802200a400b800d08a2432432d801e802f01140058017006b000c5a64017800600347be860d084610e4303801706be1e8c2288575040a386407b803720e2107c1b382d5068e0f9c0b4831e805300a4006818700a63df2014c00d0aea196c09f808a801b18940068023004f000c0038a2e8047000c5f5400d8556003200fc6c30872181c1028484801b007c0018bcd001a007e777801e801b007c006801100062d3430384230c1a465c8d787a3100242bc841881f0daa000c4c28b9e803f007c312802180062f3200fc625000600345a684230c1a004400ec00306be1e8c8cb40198006309a008c003145d0036006804d001500361a1839d0017000c60c400985ae00ba001c00b00d20064006800300120cb400840098016196c034817f0042006400680030016002400e830b053e2ad200ec01902d90026034817f004210fc00f8019001a011c00e89f3003200340018047003a0024139800b0c1e047c2fa8e5300b50086034817f00320034023801d00320154511401fa67e002a006c00b00d200346398010801b006401e800d0cb6002a006c06902fe00340138028801b09cc304800b00d2006418587a9064601cc3758437034205d432d806f0be205fc30c805f112e38540e78069141a4d2c590400b803e002c00c8003230e00640058003008e003400f8451023a008400e82730652301401180190006010413940239146213c44b8e151c4a2cdc7898b08801b007c00580190006461c00c800b0006011c006801f08a20474010801d04e618240048f7d0e22008c07b8329006a01062fa8040806b225c4518e15109e)) (q (ReplayFast.packedGroup 5 0x62008c1c9002e0f6c001808080130024000c007024e00040178025006a002c2fd802280133cac00080030392340c00a801b11a1000601b81c9002200042ba8127003a0024886808e803b001c303910d011e0162008c223024e006400880070052001402283ef017500660058011000200f401280a723a5000e1558e290005003e389933f001d004e00e803c80030004005803d0022009c00280130032109c0118021087e115c4238087027e007a00cc011000a00f40058e490f46013c22e4013800a009c005803d002639243d180ab08b9004e0028027007a002c0118019084e3ebc01087dd0055000e001915d000608d40008003007a002c01a80131d3a211470a9245005e4ba4037400380264cfc01e800311a2002c0228001002203dc311401d82aa0072001c00b004a02dc016803d0006116442387dd000200440188033013201e40438faf014204fc04440338002004401e801d02aa41fc02185cd232e027409f80848063000400887dd013602047d78087168604fc0354017802e022c1e88072805710fc81640178092005a012c7a3015e02d200ec0070045005e03883cd00f1003e007806f016a049c0128007003a005c015802d805a01cc2138052805b108c2158054805702d40128007024e007400b802b005a02440398053238e1fd4031402d808a02d4012801d000e049c00b802b065a02b4018802d007900c6045808d012a1f744238030805b0d2c65687f30fba20c4423806300960e943b180e2805702b4033805f00a2016c0158cac803b001c01480ad07da0072014c1270019009600780b5004a049c1f4800d052200a40788365058a0ae416182af1a0a33dc65a8cf900ae1a0c01684cb1a0100b60168f151a8900a619b8044804b02d40228127000a001c0068337003b049c078836519f5003e05a800f008a00a400e830b0016011401f83db000e00040e483ef25a6347a00ec00f008a001c012801d0066014c03e809107aa19ea019c045003a00cc041809300da034403a85c3014a1e8c3824033808a00740008033158e0f6c0e4800701e2035467d8c4f18960fac198804c8067011400e83db03be007a00ec0070002022c034805500e610a40ff80d102aa0074106803b0fe60cc40788038804b072400380010066022c02a807307a2055419b83eb004a016a019c6eb000e00cc029808101220f5421e804102f601da019c32d014a065442387dd105a1ea499990830e9a180c04680b3033100a60078045006600a201fc29d000e0202019c30b0392001c1f78032806f011c01a4033800e10dc07b8001066e0cb4019805d006e1ea401f8efe806f011c04180a300c1) (q (ReplayFast.packedGroup 1 0x2c000806f004a02dc093800d007a00b400291748003049c000822300120052000c00b000e004400480010006432400480070392004c4d64015a192) (ReplayFast.packedGroup 0 0x31280b5001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29752 : (runProg 6 (evenMask 217) (s29752,get4 s29752 0) p29752).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h16 h38 h60 h80 h88 h96 h102 h103 h104 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s29752 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3462,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R Z4810 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1474 29),Z5698,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u109 Z2359 109)⟩,⟨⟨Z147,Z3718,Z147,Z147⟩,⟨Z972,(R Z5002 u96 96),Z972,Z972⟩,⟨(R Z1760 u102 102),(R (R Z6326 u16 16) u80 80),(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u49 Z2578 49)⟩,⟨⟨Z314,Z4134,Z314,Z314⟩,⟨(R u88 Z1137 88),(R (R Z5187 u60 60) u124 124),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u38 Z1945 38),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u38 Z1945 38),(R u38 Z1945 38)⟩,(R u103 Z2819 103)⟩,⟨⟨Z506,Z4442,Z506,Z506⟩,⟨Z1349,Z5438,Z1349,Z1349⟩,⟨Z2212,(R (R Z7439 u16 16) u80 80),Z2212,Z2212⟩,(R u126 Z3197 126)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3531,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z722,(R Z4855 u96 96),Z722,Z722⟩,⟨Z1500,(R (R Z5780 u60 60) u124 124),Z1500,Z1500⟩,Z2473⟩,⟨⟨Z181,Z3763,Z181,Z181⟩,⟨Z1004,(R (R Z5051 u60 60) u124 124),Z1004,Z1004⟩,⟨(R u103 Z1809 103),Z6535,(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u113 Z2617 113)⟩,⟨⟨(R u103 Z345 103),Z4194,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1186,(R Z5236 u96 96),Z1186,Z1186⟩,⟨(R u38 Z2042 38),(R (R Z7072 u16 16) u80 80),(R u38 Z2042 38),(R u38 Z2042 38)⟩,(R Z2865 u24 24)⟩,⟨⟨Z542,(R (R (R Z4543 u60 60) u96 96) u124 124),Z542,Z542⟩,⟨Z1380,(R (R Z5503 u60 60) u124 124),Z1380,Z1380⟩,⟨(R Z2241 u111 111),(R (R Z7460 u16 16) u80 80),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3595,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4917,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1556 29),Z5990,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2512 113)⟩,⟨⟨(R u65 Z226 65),Z3837,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1030,Z5095,Z1030,Z1030⟩,⟨Z1832,(R (R Z6782 u16 16) u80 80),Z1832,Z1832⟩,(R Z2679 u124 124)⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4243 u60 60) u124 124),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u88 Z1250 88),Z5294,(R u88 Z1250 88),(R u88 Z1250 88)⟩,⟨(R u109 Z2122 109),(R (R Z7294 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u113 Z2927 113)⟩,⟨⟨Z561,(R (R Z4712 u60 60) u124 124),Z561,Z561⟩,⟨Z1408,Z5568,Z1408,Z1408⟩,⟨Z2283,(R (R Z7478 u16 16) u80 80),Z2283,Z2283⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3645,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z928,(R Z4955 u96 96),Z928,Z928⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6238,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2531 49)⟩,⟨⟨Z281,Z4034,Z281,Z281⟩,⟨Z1114,Z5133,Z1114,Z1114⟩,⟨Z1864,Z6841,Z1864,Z1864⟩,(R u126 Z2762 126)⟩,⟨⟨Z486,Z4352,Z486,Z486⟩,⟨Z1315,(R Z5368 u96 96),Z1315,Z1315⟩,⟨Z2178,(R (R Z7409 u16 16) u80 80),Z2178,Z2178⟩,(R Z2996 u124 124)⟩,⟨⟨(R Z588 u16 16),Z4761,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1437 u60 60),Z5633,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u45 Z2312 45),Z7690,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3401⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3488,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4823 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1483 29),(R Z5732 u96 96),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u45 Z2383 45)⟩,⟨⟨Z159,Z3729,Z159,Z159⟩,⟨Z984,(R (R (R Z5009 u60 60) u96 96) u124 124),Z984,Z984⟩,⟨Z1765,(R (R Z6341 u16 16) u80 80),Z1765,Z1765⟩,(R u49 Z2589 49)⟩,⟨⟨Z328,(R Z4146 u96 96),Z328,Z328⟩,⟨Z1148,Z5204,Z1148,Z1148⟩,⟨(R u38 Z1949 38),(R (R Z6942 u16 16) u80 80),(R u38 Z1949 38),(R u38 Z1949 38)⟩,(R u127 Z2828 127)⟩,⟨⟨Z510,(R Z4469 u96 96),Z510,Z510⟩,⟨Z1354,(R (R Z5451 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2219,(R (R Z7443 u16 16) u80 80),Z2219,Z2219⟩,(R u126 (R Z3206 u125 125) 126)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3538,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z747 u16 16),(R (R Z4865 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1505 29),(R (R Z5847 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2490 49)⟩,⟨⟨Z185,Z3774,Z185,Z185⟩,⟨Z1017,(R Z5062 u96 96),Z1017,Z1017⟩,⟨Z1820,Z6546,Z1820,Z1820⟩,(R Z2650 u60 60)⟩,⟨⟨Z354,Z4206,Z354,Z354⟩,⟨(R u88 Z1228 88),(R Z5247 u96 96),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u38 Z2046 38),(R (R Z7077 u16 16) u80 80),(R u38 Z2046 38),(R u38 Z2046 38)⟩,Z2871⟩,⟨⟨Z546,(R (R Z4580 u60 60) u124 124),Z546,Z546⟩,⟨Z1388,(R (R Z5518 u60 60) u124 124),Z1388,Z1388⟩,⟨Z2247,(R (R (R Z7464 u16 16) u80 80) u104 104),Z2247,Z2247⟩,(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3616,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z901,Z4924,Z901,Z901⟩,⟨(R u93 Z1590 93),Z6022,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2516 113)⟩,⟨⟨Z244,Z3854,Z244,Z244⟩,⟨Z1039,Z5103,Z1039,Z1039⟩,⟨Z1836,(R (R Z6791 u16 16) u80 80),Z1836,Z1836⟩,(R u113 Z2708 113)⟩,⟨⟨(R u65 Z440 65),Z4266,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1254,(R (R Z5300 u60 60) u124 124),Z1254,Z1254⟩,⟨Z2151,(R (R Z7300 u16 16) u80 80),Z2151,Z2151⟩,(R u113 Z2939 113)⟩,⟨⟨Z565,Z4739,Z565,Z565⟩,⟨Z1412,(R (R Z5574 u60 60) u124 124),Z1412,Z1412⟩,⟨(R Z2293 u124 124),(R (R Z7483 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3671,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z933,(R (R Z4963 u60 60) u124 124),Z933,Z933⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6298 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2551 113)⟩,⟨⟨Z290,Z4062,Z290,Z290⟩,⟨(R Z1119 u24 24),(R Z5143 u96 96),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1868,(R Z6856 u104 104),Z1868,Z1868⟩,Z2773⟩,⟨⟨Z492,(R (R Z4359 u60 60) u124 124),Z492,Z492⟩,⟨Z1323,Z5398,Z1323,Z1323⟩,⟨Z2183,(R (R (R Z7415 u16 16) u80 80) u104 104),Z2183,Z2183⟩,(R (R Z3024 u60 60) u63 63)⟩,⟨⟨Z600,Z4770,Z600,Z600⟩,⟨Z1453,Z5643,Z1453,Z1453⟩,⟨(R u109 Z2322 109),Z7718,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3496,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z694 u16 16),Z4833,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1487 93),(R Z5738 u96 96),(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2449⟩,⟨⟨Z165,Z3737,Z165,Z165⟩,⟨Z989,Z5036,Z989,Z989⟩,⟨Z1789,Z6358,Z1789,Z1789⟩,(R u113 Z2603 113)⟩,⟨⟨(R u103 Z333 103),Z4172,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R Z1170 u24 24),Z5217,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u103 Z2019 103),Z6994,(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R u127 (R u103 Z2833 103) 127)⟩,⟨⟨Z518,(R Z4516 u96 96),Z518,Z518⟩,⟨Z1358,(R Z5460 u96 96),Z1358,Z1358⟩,⟨Z2229,(R (R Z7447 u16 16) u80 80),Z2229,Z2229⟩,(R u127 Z3242 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3572,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z772 u80 80) u111 111),(R (R Z4898 u60 60) u124 124),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u93 Z1532 93),(R (R Z5863 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2502 49)⟩,⟨⟨Z189,Z3800,Z189,Z189⟩,⟨(R u88 Z1021 88),Z5068,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1824,Z6630,Z1824,Z1824⟩,(R Z2654 u60 60)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4215,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u88 Z1234 88),(R Z5261 u96 96),(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨Z2083,(R (R Z7191 u16 16) u80 80),Z2083,Z2083⟩,(R u88 Z2879 88)⟩,⟨⟨Z551,(R (R Z4681 u60 60) u124 124),Z551,Z551⟩,⟨Z1395,(R (R Z5529 u60 60) u124 124),Z1395,Z1395⟩,⟨Z2257,(R (R Z7468 u16 16) u80 80),Z2257,Z2257⟩,Z3318⟩⟩,⟨⟨⟨Z88,Z3620,Z88,Z88⟩,⟨Z907,Z4931,Z907,Z907⟩,⟨(R u127 (R u93 Z1594 93) 127),Z6062,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,Z2522⟩,⟨⟨Z261,Z3861,Z261,Z261⟩,⟨(R u93 Z1076 93),Z5111,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1847,Z6799,Z1847,Z1847⟩,(R u113 Z2720 113)⟩,⟨⟨Z465,Z4298,Z465,Z465⟩,⟨(R u93 Z1286 93),Z5313,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2158,(R (R Z7398 u16 16) u80 80),Z2158,Z2158⟩,(R Z2970 u60 60)⟩,⟨⟨Z573,Z4745,Z573,Z573⟩,⟨Z1416,Z5593,Z1416,Z1416⟩,⟨(R u45 Z2299 45),(R (R Z7488 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3677,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z954,Z4981,Z954,Z954⟩,⟨Z1712,(R (R Z6309 u16 16) u80 80),Z1712,Z1712⟩,(R u113 Z2555 113)⟩,⟨⟨(R Z297 u102 102),Z4094,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u88 Z1125 88),(R (R Z5154 u60 60) u124 124),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6902 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2787⟩,⟨⟨Z498,(R Z4378 u96 96),Z498,Z498⟩,⟨Z1330,(R (R Z5412 u60 60) u124 124),Z1330,Z1330⟩,⟨Z2187,(R (R Z7419 u16 16) u80 80),Z2187,Z2187⟩,(R u127 Z3042 127)⟩,⟨⟨Z607,Z4780,Z607,Z607⟩,⟨(R Z1463 u124 124),(R Z5658 u96 96),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2329,(R Z7742 u104 104),Z2329,Z2329⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3503,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z718 u80 80),(R (R Z4846 u60 60) u124 124),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1493 93),(R (R (R Z5744 u60 60) u96 96) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R Z2458 u16 16)⟩,⟨⟨Z175,Z3759,Z175,Z175⟩,⟨Z997,Z5042,Z997,Z997⟩,⟨(R u103 Z1798 103),Z6426,(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u113 Z2613 113)⟩,⟨⟨(R u103 Z341 103),(R (R Z4178 u60 60) u124 124),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u88 Z1179 88),Z5229,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R (R (R u103 Z2027 103) u104 104) u111 111),Z7057,(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R u103 Z2027 103) u104 104) u111 111)⟩,Z2852⟩,⟨⟨Z533,(R Z4537 u96 96),Z533,Z533⟩,⟨Z1368,Z5494,Z1368,Z1368⟩,⟨(R Z2236 u111 111),(R (R Z7452 u16 16) u80 80),(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3582,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4910 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z5971 u16 16) u80 80),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,(R u113 Z2508 113)⟩,⟨⟨Z193,Z3823,Z193,Z193⟩,⟨(R u88 Z1026 88),Z5083,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1828,(R (R Z6749 u16 16) u80 80),Z1828,Z1828⟩,(R Z2675 u124 124)⟩,⟨⟨Z380,Z4238,Z380,Z380⟩,⟨(R u88 Z1243 88),(R (R (R Z5265 u60 60) u96 96) u124 124),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R u109 Z2110 109),(R (R Z7195 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2893⟩,⟨⟨Z557,(R (R Z4699 u60 60) u124 124),Z557,Z557⟩,⟨Z1403,(R Z5538 u96 96),Z1403,Z1403⟩,⟨Z2272,(R (R Z7473 u16 16) u80 80),Z2272,Z2272⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3639,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z923,Z4947,Z923,Z923⟩,⟨(R Z1629 u16 16),Z6114,(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u49 Z2526 49)⟩,⟨⟨(R u38 Z265 38),Z3881,(R u38 Z265 38),(R u38 Z265 38)⟩,⟨(R u93 Z1088 93),Z5121,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1854,Z6832,Z1854,Z1854⟩,(R u38 Z2746 38)⟩,⟨⟨Z475,(R Z4326 u96 96),Z475,Z475⟩,⟨(R u93 Z1299 93),Z5347,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2171,(R (R Z7404 u16 16) u80 80),Z2171,Z2171⟩,(R u126 Z2989 126)⟩,⟨⟨Z580,Z4755,Z580,Z580⟩,⟨Z1424,(R Z5604 u96 96),Z1424,Z1424⟩,⟨(R u45 Z2304 45),Z7516,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3708,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z962,(R Z4991 u96 96),Z962,Z962⟩,⟨Z1752,(R (R Z6315 u16 16) u80 80),Z1752,Z1752⟩,Z2574⟩,⟨⟨Z303,Z4123,Z303,Z303⟩,⟨(R u88 Z1132 88),Z5179,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u38 Z1936 38),(R (R Z6933 u16 16) u80 80),(R u38 Z1936 38),(R u38 Z1936 38)⟩,(R Z2810 u39 39)⟩,⟨⟨Z502,Z4406,Z502,Z502⟩,⟨Z1343,Z5424,Z1343,Z1343⟩,⟨Z2198,(R (R Z7435 u16 16) u80 80),Z2198,Z2198⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R Z614 u80 80),(R Z4788 u96 96),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1469 29),(R (R Z5690 u60 60) u124 124),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 (R u38 Z2334 38) 45),(R Z7770 u104 104),(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3463,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4814,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1475 29),(R (R Z5699 u60 60) u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u126 (R u109 Z2361 109) 126)⟩,⟨⟨Z148,Z3719,Z148,Z148⟩,⟨Z979,(R Z5005 u96 96),Z979,Z979⟩,⟨(R Z1761 u102 102),(R (R Z6330 u16 16) u80 80),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u49 Z2579 49)⟩,⟨⟨Z317,Z4138,Z317,Z317⟩,⟨Z1139,Z5194,Z1139,Z1139⟩,⟨(R u38 Z1946 38),(R (R Z6939 u16 16) u80 80),(R u38 Z1946 38),(R u38 Z1946 38)⟩,(R u127 (R u103 Z2821 103) 127)⟩,⟨⟨Z507,Z4450,Z507,Z507⟩,⟨Z1350,(R (R Z5440 u60 60) u124 124),Z1350,Z1350⟩,⟨Z2214,(R (R Z7440 u16 16) u80 80),Z2214,Z2214⟩,(R u126 Z3198 126)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3533,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z724,(R (R (R Z4856 u60 60) u96 96) u124 124),Z724,Z724⟩,⟨(R u29 Z1501 29),(R (R Z5783 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R (R (R Z2483 u80 80) u104 104) u111 111)⟩,⟨⟨Z182,Z3764,Z182,Z182⟩,⟨Z1005,Z5058,Z1005,Z1005⟩,⟨Z1815,(R Z6538 u104 104),Z1815,Z1815⟩,Z2628⟩,⟨⟨(R u103 Z346 103),Z4196,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1190,Z5242,Z1190,Z1190⟩,⟨(R u38 Z2043 38),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u38 Z2043 38),(R u38 Z2043 38)⟩,(R Z2866 u24 24)⟩,⟨⟨Z543,(R (R (R Z4544 u60 60) u96 96) u124 124),Z543,Z543⟩,⟨Z1381,(R Z5510 u96 96),Z1381,Z1381⟩,⟨Z2242,(R (R (R Z7461 u16 16) u80 80) u104 104),Z2242,Z2242⟩,Z3264⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3613,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z883,(R (R Z4918 u60 60) u124 124),Z883,Z883⟩,⟨(R u29 Z1564 29),Z6002,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2513 113)⟩,⟨⟨(R u65 Z227 65),Z3843,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1032 88),Z5096,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1833,(R (R (R Z6785 u16 16) u80 80) u104 104),Z1833,Z1833⟩,(R Z2680 u124 124)⟩,⟨⟨(R u1 Z408 1),Z4254,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R u88 Z1251 88) u96 96),(R (R Z5295 u60 60) u124 124),(R (R u88 Z1251 88) u96 96),(R (R u88 Z1251 88) u96 96)⟩,⟨Z2133,(R (R Z7296 u16 16) u80 80),Z2133,Z2133⟩,(R u113 Z2928 113)⟩,⟨⟨Z562,Z4733,Z562,Z562⟩,⟨Z1409,(R (R Z5569 u60 60) u124 124),Z1409,Z1409⟩,⟨Z2286,(R (R Z7479 u16 16) u80 80),Z2286,Z2286⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3647,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z930,Z4960,Z930,Z930⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6270,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2532 49)⟩,⟨⟨Z284,(R (R Z4038 u60 60) u124 124),Z284,Z284⟩,⟨(R Z1116 u24 24),(R (R Z5135 u60 60) u124 124),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1865 u104 104),Z6842,(R Z1865 u104 104),(R Z1865 u104 104)⟩,Z2764⟩,⟨⟨Z488,Z4354,Z488,Z488⟩,⟨Z1316,(R (R (R Z5370 u60 60) u96 96) u124 124),Z1316,Z1316⟩,⟨Z2179,(R (R Z7410 u16 16) u80 80),Z2179,Z2179⟩,Z2999⟩,⟨⟨(R Z590 u16 16),(R (R Z4765 u60 60) u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1441,(R (R Z5635 u60 60) u124 124),Z1441,Z1441⟩,⟨(R u109 Z2314 109),Z7691,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3489,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4826,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1484 93),(R Z5733 u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u45 Z2386 45)⟩,⟨⟨Z162,Z3732,Z162,Z162⟩,⟨Z985,Z5014,Z985,Z985⟩,⟨(R Z1786 u39 39),(R (R Z6342 u16 16) u80 80),(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R u49 Z2590 49)⟩,⟨⟨(R u103 Z330 103),Z4162,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1160,(R (R Z5205 u60 60) u124 124),Z1160,Z1160⟩,⟨(R u38 Z1950 38),(R (R Z6943 u16 16) u80 80),(R u38 Z1950 38),(R u38 Z1950 38)⟩,(R u103 Z2829 103)⟩,⟨⟨Z511,(R Z4470 u96 96),Z511,Z511⟩,⟨Z1355,(R Z5457 u96 96),Z1355,Z1355⟩,⟨Z2223,(R (R Z7444 u16 16) u80 80),Z2223,Z2223⟩,(R u126 (R Z3207 u125 125) 126)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3540,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z748 u16 16),(R (R Z4886 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1506 29),Z5853,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2496 49)⟩,⟨⟨Z186,Z3793,Z186,Z186⟩,⟨Z1018,Z5063,Z1018,Z1018⟩,⟨Z1821,Z6574,Z1821,Z1821⟩,Z2651⟩,⟨⟨Z357,(R Z4210 u96 96),Z357,Z357⟩,⟨(R u88 Z1230 88),Z5252,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z2047,(R (R Z7080 u16 16) u80 80),Z2047,Z2047⟩,(R u88 Z2873 88)⟩,⟨⟨Z547,Z4655,Z547,Z547⟩,⟨Z1389,(R Z5521 u96 96),Z1389,Z1389⟩,⟨Z2249,(R (R (R Z7465 u16 16) u80 80) u104 104),Z2249,Z2249⟩,(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3617,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z904,Z4925,Z904,Z904⟩,⟨(R u93 Z1591 93),(R (R Z6041 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2517 113)⟩,⟨⟨Z247,Z3855,Z247,Z247⟩,⟨Z1042,(R Z5104 u96 96),Z1042,Z1042⟩,⟨Z1837,(R (R Z6792 u16 16) u80 80),Z1837,Z1837⟩,(R u113 Z2713 113)⟩,⟨⟨(R u65 Z446 65),(R Z4270 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1255 29),Z5303,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2152,(R (R Z7303 u16 16) u80 80),Z2152,Z2152⟩,(R Z2942 u125 125)⟩,⟨⟨Z567,(R Z4740 u96 96),Z567,Z567⟩,⟨Z1413,Z5577,Z1413,Z1413⟩,⟨(R Z2294 u124 124),(R (R Z7484 u16 16) u80 80),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3672,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z934,(R Z4968 u96 96),Z934,Z934⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6299 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2552 113)⟩,⟨⟨Z294,Z4070,Z294,Z294⟩,⟨(R Z1121 u24 24),(R Z5144 u96 96),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1869 u104 104),(R Z6857 u104 104),(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u126 Z2775 126)⟩,⟨⟨Z495,(R (R Z4360 u60 60) u124 124),Z495,Z495⟩,⟨Z1325,Z5403,Z1325,Z1325⟩,⟨Z2184,(R (R Z7416 u16 16) u80 80),Z2184,Z2184⟩,(R Z3025 u63 63)⟩,⟨⟨Z601,Z4771,Z601,Z601⟩,⟨(R Z1460 u96 96),(R (R Z5644 u60 60) u124 124),(R Z1460 u96 96),(R Z1460 u96 96)⟩,⟨(R u109 Z2324 109),(R Z7733 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3498,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z695 u16 16),(R (R Z4835 u60 60) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1489 93),(R Z5739 u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,Z2452⟩,⟨⟨Z166,Z3741,Z166,Z166⟩,⟨Z991,Z5037,Z991,Z991⟩,⟨(R Z1791 u39 39),Z6362,(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u113 Z2604 113)⟩,⟨⟨(R u103 Z335 103),Z4174,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R Z1172 u24 24),Z5218,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z2022 103),(R Z7009 u104 104),(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2840⟩,⟨⟨Z519,(R Z4529 u96 96),Z519,Z519⟩,⟨Z1359,(R (R (R Z5461 u60 60) u96 96) u124 124),Z1359,Z1359⟩,⟨Z2230,(R (R Z7448 u16 16) u80 80),Z2230,Z2230⟩,(R u127 Z3244 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3574,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z773 u80 80) u111 111),Z4904,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5962,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,(R u49 Z2505 49)⟩,⟨⟨Z190,Z3810,Z190,Z190⟩,⟨(R u88 Z1022 88),Z5069,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1825,Z6666,Z1825,Z1825⟩,Z2660⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4227,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u88 Z1237 88),(R Z5262 u96 96),(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨(R u45 Z2084 45),(R (R Z7192 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u88 Z2881 88)⟩,⟨⟨Z554,(R (R Z4683 u60 60) u124 124),Z554,Z554⟩,⟨Z1396,(R Z5535 u96 96),Z1396,Z1396⟩,⟨Z2260,(R (R Z7469 u16 16) u80 80),Z2260,Z2260⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3632,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z908,Z4932,Z908,Z908⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z6070 u104 104),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R u49 Z2523 49)⟩,⟨⟨(R u38 Z262 38),Z3866,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u93 Z1077 93),(R (R Z5112 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1848,Z6800,Z1848,Z1848⟩,(R Z2731 u125 125)⟩,⟨⟨Z466,(R (R Z4302 u60 60) u124 124),Z466,Z466⟩,⟨(R u93 Z1287 93),Z5328,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2159,(R (R Z7400 u16 16) u80 80),Z2159,Z2159⟩,(R Z2971 u62 62)⟩,⟨⟨Z574,Z4747,Z574,Z574⟩,⟨Z1418,(R (R Z5595 u60 60) u124 124),Z1418,Z1418⟩,⟨(R u45 Z2300 45),Z7490,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3679,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z957,Z4986,Z957,Z957⟩,⟨(R u38 Z1723 38),(R (R Z6310 u16 16) u80 80),(R u38 Z1723 38),(R u38 Z1723 38)⟩,(R u113 Z2556 113)⟩,⟨⟨(R Z298 u102 102),(R (R Z4110 u60 60) u124 124),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1127,Z5173,Z1127,Z1127⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6907,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2791⟩,⟨⟨Z499,(R Z4380 u96 96),Z499,Z499⟩,⟨Z1335,Z5418,Z1335,Z1335⟩,⟨Z2188,(R (R Z7421 u16 16) u80 80),Z2188,Z2188⟩,(R u127 Z3043 127)⟩,⟨⟨Z611,(R (R Z4781 u60 60) u124 124),Z611,Z611⟩,⟨(R (R Z1464 u96 96) u124 124),(R (R (R Z5660 u60 60) u96 96) u124 124),(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,⟨(R u45 Z2330 45),Z7748,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3505,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z719 u80 80),(R Z4849 u96 96),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1494 93),(R (R (R Z5747 u60 60) u96 96) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R Z2459 u16 16)⟩,⟨⟨Z176,Z3760,Z176,Z176⟩,⟨Z998,Z5043,Z998,Z998⟩,⟨Z1799,Z6510,Z1799,Z1799⟩,(R u113 Z2614 113)⟩,⟨⟨(R u103 Z342 103),(R (R Z4179 u60 60) u124 124),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u88 Z1180 88),Z5230,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R Z7068 u16 16) u80 80),(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R (R u103 Z2028 103) u104 104) u111 111)⟩,Z2857⟩,⟨⟨Z536,(R Z4538 u96 96),Z536,Z536⟩,⟨Z1369,Z5495,Z1369,Z1369⟩,⟨(R Z2237 u111 111),(R (R (R Z7453 u16 16) u80 80) u104 104),(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3589,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4911,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1553,Z5974,Z1553,Z1553⟩,(R u113 Z2509 113)⟩,⟨⟨Z194,Z3825,Z194,Z194⟩,⟨(R u88 Z1027 88),(R (R Z5085 u60 60) u124 124),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1829,(R (R Z6764 u16 16) u80 80),Z1829,Z1829⟩,(R Z2676 u124 124)⟩,⟨⟨(R u88 Z382 88),Z4239,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u88 Z1246 88),Z5273,(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨(R u109 Z2115 109),(R (R Z7199 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u49 Z2895 49)⟩,⟨⟨Z558,(R (R Z4700 u60 60) u124 124),Z558,Z558⟩,⟨Z1404,(R (R (R Z5539 u60 60) u96 96) u124 124),Z1404,Z1404⟩,⟨Z2275,(R (R Z7474 u16 16) u80 80),Z2275,Z2275⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3641,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z924,(R (R Z4949 u60 60) u124 124),Z924,Z924⟩,⟨(R (R Z1630 u16 16) u24 24),Z6146,(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,(R u49 Z2528 49)⟩,⟨⟨(R u38 Z267 38),Z3888,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1091,Z5122,Z1091,Z1091⟩,⟨Z1858,Z6833,Z1858,Z1858⟩,(R u38 Z2750 38)⟩,⟨⟨Z477,(R Z4328 u96 96),Z477,Z477⟩,⟨Z1304,(R (R Z5349 u60 60) u124 124),Z1304,Z1304⟩,⟨Z2173,(R (R Z7405 u16 16) u80 80),Z2173,Z2173⟩,(R u126 Z2990 126)⟩,⟨⟨Z581,Z4756,Z581,Z581⟩,⟨Z1425,(R (R (R Z5605 u60 60) u96 96) u124 124),Z1425,Z1425⟩,⟨(R u45 Z2305 45),Z7581,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3395⟩⟩,⟨⟨⟨Z139,Z3710,Z139,Z139⟩,⟨Z967,Z4997,Z967,Z967⟩,⟨Z1753,(R (R (R Z6318 u16 16) u80 80) u104 104),Z1753,Z1753⟩,Z2575⟩,⟨⟨Z305,Z4126,Z305,Z305⟩,⟨(R u88 Z1133 88),(R (R Z5180 u60 60) u124 124),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u38 Z1937 38),(R (R Z6935 u16 16) u80 80),(R u38 Z1937 38),(R u38 Z1937 38)⟩,(R u127 Z2815 127)⟩,⟨⟨Z503,(R (R Z4410 u60 60) u124 124),Z503,Z503⟩,⟨Z1344,Z5426,Z1344,Z1344⟩,⟨Z2199,(R (R (R Z7436 u16 16) u80 80) u104 104),Z2199,Z2199⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R Z616 u80 80),Z4789,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1470 29),Z5693,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2336 45),(R Z7797 u104 104),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3464,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u109 (R u93 Z654 93) 109),(R Z4815 u96 96),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1476 29),(R (R Z5702 u60 60) u124 124),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u109 Z2362 109)⟩,⟨⟨Z152,Z3724,Z152,Z152⟩,⟨Z982,(R Z5006 u96 96),Z982,Z982⟩,⟨Z1762,(R (R Z6331 u16 16) u80 80),Z1762,Z1762⟩,(R u49 Z2587 49)⟩,⟨⟨(R Z322 u39 39),Z4142,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1140,(R Z5197 u96 96),Z1140,Z1140⟩,⟨(R u38 Z1947 38),(R (R Z6940 u16 16) u80 80),(R u38 Z1947 38),(R u38 Z1947 38)⟩,(R u127 Z2822 127)⟩,⟨⟨Z508,(R (R Z4458 u60 60) u124 124),Z508,Z508⟩,⟨Z1352,Z5448,Z1352,Z1352⟩,⟨Z2217,(R (R Z7441 u16 16) u80 80),Z2217,Z2217⟩,(R u126 Z3200 126)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3534,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z745 u16 16),Z4861,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1502 29),(R (R Z5840 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R (R (R Z2485 u80 80) u104 104) u111 111)⟩,⟨⟨Z183,Z3767,Z183,Z183⟩,⟨Z1009,Z5060,Z1009,Z1009⟩,⟨Z1818,(R Z6539 u104 104),Z1818,Z1818⟩,Z2647⟩,⟨⟨Z347,Z4198,Z347,Z347⟩,⟨Z1193,Z5243,Z1193,Z1193⟩,⟨(R u38 Z2044 38),(R (R Z7075 u16 16) u80 80),(R u38 Z2044 38),(R u38 Z2044 38)⟩,Z2867⟩,⟨⟨Z544,(R (R Z4577 u60 60) u124 124),Z544,Z544⟩,⟨Z1382,Z5516,Z1382,Z1382⟩,⟨Z2243,(R (R (R Z7462 u16 16) u80 80) u104 104),Z2243,Z2243⟩,Z3284⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3614,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z894,Z4921,Z894,Z894⟩,⟨(R u29 Z1565 29),Z6006,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2514 113)⟩,⟨⟨(R u65 Z232 65),Z3847,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1033 88),Z5097,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1834,(R (R Z6786 u16 16) u80 80),Z1834,Z1834⟩,Z2681⟩,⟨⟨Z429,Z4258,Z429,Z429⟩,⟨(R (R u88 Z1252 88) u96 96),Z5298,(R (R u88 Z1252 88) u96 96),(R (R u88 Z1252 88) u96 96)⟩,⟨Z2136,(R (R Z7298 u16 16) u80 80),Z2136,Z2136⟩,(R u113 Z2933 113)⟩,⟨⟨Z563,Z4736,Z563,Z563⟩,⟨Z1410,Z5572,Z1410,Z1410⟩,⟨(R Z2289 u124 124),(R (R Z7481 u16 16) u80 80),(R Z2289 u124 124),(R Z2289 u124 124)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3649,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z931,Z4961,Z931,Z931⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6294 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2549 113)⟩,⟨⟨Z285,(R (R Z4039 u60 60) u124 124),Z285,Z285⟩,⟨(R Z1117 u24 24),(R Z5141 u96 96),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1866 u104 104),(R Z6848 u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u126 Z2769 126)⟩,⟨⟨Z489,(R (R Z4357 u60 60) u124 124),Z489,Z489⟩,⟨Z1321,Z5378,Z1321,Z1321⟩,⟨Z2180,(R (R Z7412 u16 16) u80 80),Z2180,Z2180⟩,(R (R Z3022 u60 60) u63 63)⟩,⟨⟨Z593,Z4768,Z593,Z593⟩,⟨Z1442,Z5638,Z1442,Z1442⟩,⟨(R u109 Z2315 109),Z7698,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3493,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z692 u16 16),(R Z4827 u96 96),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1485 93),(R Z5734 u96 96),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u45 Z2395 45)⟩,⟨⟨Z163,Z3733,Z163,Z163⟩,⟨Z986,Z5017,Z986,Z986⟩,⟨(R Z1787 u39 39),(R (R Z6343 u16 16) u80 80),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u49 Z2591 49)⟩,⟨⟨Z331,Z4170,Z331,Z331⟩,⟨Z1167,Z5209,Z1167,Z1167⟩,⟨(R u103 Z2015 103),(R (R Z6944 u16 16) u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u127 (R u103 Z2830 103) 127)⟩,⟨⟨Z512,(R (R Z4502 u60 60) u124 124),Z512,Z512⟩,⟨Z1356,(R Z5458 u96 96),Z1356,Z1356⟩,⟨Z2224,(R (R (R Z7445 u16 16) u80 80) u104 104),Z2224,Z2224⟩,(R u126 (R Z3208 u125 125) 126)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3564,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z767,(R (R Z4891 u60 60) u124 124),Z767,Z767⟩,⟨(R u29 Z1508 29),(R (R Z5854 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2497 49)⟩,⟨⟨Z187,Z3794,Z187,Z187⟩,⟨Z1019,Z5066,Z1019,Z1019⟩,⟨Z1822,Z6578,Z1822,Z1822⟩,(R Z2652 u60 60)⟩,⟨⟨Z360,(R Z4212 u96 96),Z360,Z360⟩,⟨(R u88 Z1231 88),Z5253,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z2050,(R (R Z7081 u16 16) u80 80),Z2050,Z2050⟩,(R u88 Z2875 88)⟩,⟨⟨Z548,(R (R Z4662 u60 60) u124 124),Z548,Z548⟩,⟨Z1391,Z5527,Z1391,Z1391⟩,⟨Z2253,(R (R (R Z7466 u16 16) u80 80) u104 104),Z2253,Z2253⟩,(R u126 Z3304 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3618,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z905,(R Z4926 u96 96),Z905,Z905⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z6042 u16 16) u80 80),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u113 Z2519 113)⟩,⟨⟨Z255,Z3856,Z255,Z255⟩,⟨(R u29 Z1044 29),Z5109,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1838,Z6793,Z1838,Z1838⟩,(R u113 Z2714 113)⟩,⟨⟨Z455,Z4275,Z455,Z455⟩,⟨(R u29 Z1261 29),(R (R Z5304 u60 60) u124 124),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2156,(R (R Z7305 u16 16) u80 80),Z2156,Z2156⟩,Z2946⟩,⟨⟨Z568,Z4741,Z568,Z568⟩,⟨Z1414,(R (R Z5578 u60 60) u124 124),Z1414,Z1414⟩,⟨(R u45 Z2297 45),(R (R Z7485 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3674,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z936,Z4974,Z936,Z936⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6306 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2553 113)⟩,⟨⟨(R Z295 u102 102),Z4074,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u88 Z1122 88),(R (R (R Z5145 u60 60) u96 96) u124 124),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R Z1870 u104 104),Z6863,(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R u126 Z2778 126)⟩,⟨⟨Z496,Z4370,Z496,Z496⟩,⟨Z1327,(R (R Z5405 u60 60) u124 124),Z1327,Z1327⟩,⟨Z2185,(R (R Z7417 u16 16) u80 80),Z2185,Z2185⟩,(R u127 Z3037 127)⟩,⟨⟨Z605,(R Z4773 u96 96),Z605,Z605⟩,⟨(R (R Z1461 u96 96) u124 124),(R (R Z5647 u60 60) u124 124),(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,⟨(R u109 Z2326 109),Z7734,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3500,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z714,(R Z4838 u96 96),Z714,Z714⟩,⟨(R u93 Z1490 93),(R (R (R Z5740 u60 60) u96 96) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2456⟩,⟨⟨Z167,Z3756,Z167,Z167⟩,⟨Z992,Z5038,Z992,Z992⟩,⟨(R u103 Z1796 103),Z6378,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u113 Z2605 113)⟩,⟨⟨(R u103 Z336 103),Z4175,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u88 Z1175 88),(R (R Z5219 u60 60) u124 124),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R (R (R u103 Z2024 103) u104 104) u111 111),Z7017,(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R (R u103 Z2024 103) u104 104) u111 111)⟩,Z2841⟩,⟨⟨Z522,(R Z4534 u96 96),Z522,Z522⟩,⟨Z1360,(R (R Z5470 u60 60) u124 124),Z1360,Z1360⟩,⟨Z2231,(R (R Z7450 u16 16) u80 80),Z2231,Z2231⟩,(R u127 Z3246 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3575,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z774 u80 80) u111 111),Z4906,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u93 Z1534 93),Z5966,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2506 113)⟩,⟨⟨Z191,Z3818,Z191,Z191⟩,⟨Z1023,(R (R Z5070 u60 60) u124 124),Z1023,Z1023⟩,⟨Z1826,(R (R Z6716 u16 16) u80 80),Z1826,Z1826⟩,Z2670⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4230,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u88 Z1239 88),(R Z5263 u96 96),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R u45 Z2095 45),(R (R Z7193 u16 16) u80 80),(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R u88 Z2884 88)⟩,⟨⟨Z555,(R (R Z4697 u60 60) u124 124),Z555,Z555⟩,⟨Z1401,(R Z5536 u96 96),Z1401,Z1401⟩,⟨(R Z2266 u60 60),(R (R Z7470 u16 16) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3633,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z920,(R (R Z4934 u60 60) u124 124),Z920,Z920⟩,⟨Z1619,Z6078,Z1619,Z1619⟩,(R u49 Z2524 49)⟩,⟨⟨(R u38 Z263 38),Z3868,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u93 Z1082 93),(R Z5116 u96 96),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1852,Z6807,Z1852,Z1852⟩,Z2734⟩,⟨⟨Z471,Z4314,Z471,Z471⟩,⟨(R u93 Z1292 93),Z5333,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2164,(R (R Z7401 u16 16) u80 80),Z2164,Z2164⟩,(R u126 Z2978 126)⟩,⟨⟨Z575,(R (R Z4748 u60 60) u124 124),Z575,Z575⟩,⟨Z1419,(R Z5602 u96 96),Z1419,Z1419⟩,⟨(R u45 Z2302 45),Z7495,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3691,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z959,Z4987,Z959,Z959⟩,⟨(R u38 Z1730 38),(R (R Z6311 u16 16) u80 80),(R u38 Z1730 38),(R u38 Z1730 38)⟩,(R u113 Z2557 113)⟩,⟨⟨(R Z299 u102 102),(R (R Z4111 u60 60) u124 124),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1128,(R (R Z5175 u60 60) u124 124),Z1128,Z1128⟩,⟨(R u38 Z1925 38),(R (R Z6917 u16 16) u80 80),(R u38 Z1925 38),(R u38 Z1925 38)⟩,Z2794⟩,⟨⟨Z500,Z4384,Z500,Z500⟩,⟨Z1341,Z5419,Z1341,Z1341⟩,⟨Z2189,(R (R Z7422 u16 16) u80 80),Z2189,Z2189⟩,(R u127 Z3044 127)⟩,⟨⟨(R Z612 u80 80),Z4786,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1465 u96 96) u124 124),(R (R Z5669 u60 60) u124 124),(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,⟨(R u45 (R u38 Z2331 38) 45),Z7749,(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3506,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z720 u80 80),(R Z4852 u96 96),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1496 93),(R (R Z5771 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R Z2460 u16 16)⟩,⟨⟨Z178,Z3761,Z178,Z178⟩,⟨Z999,(R (R Z5044 u60 60) u124 124),Z999,Z999⟩,⟨Z1800,Z6533,Z1800,Z1800⟩,(R u113 Z2615 113)⟩,⟨⟨Z343,(R (R Z4180 u60 60) u124 124),Z343,Z343⟩,⟨(R u88 Z1181 88),Z5231,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R (R u103 Z2029 103) u111 111),(R (R Z7069 u16 16) u80 80),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,(R Z2862 u24 24)⟩,⟨⟨Z539,(R Z4540 u96 96),Z539,Z539⟩,⟨Z1370,(R (R Z5496 u60 60) u124 124),Z1370,Z1370⟩,⟨(R Z2238 u111 111),(R (R Z7454 u16 16) u80 80),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3591,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4915,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1554 29),Z5978,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2510 113)⟩,⟨⟨(R u1 Z195 1),Z3829,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1028 88),Z5089,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1830,(R (R Z6779 u16 16) u80 80),Z1830,Z1830⟩,Z2677⟩,⟨⟨(R u88 Z385 88),Z4240,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R (R u88 Z1248 88) u96 96),(R (R Z5274 u60 60) u124 124),(R (R u88 Z1248 88) u96 96),(R (R u88 Z1248 88) u96 96)⟩,⟨(R u109 Z2116 109),(R (R Z7200 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2916⟩,⟨⟨Z559,(R (R Z4710 u60 60) u124 124),Z559,Z559⟩,⟨Z1406,(R (R Z5548 u60 60) u124 124),Z1406,Z1406⟩,⟨Z2277,(R (R Z7475 u16 16) u80 80),Z2277,Z2277⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3642,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z926,Z4953,Z926,Z926⟩,⟨(R (R Z1631 u16 16) u24 24),(R (R Z6174 u16 16) u80 80),(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,(R u49 Z2529 49)⟩,⟨⟨Z275,Z3996,Z275,Z275⟩,⟨Z1095,(R (R Z5124 u60 60) u124 124),Z1095,Z1095⟩,⟨Z1859,Z6839,Z1859,Z1859⟩,(R u38 Z2753 38)⟩,⟨⟨Z478,Z4343,Z478,Z478⟩,⟨Z1307,Z5353,Z1307,Z1307⟩,⟨Z2176,(R (R Z7406 u16 16) u80 80),Z2176,Z2176⟩,(R u126 Z2991 126)⟩,⟨⟨Z585,(R Z4757 u96 96),Z585,Z585⟩,⟨Z1427,Z5610,Z1427,Z1427⟩,⟨(R u45 Z2306 45),Z7582,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3397⟩⟩,⟨⟨⟨Z141,Z3712,Z141,Z141⟩,⟨Z970,Z4998,Z970,Z970⟩,⟨Z1754,(R (R Z6322 u16 16) u80 80),Z1754,Z1754⟩,(R u49 Z2576 49)⟩,⟨⟨Z306,Z4130,Z306,Z306⟩,⟨(R u88 Z1134 88),Z5183,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u38 Z1940 38),(R (R Z6936 u16 16) u80 80),(R u38 Z1940 38),(R u38 Z1940 38)⟩,(R u103 Z2816 103)⟩,⟨⟨Z504,Z4422,Z504,Z504⟩,⟨Z1347,(R (R Z5428 u60 60) u124 124),Z1347,Z1347⟩,⟨Z2210,(R (R Z7437 u16 16) u80 80),Z2210,Z2210⟩,(R u126 Z3195 126)⟩,⟨⟨(R Z617 u80 80),(R Z4802 u96 96),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1471 29),Z5694,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 (R u38 Z2338 38) 45),(R Z7798 u104 104),(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3467,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4821,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1477 29),(R (R (R Z5714 u60 60) u96 96) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u126 (R u109 Z2365 109) 126)⟩,⟨⟨Z158,Z3725,Z158,Z158⟩,⟨Z983,(R Z5007 u96 96),Z983,Z983⟩,⟨(R Z1763 u102 102),(R (R Z6334 u16 16) u80 80),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u49 Z2588 49)⟩,⟨⟨(R Z323 u39 39),Z4143,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1146,Z5203,Z1146,Z1146⟩,⟨(R u38 Z1948 38),(R (R Z6941 u16 16) u80 80),(R u38 Z1948 38),(R u38 Z1948 38)⟩,(R u127 (R u103 Z2827 103) 127)⟩,⟨⟨Z509,(R (R Z4459 u60 60) u124 124),Z509,Z509⟩,⟨Z1353,Z5449,Z1353,Z1353⟩,⟨Z2218,(R (R Z7442 u16 16) u80 80),Z2218,Z2218⟩,(R u126 (R Z3205 u125 125) 126)⟩⟩,⟨⟨⟨Z35,Z3536,Z35,Z35⟩,⟨(R Z746 u16 16),Z4864,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1503 29),(R (R Z5844 u60 60) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R (R (R Z2486 u80 80) u104 104) u111 111)⟩,⟨⟨Z184,Z3773,Z184,Z184⟩,⟨(R u88 Z1016 88),Z5061,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1819,Z6542,Z1819,Z1819⟩,(R Z2649 u60 60)⟩,⟨⟨Z353,Z4202,Z353,Z353⟩,⟨Z1200,(R (R Z5244 u60 60) u124 124),Z1200,Z1200⟩,⟨(R u38 Z2045 38),(R (R Z7076 u16 16) u80 80),(R u38 Z2045 38),(R u38 Z2045 38)⟩,(R u88 Z2870 88)⟩,⟨⟨Z545,(R (R Z4579 u60 60) u124 124),Z545,Z545⟩,⟨Z1383,Z5517,Z1383,Z1383⟩,⟨Z2246,(R (R (R Z7463 u16 16) u80 80) u104 104),Z2246,Z2246⟩,(R (R (R Z3285 u60 60) u62 62) u63 63)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3615,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z900,Z4922,Z900,Z900⟩,⟨(R u29 Z1567 29),Z6018,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2515 113)⟩,⟨⟨(R u65 Z233 65),Z3850,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1034 88),(R (R Z5099 u60 60) u124 124),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1835,(R (R Z6787 u16 16) u80 80),Z1835,Z1835⟩,(R u49 Z2682 49)⟩,⟨⟨(R u65 Z434 65),Z4262,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R u88 Z1253 88) u96 96),Z5299,(R (R u88 Z1253 88) u96 96),(R (R u88 Z1253 88) u96 96)⟩,⟨Z2150,(R (R (R Z7299 u16 16) u80 80) u104 104),Z2150,Z2150⟩,(R u113 Z2934 113)⟩,⟨⟨Z564,Z4738,Z564,Z564⟩,⟨Z1411,Z5573,Z1411,Z1411⟩,⟨(R Z2291 u124 124),(R (R Z7482 u16 16) u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3651,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z932,Z4962,Z932,Z932⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6295 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2550 113)⟩,⟨⟨Z287,Z4050,Z287,Z287⟩,⟨(R Z1118 u24 24),(R Z5142 u96 96),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1867 u104 104),Z6849,(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u126 Z2771 126)⟩,⟨⟨Z491,(R (R Z4358 u60 60) u124 124),Z491,Z491⟩,⟨Z1322,(R (R Z5379 u60 60) u124 124),Z1322,Z1322⟩,⟨Z2182,(R (R Z7413 u16 16) u80 80),Z2182,Z2182⟩,(R Z3023 u60 60)⟩,⟨⟨Z599,Z4769,Z599,Z599⟩,⟨Z1447,(R (R Z5640 u60 60) u124 124),Z1447,Z1447⟩,⟨(R u109 Z2317 109),(R Z7706 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3495,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z693 u16 16),Z4831,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1486 93),(R (R (R Z5735 u60 60) u96 96) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,Z2435⟩,⟨⟨Z164,Z3735,Z164,Z164⟩,⟨Z988,(R (R Z5018 u60 60) u124 124),Z988,Z988⟩,⟨(R Z1788 u39 39),Z6350,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u113 Z2602 113)⟩,⟨⟨Z332,Z4171,Z332,Z332⟩,⟨(R Z1169 u24 24),(R Z5211 u96 96),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u103 Z2016 103),(R (R Z6945 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u127 Z2831 127)⟩,⟨⟨Z515,(R (R Z4503 u60 60) u124 124),Z515,Z515⟩,⟨Z1357,(R Z5459 u96 96),Z1357,Z1357⟩,⟨Z2225,(R (R Z7446 u16 16) u80 80),Z2225,Z2225⟩,(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3566,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z771 u80 80),(R (R Z4895 u60 60) u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1531 93),(R (R Z5857 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2498 49)⟩,⟨⟨Z188,Z3799,Z188,Z188⟩,⟨(R u88 Z1020 88),Z5067,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1823,(R Z6606 u104 104),Z1823,Z1823⟩,(R Z2653 u60 60)⟩,⟨⟨Z366,Z4214,Z366,Z366⟩,⟨(R u88 Z1233 88),(R (R Z5255 u60 60) u124 124),(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨(R Z2055 u39 39),(R (R Z7189 u16 16) u80 80),(R Z2055 u39 39),(R Z2055 u39 39)⟩,Z2877⟩,⟨⟨Z550,(R (R Z4663 u60 60) u124 124),Z550,Z550⟩,⟨Z1394,Z5528,Z1394,Z1394⟩,⟨Z2255,(R (R (R Z7467 u16 16) u80 80) u104 104),Z2255,Z2255⟩,Z3317⟩⟩,⟨⟨⟨Z87,Z3619,Z87,Z87⟩,⟨Z906,Z4930,Z906,Z906⟩,⟨(R u93 Z1593 93),(R (R Z6043 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2521 113)⟩,⟨⟨(R u38 Z256 38),Z3857,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R u93 Z1070 93),Z5110,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1846,Z6795,Z1846,Z1846⟩,(R u113 Z2719 113)⟩,⟨⟨Z459,Z4294,Z459,Z459⟩,⟨(R u93 Z1281 93),(R (R Z5307 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2157,(R (R Z7306 u16 16) u80 80),Z2157,Z2157⟩,(R (R Z2968 u60 60) u62 62)⟩,⟨⟨Z569,Z4744,Z569,Z569⟩,⟨Z1415,(R (R Z5581 u60 60) u124 124),Z1415,Z1415⟩,⟨(R u45 Z2298 45),(R (R Z7486 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3675,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z941,(R (R Z4976 u60 60) u124 124),Z941,Z941⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6307 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2554 113)⟩,⟨⟨(R Z296 u102 102),(R Z4078 u96 96),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u88 Z1124 88),Z5150,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1871,(R (R Z6886 u16 16) u80 80),Z1871,Z1871⟩,(R Z2783 u102 102)⟩,⟨⟨Z497,Z4374,Z497,Z497⟩,⟨Z1328,(R (R Z5409 u60 60) u124 124),Z1328,Z1328⟩,⟨Z2186,(R (R Z7418 u16 16) u80 80),Z2186,Z2186⟩,(R u127 Z3038 127)⟩,⟨⟨Z606,Z4774,Z606,Z606⟩,⟨(R (R Z1462 u96 96) u124 124),(R Z5657 u96 96),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(R Z7741 u104 104),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3501,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z715,Z4845,Z715,Z715⟩,⟨(R u93 Z1491 93),(R Z5743 u96 96),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R Z2457 u16 16)⟩,⟨⟨Z172,Z3758,Z172,Z172⟩,⟨Z993,(R (R Z5039 u60 60) u124 124),Z993,Z993⟩,⟨(R u103 Z1797 103),Z6406,(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u113 Z2612 113)⟩,⟨⟨Z340,Z4176,Z340,Z340⟩,⟨(R u88 Z1177 88),(R Z5224 u96 96),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R Z7053 u16 16) u80 80),(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R u103 Z2025 103) u104 104) u111 111)⟩,Z2846⟩,⟨⟨Z531,(R Z4536 u96 96),Z531,Z531⟩,⟨Z1362,(R (R Z5491 u60 60) u124 124),Z1362,Z1362⟩,⟨Z2235,(R (R Z7451 u16 16) u80 80),Z2235,Z2235⟩,(R u127 Z3255 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3581,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4909,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5970 u16 16) u80 80),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R u113 Z2507 113)⟩,⟨⟨Z192,Z3821,Z192,Z192⟩,⟨Z1024,(R Z5077 u96 96),Z1024,Z1024⟩,⟨Z1827,(R (R Z6733 u16 16) u80 80),Z1827,Z1827⟩,Z2673⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4235,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u88 Z1240 88),(R Z5264 u96 96),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u45 Z2096 45),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R Z2887 u104 104)⟩,⟨⟨Z556,(R (R Z4698 u60 60) u124 124),Z556,Z556⟩,⟨Z1402,(R Z5537 u96 96),Z1402,Z1402⟩,⟨Z2270,(R (R Z7472 u16 16) u80 80),Z2270,Z2270⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3637,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z922,Z4942,Z922,Z922⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z6110 u16 16) u80 80),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u49 Z2525 49)⟩,⟨⟨Z264,Z3875,Z264,Z264⟩,⟨(R u93 Z1083 93),Z5117,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1853,Z6812,Z1853,Z1853⟩,(R u38 Z2737 38)⟩,⟨⟨Z472,Z4318,Z472,Z472⟩,⟨(R u93 Z1293 93),Z5335,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2170,(R (R (R Z7403 u16 16) u80 80) u104 104),Z2170,Z2170⟩,(R u126 Z2979 126)⟩,⟨⟨Z579,Z4751,Z579,Z579⟩,⟨Z1421,(R Z5603 u96 96),Z1421,Z1421⟩,⟨(R u45 Z2303 45),Z7515,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3707,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z960,(R (R Z4988 u60 60) u124 124),Z960,Z960⟩,⟨Z1736,(R (R Z6314 u16 16) u80 80),Z1736,Z1736⟩,(R u113 Z2558 113)⟩,⟨⟨Z300,Z4122,Z300,Z300⟩,⟨Z1131,Z5178,Z1131,Z1131⟩,⟨(R u38 Z1931 38),(R (R Z6932 u16 16) u80 80),(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R (R Z2808 u39 39) u63 63)⟩,⟨⟨Z501,Z4402,Z501,Z501⟩,⟨Z1342,(R Z5420 u96 96),Z1342,Z1342⟩,⟨Z2197,(R (R Z7434 u16 16) u80 80),Z2197,Z2197⟩,(R Z3049 u124 124)⟩,⟨⟨(R Z613 u80 80),Z4787,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1468 29),Z5688,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2333 45),(R Z7769 u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3528,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z721 u80 80),(R Z4854 u96 96),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5776 u60 60) u124 124),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R Z2461 u16 16)⟩,⟨⟨Z180,Z3762,Z180,Z180⟩,⟨Z1003,(R (R Z5048 u60 60) u124 124),Z1003,Z1003⟩,⟨(R u103 Z1808 103),Z6534,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u113 Z2616 113)⟩,⟨⟨(R u103 Z344 103),Z4190,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u88 Z1184 88),(R (R Z5232 u60 60) u124 124),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u38 Z2041 38),(R (R Z7071 u16 16) u80 80),(R u38 Z2041 38),(R u38 Z2041 38)⟩,(R Z2864 u24 24)⟩,⟨⟨Z541,(R (R (R Z4542 u60 60) u96 96) u124 124),Z541,Z541⟩,⟨Z1374,(R (R Z5500 u60 60) u124 124),Z1374,Z1374⟩,⟨(R Z2240 u111 111),(R (R Z7459 u16 16) u80 80),(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3594,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4916,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1555 29),Z5986,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2511 113)⟩,⟨⟨(R u65 Z221 65),Z3830,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1029,(R Z5091 u96 96),Z1029,Z1029⟩,⟨Z1831,(R (R Z6780 u16 16) u80 80),Z1831,Z1831⟩,(R Z2678 u124 124)⟩,⟨⟨(R u88 Z391 88),(R (R Z4242 u60 60) u124 124),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R (R u88 Z1249 88) u96 96),Z5293,(R (R u88 Z1249 88) u96 96),(R (R u88 Z1249 88) u96 96)⟩,⟨(R u109 Z2121 109),(R (R Z7201 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u113 Z2921 113)⟩,⟨⟨Z560,(R (R Z4711 u60 60) u124 124),Z560,Z560⟩,⟨Z1407,Z5567,Z1407,Z1407⟩,⟨Z2281,(R (R Z7477 u16 16) u80 80),Z2281,Z2281⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3644,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z927,Z4954,Z927,Z927⟩,⟨(R (R Z1632 u16 16) u24 24),(R (R Z6234 u16 16) u80 80),(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,(R u49 Z2530 49)⟩,⟨⟨Z276,(R Z4008 u96 96),Z276,Z276⟩,⟨Z1101,(R Z5127 u96 96),Z1101,Z1101⟩,⟨Z1860,(R Z6840 u104 104),Z1860,Z1860⟩,(R Z2756 u62 62)⟩,⟨⟨Z483,Z4350,Z483,Z483⟩,⟨Z1309,Z5358,Z1309,Z1309⟩,⟨Z2177,(R (R Z7407 u16 16) u80 80),Z2177,Z2177⟩,Z2992⟩,⟨⟨(R Z586 u16 16),Z4758,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1430,(R (R Z5614 u60 60) u124 124),Z1430,Z1430⟩,⟨(R u45 Z2307 45),Z7591,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3399⟩⟩,⟨⟨⟨Z146,Z3716,Z146,Z146⟩,⟨Z971,(R (R Z4999 u60 60) u124 124),Z971,Z971⟩,⟨(R Z1759 u102 102),(R (R Z6323 u16 16) u80 80),(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u49 Z2577 49)⟩,⟨⟨Z308,Z4132,Z308,Z308⟩,⟨(R u88 Z1135 88),(R (R Z5184 u60 60) u124 124),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u38 Z1943 38),(R (R Z6937 u16 16) u80 80),(R u38 Z1943 38),(R u38 Z1943 38)⟩,(R u127 Z2818 127)⟩,⟨⟨Z505,(R Z4426 u96 96),Z505,Z505⟩,⟨Z1348,(R Z5432 u96 96),Z1348,Z1348⟩,⟨Z2211,(R (R Z7438 u16 16) u80 80),Z2211,Z2211⟩,(R u126 Z3196 126)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4806,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1472 29),(R (R Z5695 u60 60) u124 124),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z7799 u104 104),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3460⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29752 ok29752)
