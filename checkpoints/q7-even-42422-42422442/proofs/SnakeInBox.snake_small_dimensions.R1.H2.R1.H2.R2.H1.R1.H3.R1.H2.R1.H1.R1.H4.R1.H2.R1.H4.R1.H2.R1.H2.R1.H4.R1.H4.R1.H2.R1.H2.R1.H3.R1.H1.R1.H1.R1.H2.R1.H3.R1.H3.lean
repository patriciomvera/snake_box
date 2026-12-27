import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s38998 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1148555359906676926) (lf 127552476479496) (lf 57349)) (node (lf 57728185999399) (lf 94568939372588) (lf 118761215164496) (lf 57728185999399)) (node (lf 47834058006599) (lf 8264898036627138740254) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047258181) (lf 1071941932861472780) (lf 7047258181) (lf 7047258181))) (node (node (lf 13355901063) (lf 3359035) (lf 135249460641806) (lf 13355901063)) (node (lf 1071961176664227982) (lf 131954482479182) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 13758980235) (lf 9371954888128416448552) (lf 13758980235) (lf 13758980235)) (node (lf 9150666052579048063176) (lf 16845553686) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1712269) (lf 3178869) (lf 9076545771971115532324) (lf 1712269)) (node (lf 101717107859607) (lf 138549740404776) (lf 101717107859607) (lf 101717107859607)) (node (lf 117112149942421) (lf 7896071253637961613364) (lf 117112149942421) (lf 117112149942421)) (node (lf 16175136976) (lf 936857584546742342) (lf 16175136976) (lf 16175136976))) (node (node (lf 1581213) (lf 15033720928) (lf 107764488110136) (lf 1581213)) (node (lf 12953559213) (lf 131954818023496) (lf 12953559213) (lf 12953559213)) (node (lf 1117015867454570696) (lf 9150666041026793046100) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 136905775440055) (lf 9002650693891923230728) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 1335431) (lf 3211529) (lf 7305649320498383061004) (lf 1335431)) (node (lf 128105521160359) (lf 1080959579020197934) (lf 130856380121176) (lf 128105521160359)) (node (lf 44535120453701) (lf 8855211866882985787432) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449944167) (lf 891797947900542990) (lf 7449944167) (lf 7449944167))) (node (node (lf 1138699) (lf 3342661) (lf 108861583835156) (lf 1138699)) (node (lf 3691421747) (lf 1117024662070427760) (lf 3691421747) (lf 3691421747)) (node (lf 61028331806791) (lf 7527091331768779194412) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129722466349) (lf 882796796832153638) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117108525670533) (lf 3383707) (lf 107763145932836) (lf 117108525670533)) (node (lf 66524816023607) (lf 98967723868206) (lf 66524816023607) (lf 66524816023607)) (node (lf 1540279456911376406) (lf 9298122883533751631926) (lf 1540279456911376406) (lf 1540279456911376406)) (node (lf 66528305913909) (lf 1044949473161969744) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 55528894341157) (lf 756694358065217564) (lf 9076843020541638803512) (lf 55528894341157)) (node (lf 8523341879) (lf 16912449614) (lf 8523341879) (lf 8523341879)) (node (lf 696397) (lf 738675560167014408) (lf 696397) (lf 696397)) (node (lf 66528440393833) (lf 6125057697579801018376) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 2483200005) (lf 3277079) (lf 118756651761676) (lf 2483200005)) (node (lf 11611234443) (lf 1116999922186387510) (lf 11611234443) (lf 11611234443)) (node (lf 57730333810761) (lf 7379562412976084877352) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040911015) (lf 747682760227078164) (lf 16040911015) (lf 16040911015))) (node (node (lf 10537246853) (lf 3490135) (lf 7305658333195195957270) (lf 10537246853)) (node (lf 93091568025198314593337364) (lf 116558702215196) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62128917192777) (lf 1135001672419491884) (lf 62128917192777) (lf 62128917192777)) (node (lf 110621361578709332567834670) (lf 16845684774) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 118208171532423) (lf 13087604776) (lf 9003056033251550101540) (lf 118208171532423)) (node (lf 136902151184565) (lf 12080234548) (lf 136902151184565) (lf 136902151184565)) (node (lf 8191327264458147414166) (lf 9150666030031676768320) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104933028021) (lf 14496784472) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 8412490009117514285188) (lf 774708756708950046) (lf 8781587035567761784900) (lf 8412490009117514285188)) (node (lf 4362575929) (lf 136355548954736) (lf 4362575929) (lf 4362575929)) (node (lf 123710025179345) (lf 85221278842888) (lf 123710025179345) (lf 123710025179345)) (node (lf 136905775456441) (lf 9002758780282980319240) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 2617319431) (lf 3227943) (lf 8781388847497343172622) (lf 2617319431)) (node (lf 846771849111306380) (lf 1117002669690388552) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128107132035269) (lf 9150503887250951602216) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803303) (lf 1130538756333289492) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9961593105864873598986) (lf 3211625) (lf 118757322850326) (lf 9961593105864873598986)) (node (lf 9002839869819446395028) (lf 123155906297886) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1080987069898653896) (lf 8855337970971087274030) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856946281) (lf 936856485035114564) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12684861589) (lf 13087801408) (lf 108862791794726) (lf 12684861589)) (node (lf 1564827) (lf 139650191573046) (lf 1564827) (lf 1564827)) (node (lf 12691900407449987498068) (lf 1080976068271784012) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 69827109511271) (lf 1130537662861443182) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 127005875364007) (lf 1080971124227833896) (lf 936857581392625734) (lf 127005875364007)) (node (lf 97926090784102505085681668) (lf 8265042150715703230492) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990885) (lf 747682759690207244) (lf 1990885) (lf 1990885)) (node (lf 2072701) (lf 7674737322161552801800) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 90119) (lf 3195139) (lf 9003083039456151584776) (lf 90119)) (node (lf 7046766629) (lf 1080958479508570156) (lf 1098992666073202768) (lf 7046766629)) (node (lf 98531217821732469624815622) (lf 8265006123018195828766) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693605) (lf 1107970729880502284) (lf 7315693605) (lf 7315693605))) (node (node (lf 1188972292462395396) (lf 3350935) (lf 7231862348601457147924) (lf 1188972292462395396)) (node (lf 7583686701) (lf 963886881576763476) (lf 7583686701) (lf 7583686701)) (node (lf 44535388872717) (lf 9372062974519473537064) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150666052579047833768) (lf 1130511269615927332) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1543675923) (lf 3342709) (lf 7969822192339821985828) (lf 1543675923)) (node (lf 135801968320663) (lf 100067101294636) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704470204565) (lf 8855392017465150701620) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662547) (lf 1130531063107223622) (lf 16443662547) (lf 16443662547))) (node (node (lf 123158188507292) (lf 16107462768) (lf 891813888537444408) (lf 123158188507292)) (node (lf 12685058205) (lf 116561923440716) (lf 12685058205) (lf 12685058205)) (node (lf 2056415) (lf 9150666042126304673878) (lf 2056415) (lf 2056415)) (node (lf 135805995245751) (lf 6789068426640514777096) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1597579) (lf 3326217) (lf 9002749775282748817420) (lf 1597579)) (node (lf 128104447385737) (lf 900818892459933748) (lf 15570141288) (lf 128104447385737)) (node (lf 48933703852103) (lf 7379481348182792060968) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986864231) (lf 1130522263255973902) (lf 7986864231) (lf 7986864231))) (node (node (lf 11476787339) (lf 3260743) (lf 118757188632596) (lf 11476787339)) (node (lf 12148170899) (lf 1144050657881211000) (lf 12148170899) (lf 12148170899)) (node (lf 1504262754050629702) (lf 7527172396562072010796) (lf 1504262754050629702) (lf 1504262754050629702)) (node (lf 1957999) (lf 1130517866820010022) (lf 1957999) (lf 1957999))) (node (node (lf 954848892909928580) (lf 3506559) (lf 8781541981979301953572) (lf 954848892909928580)) (node (lf 66524279119913) (lf 112161863598126) (lf 66524279119913) (lf 66524279119913)) (node (lf 135804250415315) (lf 7822320312737077985344) (lf 135804250415315) (lf 135804250415315)) (node (lf 112434676557187077582389300) (lf 1071971070926241872) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 88255274414891845003001860) (lf 878297595318222876) (lf 9076897063737167347768) (lf 88255274414891845003001860)) (node (lf 12953575607) (lf 136353669906516) (lf 12953575607) (lf 12953575607)) (node (lf 630813) (lf 828747552714588168) (lf 630813) (lf 630813)) (node (lf 66528440295481) (lf 8560027915313891016712) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 10000343173) (lf 3440927) (lf 134149814779916) (lf 10000343173)) (node (lf 15771984011) (lf 900827140743299136) (lf 15771984011) (lf 15771984011)) (node (lf 99135754527527676485877828) (lf 7822320299542938452008) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9076870068535266164902) (lf 1130511268542185492) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13758603405) (lf 3277145) (lf 7969822184643240591382) (lf 13758603405)) (node (lf 99517816152213) (lf 136349911810076) (lf 99517816152213) (lf 99517816152213)) (node (lf 12396716473473078771784) (lf 9298167914032467279916) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 140203907735783) (lf 1130517868027969592) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 963857191810515078) (lf 11678277678) (lf 11006738468) (lf 963857191810515078)) (node (lf 1116994424628740264) (lf 131953475846196) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 9076798001593970114710) (lf 8855355999663247949896) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664461525) (lf 1071984265065775208) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 30239724199943) (lf 900827138461597726) (lf 8560262135479863541828) (lf 30239724199943)) (node (lf 1597507) (lf 139654620758136) (lf 1597507) (lf 1597507)) (node (lf 123709958062288) (lf 1130537656016338952) (lf 123709958062288) (lf 123709958062288)) (node (lf 136905641107641) (lf 7674674271766769500168) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 4764852231) (lf 3162411) (lf 91268994875406) (lf 4764852231)) (node (lf 3154436111) (lf 1144024269602144328) (lf 3154436111) (lf 3154436111)) (node (lf 128106595131529) (lf 1008898681950814248) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835915945) (lf 1130504671606538262) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10671480967) (lf 3342697) (lf 10067214358) (lf 10671480967)) (node (lf 31339772698647) (lf 94569274638376) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309215443) (lf 1008901980485697582) (lf 16309215443) (lf 16309215443)) (node (lf 7584211049) (lf 1044942876092203076) (lf 7584211049) (lf 7584211049))) (node (node (lf 157234323775510) (lf 13691543628) (lf 114360350015526) (lf 157234323775510)) (node (lf 2056371) (lf 116561118134336) (lf 2056371) (lf 2056371)) (node (lf 119311441764553) (lf 8855446073854818779212) (lf 119311441764553) (lf 119311441764553)) (node (lf 69826975260759) (lf 1130538762775740532) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 8486285992611741450374) (lf 1144006675268616232) (lf 8560262136579375169606) (lf 8486285992611741450374)) (node (lf 117111747322053) (lf 954848888547295260) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990887) (lf 882790748511567884) (lf 1990887) (lf 1990887)) (node (lf 16980590780) (lf 9002902895471056437256) (lf 16980590780) (lf 16980590780))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 6051171644292049518604) (lf 77978150488493595035746308)) (node (lf 3825541129) (lf 1135014320024813612) (lf 134154378182736) (lf 3825541129)) (node (lf 127007083520135) (lf 6420241649148895789096) (lf 127007083520135) (lf 127007083520135)) (node (lf 16443580645) (lf 1130485979371716622) (lf 16443580645) (lf 16443580645))) (node (node (lf 1188989886728839174) (lf 3506497) (lf 9076536755975767752724) (lf 1188989886728839174)) (node (lf 4362444841) (lf 1144030866671910996) (lf 4362444841) (lf 4362444841)) (node (lf 114912724082829) (lf 8855220876281263800364) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943819) (lf 1044925283906158628) (lf 16040943819) (lf 16040943819))) (node (node (lf 14161207443) (lf 3342711) (lf 101166076067876) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 11543363628) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098995421161226388) (lf 9372080995515052818484) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2007157) (lf 1130534361642156102) (lf 2007157) (lf 2007157))) (node (node (lf 352291) (lf 16643981379) (lf 936849884811231288) (lf 352291)) (node (lf 16980091037) (lf 136353133035596) (lf 16980091037) (lf 16980091037)) (node (lf 1728667) (lf 9372063014101892137072) (lf 1728667) (lf 1728667)) (node (lf 135805189939383) (lf 8781316786604770230280) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1089541) (lf 3293453) (lf 828739304498331660) (lf 1089541)) (node (lf 1044928033423917192) (lf 954870335466537012) (lf 15972810860) (lf 1044928033423917192)) (node (lf 48933166964745) (lf 7084360464600666636328) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986798631) (lf 137998239629326) (lf 7986798631) (lf 7986798631))) (node (node (lf 42334217805837) (lf 3440975) (lf 6125057705276382412822) (lf 42334217805837)) (node (lf 16308920467) (lf 94568469331996) (lf 16308920467) (lf 16308920467)) (node (lf 53331750412365) (lf 7822338316140471222316) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826572574767) (lf 91269867864102) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 954862087519248516) (lf 131954482479139) (lf 114360215797796) (lf 954862087519248516)) (node (lf 11511308769138242388008) (lf 131953073193006) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 135804250415255) (lf 8265060184905422045248) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104933028083) (lf 13959913552) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 125905692598437) (lf 900827138327379996) (lf 7969885260326791331908) (lf 125905692598437)) (node (lf 12819292335) (lf 131955757547606) (lf 12819292335) (lf 12819292335)) (node (lf 15101321375) (lf 891797947497889800) (lf 15101321375) (lf 15101321375)) (node (lf 66528305946681) (lf 90169080578056) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 11074117765) (lf 3178789) (lf 82472901722126) (lf 11074117765)) (node (lf 7315234853) (lf 1080969474624847936) (lf 7315234853) (lf 7315234853)) (node (lf 110514274869385) (lf 9150485872852442087464) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642313) (lf 1130522263658627092) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 112711552966797) (lf 3490145) (lf 7674728322658879438870) (lf 112711552966797)) (node (lf 134702859493557) (lf 94568603549726) (lf 134702859493557) (lf 134702859493557)) (node (lf 14027432137) (lf 7896026214343152943150) (lf 14027432137) (lf 14027432137)) (node (lf 140203773452463) (lf 1071957876786708536) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7896026205551422750854) (lf 12080930868) (lf 135250937036836) (lf 7896026205551422750854)) (node (lf 1414164371881738282) (lf 109963377180726) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 66526426882133) (lf 8855401035659521736776) (lf 66526426882133) (lf 66526426882133)) (node (lf 9298276040563618513108) (lf 15570526312) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 88859811120682653817520134) (lf 900812295390167080) (lf 127556503011396) (lf 88859811120682653817520134)) (node (lf 1630403) (lf 7379454319987958022172) (lf 1630403) (lf 1630403)) (node (lf 827427) (lf 16845438984) (lf 827427) (lf 827427)) (node (lf 1121531563521802424) (lf 7305793433487435923464) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 9597689991) (lf 3309873) (lf 936826795067047950) (lf 9597689991)) (node (lf 96218744414351) (lf 1008918479804039244) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107668906121) (lf 9150539916047970631720) (lf 128107668906121) (lf 128107668906121)) (node (lf 132506789388457) (lf 1130517865746268182) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9597722761) (lf 3244397) (lf 6789149506826970382372) (lf 9597722761)) (node (lf 93694038668630720082395158) (lf 105564391079976) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1744981) (lf 8855446057362144362542) (lf 1744981) (lf 1744981)) (node (lf 7584194641) (lf 1071964473856475204) (lf 7584194641) (lf 7584194641))) (node (node (lf 14966579343) (lf 639043) (lf 127554489745446) (lf 14966579343)) (node (lf 9224227824150015983770) (lf 136352327729216) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 136903762043081) (lf 1080981565829988430) (lf 136903762043081) (lf 136903762043081)) (node (lf 113038991888536552793096246) (lf 6051162634893771505672) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 2751782949) (lf 810742501865848876) (lf 127556637229126) (lf 2751782949)) (node (lf 117111747289221) (lf 9371900838335818137628) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925315) (lf 936833944040112140) (lf 1925315) (lf 1925315)) (node (lf 210015244697662) (lf 936823496532164616) (lf 210015244697662) (lf 210015244697662))))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 82472767504396) (lf 1335429)) (node (lf 101716168335525) (lf 900827139535339566) (lf 9076843038133824847960) (lf 101716168335525)) (node (lf 1035937878814244998) (lf 774711500119310376) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443547813) (lf 828747553117241358) (lf 16443547813) (lf 16443547813))) (node (node (lf 11342520453) (lf 3195205) (lf 101165002326036) (lf 11342520453)) (node (lf 1369155862459154472) (lf 1135024766928781398) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 936861435992506508) (lf 8855247897879028072492) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 68726792478797) (lf 11007123492) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10182981059645083369476) (lf 3219847) (lf 882795694166409252) (lf 10182981059645083369476)) (node (lf 35737953558581) (lf 131952938975276) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106488855) (lf 9371846809433940754486) (lf 48934106488855) (lf 48934106488855)) (node (lf 68727329415221) (lf 13288824902) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1466531) (lf 16913031292) (lf 9002983986652628320312) (lf 1466531)) (node (lf 4362592287) (lf 14362001486) (lf 4362592287) (lf 4362592287)) (node (lf 794709) (lf 698139315229851656) (lf 794709) (lf 794709)) (node (lf 9150697582724241866934) (lf 7674521149379438624776) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 4630585349) (lf 3326223) (lf 7969930265536739541004) (lf 4630585349)) (node (lf 1400875) (lf 1144021519816441908) (lf 135255903092846) (lf 1400875)) (node (lf 44535120437257) (lf 9297969753449839362088) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257863) (lf 1130538755930636302) (lf 15638257863) (lf 15638257863))) (node (node (lf 9887797121271134789636) (lf 3244369) (lf 7969732112650693017622) (lf 9887797121271134789636)) (node (lf 64325255864357) (lf 105563585773596) (lf 64325255864357) (lf 64325255864357)) (node (lf 62128917192783) (lf 9298077842039919706156) (lf 62128917192783) (lf 62128917192783)) (node (lf 61030076637231) (lf 1098969578946330662) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 47832447049751) (lf 10940039198) (lf 9076770951952484466724) (lf 47832447049751)) (node (lf 106115288719529) (lf 100067638165556) (lf 106115288719529) (lf 106115288719529)) (node (lf 122609976533143) (lf 9298113881832055013440) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104664576181) (lf 138003205685336) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 99517413499013) (lf 1080971123422527516) (lf 108864805060676) (lf 99517413499013)) (node (lf 17114325167) (lf 131956428636256) (lf 17114325167) (lf 17114325167)) (node (lf 1144037465621446814) (lf 972862740790706184) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 136905775554793) (lf 7674593206973476683784) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 13221798021) (lf 3309861) (lf 7305649321597894688782) (lf 13221798021)) (node (lf 846771849111306380) (lf 109964249645128) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128107668906183) (lf 7822338313941447966760) (lf 128107668906183) (lf 128107668906183)) (node (lf 108807456308923179341512744) (lf 137998642282516) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 43433863667727) (lf 3195235) (lf 7969930271034297679894) (lf 43433863667727)) (node (lf 134702322458773) (lf 109961766567966) (lf 134702322458773) (lf 134702322458773)) (node (lf 132506252353737) (lf 9371765740242601426990) (lf 132506252353737) (lf 132506252353737)) (node (lf 1144046262788374702) (lf 12349300792) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1269899) (lf 12214362166) (lf 7305793449980110340134) (lf 1269899)) (node (lf 1548443) (lf 123157516910646) (lf 1548443) (lf 1548443)) (node (lf 53332287332425) (lf 9150666034429723279432) (lf 53332287332425) (lf 53332287332425)) (node (lf 9298262528114529304756) (lf 134150821412972) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 127005338443943) (lf 92369916117032) (lf 134153572876356) (lf 127005338443943)) (node (lf 46734143692805) (lf 9297933718055750565916) (lf 46734143692805) (lf 46734143692805)) (node (lf 942187) (lf 1130484879725854732) (lf 942187) (lf 942187)) (node (lf 2072827) (lf 882780301003620360) (lf 2072827) (lf 2072827)))) (node (node (node (lf 10134610055) (lf 3506487) (lf 127552879132686) (lf 10134610055)) (node (lf 855780147877691534) (lf 1144026468625399884) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8560262138234951729288) (lf 9150548923247225389096) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136905372803273) (lf 1130534358420930582) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14026924169) (lf 3162479) (lf 8560036937906308562980) (lf 14026924169)) (node (lf 93696104730989123407757334) (lf 117659019165736) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327403610133) (lf 7822239241346715402292) (lf 64327403610133) (lf 64327403610133)) (node (lf 16175186152) (lf 1107993270875504708) (lf 16175186152) (lf 16175186152))) (node (node (lf 1302685) (lf 14228676692) (lf 7305793459875714990136) (lf 1302685)) (node (lf 8389140541) (lf 13422411848) (lf 8389140541) (lf 8389140541)) (node (lf 136904298930377) (lf 8855401042256591503444) (lf 136904298930377) (lf 136904298930377)) (node (lf 140204444672231) (lf 6124958618387998687240) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 3825541159) (lf 900827139401121836) (lf 134153707094086) (lf 3825541159)) (node (lf 8412634141899923931268) (lf 9298239962830412316700) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8929278100447367282850) (lf 1044920335097200652) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 140204310388927) (lf 8560262102494514708488) (lf 140204310388927) (lf 140204310388927)))))) (node (node (node (node (node (lf 90117) (lf 9408965512754617893054) (lf 1071931485487726600) (lf 90117)) (node (lf 57727112241161) (lf 107213927071788) (lf 1044949470007853136) (lf 57727112241161)) (node (lf 98531217821735768226848834) (lf 7527046288075924013086) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7047258149) (lf 1130534357749841932) (lf 7047258149) (lf 7047258149))) (node (node (lf 13356032135) (lf 3391803) (lf 82473304375316) (lf 13356032135)) (node (lf 8781505959233624260750) (lf 136352529055822) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1053954476615417994) (lf 9150666016837537234984) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9150666052579048063144) (lf 747687708499165220) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1712265) (lf 3195253) (lf 91270471270436) (lf 1712265)) (node (lf 135802102669479) (lf 139649252048936) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704738771141) (lf 8855337974269622157364) (lf 134704738771141) (lf 134704738771141)) (node (lf 1990771) (lf 1130517868967493702) (lf 1990771) (lf 1990771))) (node (node (lf 1843357) (lf 15033172035) (lf 7674737348549831868472) (lf 1843357)) (node (lf 12953559197) (lf 136352864600136) (lf 12953559197) (lf 12953559197)) (node (lf 1117015867454554312) (lf 9372062998708729348180) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 136905775308983) (lf 78074452492296) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 1597575) (lf 3227913) (lf 7969732107153134878732) (lf 1597575)) (node (lf 128104447402121) (lf 1080971124630487086) (lf 9076897081329353392216) (lf 128104447402121)) (node (lf 48933166964805) (lf 9297933724652820332584) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986815079) (lf 1130512367651176462) (lf 7986815079) (lf 7986815079))) (node (node (lf 1006739467) (lf 3162439) (lf 936830093601931284) (lf 1006739467)) (node (lf 3557187603) (lf 1135039060579942512) (lf 3557187603) (lf 3557187603)) (node (lf 44535523106831) (lf 7896026213243641315372) (lf 44535523106831) (lf 44535523106831)) (node (lf 68726792233005) (lf 1130511269750145062) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117110136348821) (lf 3408255) (lf 7969885242734605287460) (lf 117110136348821)) (node (lf 66524279136297) (lf 100067235512366) (lf 66524279136297) (lf 66524279136297)) (node (lf 1540295949653041174) (lf 9150666024534118629430) (lf 1540295949653041174) (lf 1540295949653041174)) (node (lf 68727329300565) (lf 1130531063778312272) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 88253503491431971867082756) (lf 878294296783290396) (lf 127555697705016) (lf 88253503491431971867082756)) (node (lf 4228243487) (lf 117661971955796) (lf 4228243487) (lf 4228243487)) (node (lf 1024085) (lf 1130493675550572552) (lf 1024085) (lf 1024085)) (node (lf 66528440393817) (lf 6789140484234552836104) (lf 66528440393817) (lf 66528440393817)))) (node (node (node (lf 4630683653) (lf 3326231) (lf 1044912086612508684) (lf 4630683653)) (node (lf 15772000427) (lf 1144021519950659638) (lf 15772000427) (lf 15772000427)) (node (lf 48933703852041) (lf 8265006128515753967656) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577781959) (lf 1130494775867523092) (lf 16577781959) (lf 16577781959))) (node (node (lf 11610988677) (lf 3539287) (lf 7674593214670058078230) (lf 11610988677)) (node (lf 93091568025198314593222676) (lf 117658213859356) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12396644407632502292552) (lf 9298113870836938735660) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 110620845065368920025317422) (lf 882806692436803640) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 118209782210711) (lf 11544059948) (lf 9076843009546522525732) (lf 118209782210711)) (node (lf 136901614280873) (lf 116560312827956) (lf 136901614280873) (lf 136901614280873)) (node (lf 9076798002144061571222) (lf 9372081002112122585152) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905641205973) (lf 16846094424) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 8412526037914533249156) (lf 878296495940796446) (lf 9002947964452679057476) (lf 8412526037914533249156)) (node (lf 1441187619047702584) (lf 138554572243056) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101321433) (lf 137997836976136) (lf 15101321433) (lf 15101321433)) (node (lf 136905775325369) (lf 91268592222216) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 4764803079) (lf 3260711) (lf 9002749776382260445198) (lf 4764803079)) (node (lf 103365704188044) (lf 1117002671837872200) (lf 103365704188044) (lf 103365704188044)) (node (lf 114912455598217) (lf 9298077839840896450600) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789404873) (lf 16845537300) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9961593105864873598982) (lf 3228009) (lf 1044917584170647574) (lf 9961593105864873598982)) (node (lf 9002857884217955877012) (lf 131951999451166) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430150867) (lf 9371846805035894243374) (lf 14430150867) (lf 14430150867)) (node (lf 62129856946257) (lf 1130517868833275972) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 846763051944411276) (lf 13423108168) (lf 7969930279830390702118) (lf 846763051944411276)) (node (lf 2056383) (lf 109964048269376) (lf 2056383) (lf 2056383)) (node (lf 12691900403601495457864) (lf 1135019264605536332) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 69827109511255) (lf 1130538762373087342) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 127005875298439) (lf 1116985077504344104) (lf 8781587036667273412678) (lf 127005875298439)) (node (lf 97926681079912863791333380) (lf 8855337961075482624028) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876163) (lf 1130494775330652172) (lf 1876163) (lf 1876163)) (node (lf 1711436585663037500) (lf 7969885227341442498568) (lf 1711436585663037500) (lf 1711436585663037500))))) (node (node (node (node (lf 155655) (lf 3219847) (lf 130851011411976) (lf 155655)) (node (lf 31338833158153) (lf 1080971124496269356) (lf 13959528528) (lf 31338833158153)) (node (lf 98531217821735768159698950) (lf 1080950779504345118) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852564549) (lf 1130538755796418572) (lf 7852564549) (lf 7852564549))) (node (node (lf 1188989884648439812) (lf 3375425) (lf 7305649324896429572116) (lf 1188989884648439812)) (node (lf 4362461225) (lf 1080980471888609364) (lf 4362461225) (lf 4362461225)) (node (lf 59928820162573) (lf 6641611587432091074604) (lf 59928820162573) (lf 59928820162573)) (node (lf 9150666052578913616040) (lf 891802896575283236) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10134659219) (lf 3162487) (lf 8560118002699601379364) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 105564659515436) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098997070630109380) (lf 9150539922645040398388) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16577880275) (lf 108862053908550) (lf 16577880275) (lf 16577880275))) (node (node (lf 1335331) (lf 16107044931) (lf 8781541992974418231352) (lf 1335331)) (node (lf 16980091061) (lf 117661435084876) (lf 16980091061) (lf 16980091061)) (node (lf 1826971) (lf 9372026971011221946454) (lf 1826971) (lf 1826971)) (node (lf 140204310323415) (lf 7305577260705321746440) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1335443) (lf 3178765) (lf 9076536751577721241612) (lf 1335443)) (node (lf 128105521160329) (lf 900827139937992756) (lf 130857453863016) (lf 128105521160329)) (node (lf 57729796874311) (lf 8264925063722461151272) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927751) (lf 1044920335231418382) (lf 7449927751) (lf 7449927751))) (node (node (lf 7453250302387237781643) (lf 3293511) (lf 1044916484659019796) (lf 7453250302387237781643)) (node (lf 16308936883) (lf 1144052856904466556) (lf 16308936883) (lf 16308936883)) (node (lf 1504262753983447054) (lf 8265042159511796252716) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 69826572574827) (lf 1130522264866586662) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 954862087519248530) (lf 3539327) (lf 9002902910864219226148) (lf 954862087519248530)) (node (lf 66524816023593) (lf 11677581358) (lf 66524816023593) (lf 66524816023593)) (node (lf 122610110881991) (lf 8265042170506912530496) (lf 122610110881991) (lf 122610110881991)) (node (lf 112434676557187077582258228) (lf 1130534362313244752) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 88255274414894044026257412) (lf 878300893853155356) (lf 134152767569976) (lf 88255274414894044026257412)) (node (lf 12953575599) (lf 138552693194836) (lf 12953575599) (lf 12953575599)) (node (lf 1024029) (lf 1130504670667014152) (lf 1024029) (lf 1024029)) (node (lf 66528440164409) (lf 738665112927502344) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 11074084997) (lf 3473695) (lf 6051198666989325418510) (lf 11074084997)) (node (lf 8633859947400709554314) (lf 918841539252813888) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455614661) (lf 7896107275837910876200) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908841) (lf 891797948303196180) (lf 1908841) (lf 1908841))) (node (node (lf 13758734477) (lf 3342681) (lf 828744802056470550) (lf 13758734477)) (node (lf 134702322573461) (lf 138548935098396) (lf 134702322573461) (lf 134702322573461)) (node (lf 12396716473473078755400) (lf 9150666019036560490540) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507192058031) (lf 1130522266074546232) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 963870386419851410) (lf 11677491246) (lf 9076870031144286797860) (lf 963870386419851410)) (node (lf 1116998273120780456) (lf 136351522422836) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1777753) (lf 1080973869248528456) (lf 1777753) (lf 1777753)) (node (lf 139104664461493) (lf 1130534363923857512) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 88858040197222780681601030) (lf 774711505823563816) (lf 972885278900027460) (lf 88858040197222780681601030)) (node (lf 565315) (lf 139654889193596) (lf 565315) (lf 565315)) (node (lf 843877) (lf 1107970729612066824) (lf 843877) (lf 843877)) (node (lf 136904835801273) (lf 8560117987306438590472) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 2617434119) (lf 3178801) (lf 101164599672846) (lf 2617434119)) (node (lf 7449468967) (lf 112163272900684) (lf 7449468967) (lf 7449468967)) (node (lf 128107668971721) (lf 1080956277062484008) (lf 128107668971721) (lf 128107668971721)) (node (lf 128108608430249) (lf 882790749182656534) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 11745222791) (lf 3391851) (lf 130851950936086) (lf 11745222791)) (node (lf 65424767508519) (lf 95668786282536) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430134419) (lf 1080959575597367342) (lf 14430134419) (lf 14430134419)) (node (lf 7584211025) (lf 1130531062973005892) (lf 7584211025) (lf 7584211025))) (node (node (lf 157234323775502) (lf 13690830915) (lf 972868786225610790) (lf 157234323775502)) (node (lf 1400987) (lf 117660629778496) (lf 1400987) (lf 1400987)) (node (lf 136903762043093) (lf 9298167931624653324364) (lf 136903762043093) (lf 136903762043093)) (node (lf 69826975260727) (lf 16375832692) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 8486322021408760414342) (lf 1144021519011135528) (lf 972886378411655238) (lf 8486322021408760414342)) (node (lf 125907840344261) (lf 1080949679992717340) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892547) (lf 1130511268005314572) (lf 1892547) (lf 1892547)) (node (lf 139105000128700) (lf 108860778528776) (lf 139105000128700) (lf 139105000128700))))) (node (node (node (node (lf 1106053) (lf 3293443) (lf 78074720927756) (lf 1106053)) (node (lf 7046897705) (lf 1144021519279570988) (lf 135253889826896) (lf 7046897705)) (node (lf 127008023044231) (lf 6641602578033813061672) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638241477) (lf 738675560569667598) (lf 15638241477) (lf 15638241477))) (node (node (lf 1188989886728839172) (lf 3522881) (lf 7231952420594004721684) (lf 1188989886728839172)) (node (lf 7583670313) (lf 1080981565829988387) (lf 7583670313) (lf 7583670313)) (node (lf 112713566560397) (lf 7379508371979579588652) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943787) (lf 90170356236324) (lf 16040943787) (lf 16040943787))) (node (node (lf 7748434236364146507923) (lf 3424633) (lf 7305793448880598712356) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 116559775957036) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098997070629994644) (lf 7379562420672666271798) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 68727597867123) (lf 1098987171132375110) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1351843) (lf 16644595832) (lf 114361557975096) (lf 1351843)) (node (lf 1564735) (lf 138552156323916) (lf 1564735) (lf 1564735)) (node (lf 2056395) (lf 698134917183275016) (lf 2056395) (lf 2056395)) (node (lf 9372063017957968363734) (lf 81372987424776) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 872488965) (lf 3162383) (lf 101164465455116) (lf 872488965)) (node (lf 8560118005452542083208) (lf 963877534721294388) (lf 16375513196) (lf 8560118005452542083208)) (node (lf 57729259986953) (lf 7379508369780556333096) (lf 57729259986953) (lf 57729259986953)) (node (lf 6912794663) (lf 1071941932995690510) (lf 6912794663) (lf 6912794663))) (node (node (lf 9887797112474035109892) (lf 3457359) (lf 6789140491931134230550) (lf 9887797112474035109892)) (node (lf 8929043885775664726162) (lf 95667980976156) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62127843434573) (lf 7896125292435443646508) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856700463) (lf 137999850242086) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1237015) (lf 10940022812) (lf 8560262117887677497380) (lf 1237015)) (node (lf 106115288719541) (lf 136351119769646) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804116164807) (lf 963875879145553984) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641320661) (lf 16846028880) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 99517145063557) (lf 918841536836894748) (lf 8560181070686570725444) (lf 99517145063557)) (node (lf 12819292319) (lf 136353804124246) (lf 12819292319) (lf 12819292319)) (node (lf 17114587351) (lf 1130512367248523272) (lf 17114587351) (lf 17114587351)) (node (lf 66527500640313) (lf 6789149491433807593480) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 13221601413) (lf 3195173) (lf 6125057700878335901710) (lf 13221601413)) (node (lf 4094009357) (lf 1135012670153392192) (lf 4094009357) (lf 4094009357)) (node (lf 119311039013063) (lf 9298059825442386935848) (lf 119311039013063) (lf 119311039013063)) (node (lf 66528037642281) (lf 1044920335634071572) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7527046286980775231620) (lf 3514795) (lf 107762206408726) (lf 7527046286980775231620)) (node (lf 101716973625493) (lf 95668115193886) (lf 101716973625493) (lf 101716973625493)) (node (lf 132506252353741) (lf 8264961095818015064110) (lf 132506252353741) (lf 132506252353741)) (node (lf 1144046262788374758) (lf 1130534360702631992) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1286299) (lf 12080144436) (lf 7231952430489609371686) (lf 1286299)) (node (lf 1564861) (lf 12214452278) (lf 1564861) (lf 1564861)) (node (lf 53332287348809) (lf 9150548940839411433544) (lf 53332287348809) (lf 53332287348809)) (node (lf 9298276040563618513076) (lf 16846225512) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 88859811120685952352403462) (lf 900827139132686376) (lf 1098986069003436100) (lf 88859811120685952352403462)) (node (lf 1663171) (lf 9150341751067296202780) (lf 1663171) (lf 1663171)) (node (lf 876647) (lf 698136016963354636) (lf 876647) (lf 876647)) (node (lf 9187586568371679461560) (lf 7674728314962298044424) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 10134560903) (lf 3391797) (lf 114358739402766) (lf 10134560903)) (node (lf 131403384971431) (lf 1080976073842098252) (lf 131403384971431) (lf 131403384971431)) (node (lf 8560262142083443769540) (lf 9298113868637915480104) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835899593) (lf 1130522263792844822) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1171597) (lf 3260781) (lf 7231871364596804927524) (lf 1171597)) (node (lf 93696104730989123407855654) (lf 109962437656616) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973385285) (lf 9371954891426951331886) (lf 5973385285) (lf 5973385285)) (node (lf 7584161873) (lf 1130534361507938372) (lf 7584161873) (lf 7584161873))) (node (node (lf 14966841503) (lf 1597518) (lf 11140956198) (lf 14966841503)) (node (lf 4362575925) (lf 138551351017536) (lf 4362575925) (lf 4362575925)) (node (lf 123709622493385) (lf 1135030259721961550) (lf 123709622493385) (lf 123709622493385)) (node (lf 140204444672243) (lf 630578721870413832) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 31338833174565) (lf 810742495423397932) (lf 1098987168515063878) (lf 31338833174565)) (node (lf 125907840311429) (lf 9150548916650155622428) (lf 125907840311429) (lf 125907840311429)) (node (lf 1925283) (lf 1130517865075179532) (lf 1925283) (lf 1925283)) (node (lf 210015244632126) (lf 8781587002582412951560) (lf 210015244632126) (lf 210015244632126))))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 6125057699778824273932) (lf 1597573)) (node (lf 92919941079177) (lf 918841538044854318) (lf 127557845188696) (lf 92919941079177)) (node (lf 8486466154191170060422) (lf 7822194198753371848744) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15369543845) (lf 1130504671069667342) (lf 15369543845) (lf 15369543845))) (node (node (lf 13490004101) (lf 3227973) (lf 7674728321559367811092) (lf 13490004101)) (node (lf 1369155863667130408) (lf 1144031966183538774) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 114362968260748) (lf 9297969755648862617644) (lf 114362968260748) (lf 114362968260748)) (node (lf 62129722662989) (lf 16845668388) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 99516339626131) (lf 3375485) (lf 8781532974780047196196) (lf 99516339626131)) (node (lf 31339772813353) (lf 136350985551916) (lf 31339772813353) (lf 31339772813353)) (node (lf 65426915254295) (lf 1080963973643878454) (lf 65426915254295) (lf 65426915254295)) (node (lf 64329148440629) (lf 16845946950) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1351717) (lf 17046986878) (lf 9076770962947600744504) (lf 1351717)) (node (lf 8523358271) (lf 15033172046) (lf 8523358271) (lf 8523358271)) (node (lf 794701) (lf 1130484879457419272) (lf 794701) (lf 794701)) (node (lf 9372063017957162926262) (lf 7969669054559328321544) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 1409392645) (lf 3195157) (lf 936825695555420172) (lf 1409392645)) (node (lf 3154485291) (lf 900819991971561526) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745221) (lf 7379517376979811090472) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257831) (lf 10403037198) (lf 15638257831) (lf 15638257831))) (node (node (lf 10537246859) (lf 3293521) (lf 8560027923010472411158) (lf 10537246859)) (node (lf 64325255864341) (lf 109961632350236) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750395977) (lf 9371864818334892130348) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826438291535) (lf 1130537658029604902) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10256777044238822162438) (lf 10603749406) (lf 118758262374436) (lf 10256777044238822162438)) (node (lf 136902151184567) (lf 105565196386356) (lf 136902151184567) (lf 136902151184567)) (node (lf 135804653068439) (lf 8265105220901695832128) (lf 135804653068439) (lf 135804653068439)) (node (lf 134706483601589) (lf 1130534362850115672) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 125906229502117) (lf 1116999920441557020) (lf 7969930296323065118788) (lf 125906229502117)) (node (lf 17114325151) (lf 136354475212896) (lf 17114325151) (lf 17114325151)) (node (lf 1843297) (lf 1130522262853320712) (lf 1843297) (lf 1843297)) (node (lf 136905775554777) (lf 7969741112153366380552) (lf 136905775554777) (lf 136905775554777)))) (node (node (node (lf 1105927) (lf 3326245) (lf 7969732108252646506510) (lf 1105927)) (node (lf 103365704237220) (lf 954873085252239432) (lf 103365704237220) (lf 103365704237220)) (node (lf 119310502125705) (lf 7896125290236420390952) (lf 119310502125705) (lf 119310502125705)) (node (lf 108807751456828358694338600) (lf 1130534358286712852) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9961448981879698046982) (lf 3309923) (lf 936831193113559062) (lf 9961448981879698046982)) (node (lf 6936804533563976614036) (lf 10603839518) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101206729) (lf 8265006131814288850990) (lf 15101206729) (lf 15101206729)) (node (lf 1144046262788341934) (lf 16845832248) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1286173) (lf 13087719478) (lf 7674728331454972461094) (lf 1286173)) (node (lf 2056381) (lf 131953610063926) (lf 2056381) (lf 2056381)) (node (lf 66526963769429) (lf 9372026963314640552008) (lf 66526963769429) (lf 66526963769429)) (node (lf 9298276040562678857908) (lf 138005084799084) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 100616656707719) (lf 954870334661230632) (lf 135253084520516) (lf 100616656707719)) (node (lf 55531042086981) (lf 8855220867485170778140) (lf 55531042086981) (lf 55531042086981)) (node (lf 106994141370981130044981282) (lf 698140415009931276) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2089211) (lf 8781532959386884407304) (lf 2089211) (lf 2089211)))) (node (node (node (lf 11208351879) (lf 3178809) (lf 9530343438) (lf 11208351879)) (node (lf 1071961176664260774) (lf 116561319460942) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8560262142083443769480) (lf 9371909852132142661672) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136905372803241) (lf 1130537656955863062) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1712271) (lf 3244399) (lf 747687705345048612) (lf 1712271)) (node (lf 93696104730988573316399126) (lf 123156577386536) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 7852433477) (lf 7896026217641687826484) (lf 7852433477) (lf 7852433477)) (node (lf 132507124957392) (lf 1130538759554515012) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 12953313437) (lf 14362632278) (lf 7674728341350577111096) (lf 12953313437)) (node (lf 4094074925) (lf 116561655005256) (lf 4094074925) (lf 4094074925)) (node (lf 1008925627905638600) (lf 9150548947436481200212) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 140204444672215) (lf 6789041405042750504968) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 2751782921) (lf 918828887084204067) (lf 135253218738246) (lf 2751782921)) (node (lf 8412670170696942895236) (lf 9372026939125384740892) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 1130531059214909452) (lf 1876069) (lf 1876069)) (node (lf 1148555360443678942) (lf 972852293551194120) (lf 1148555360443678942) (lf 1148555360443678942)))))) (node (node (node (node (node (lf 155653) (lf 3162371) (lf 1098953083654602760) (lf 155653)) (node (lf 3825541157) (lf 963864889196724268) (lf 127557308317776) (lf 3825541157)) (node (lf 98530627489893313900199942) (lf 783713201815928862) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7852630117) (lf 1098963530625744908) (lf 7852630117) (lf 7852630117))) (node (node (lf 7305658333200028598407) (lf 3506491) (lf 6125057704176870785044) (lf 7305658333200028598407)) (node (lf 3154485289) (lf 138551552344142) (lf 3154485289) (lf 3154485289)) (node (lf 1679437) (lf 9298239969427482083368) (lf 1679437) (lf 1679437)) (node (lf 8855486620552901755048) (lf 828752501791981604) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 114358739894408) (lf 3277173) (lf 7231952429390097743908) (lf 114358739894408)) (node (lf 135802102669463) (lf 95669054717996) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311307415701) (lf 9150485879449511854132) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986913395) (lf 1130522267014070342) (lf 7986913395) (lf 7986913395))) (node (node (lf 15101075613) (lf 15033983072) (lf 7969885253729721565240) (lf 15101075613)) (node (lf 16980123837) (lf 138551887888456) (lf 16980123837) (lf 16980123837)) (node (lf 1827027) (lf 9372081013107238862932) (lf 1827027) (lf 1827027)) (node (lf 140204310421719) (lf 6051198663690790535176) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 1204363) (lf 3260681) (lf 8560027917512914272268) (lf 1204363)) (node (lf 101716168319113) (lf 1135014320159031342) (lf 134154915053656) (lf 101716168319113)) (node (lf 57729259987013) (lf 9371720700947792756776) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274567) (lf 936833944174329870) (lf 7047274567) (lf 7047274567))) (node (node (lf 9597722763) (lf 3211591) (lf 114359142055956) (lf 9597722763)) (node (lf 3691405331) (lf 1144046259834699888) (lf 3691405331) (lf 3691405331)) (node (lf 61028331806735) (lf 7379562415175108132908) (lf 61028331806735) (lf 61028331806735)) (node (lf 110016824881924623630630988) (lf 1130512369261789222) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 117110136283269) (lf 3441023) (lf 8560181053094384680996) (lf 117110136283269)) (node (lf 35737953542185) (lf 105564793733166) (lf 35737953542185) (lf 35737953542185)) (node (lf 12618104419557713690646) (lf 7527172407557188288576) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 68727329169461) (lf 114359612047440) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 88255274414894044227608610) (lf 774708756574732316) (lf 12348915768) (lf 88255274414894044227608610)) (node (lf 8523341871) (lf 123159530176596) (lf 8523341871) (lf 8523341871)) (node (lf 696349) (lf 747682759421771784) (lf 696349) (lf 696349)) (node (lf 66528440393785) (lf 7231862342004387381256) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 4630814725) (lf 3359007) (lf 127552744914956) (lf 4630814725)) (node (lf 11745452171) (lf 900825483422728227) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874249) (lf 7527172394363048755240) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 1130504671472320532) (lf 16577781927) (lf 16577781927))) (node (node (lf 13758472325) (lf 3178841) (lf 91269531746326) (lf 13758472325)) (node (lf 101716973740197) (lf 123155772080156) (lf 101716973740197) (lf 101716973740197)) (node (lf 12396716465226540220488) (lf 8855446056262632734764) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 140203907735787) (lf 1130511270958104632) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 118209782145159) (lf 11543273516) (lf 127554355527716) (lf 118209782145159)) (node (lf 136902151184553) (lf 117659824472116) (lf 136902151184553) (lf 136902151184553)) (node (lf 9076770979996205891734) (lf 918844280381472840) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905641205941) (lf 127553751580776) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 8412526040113556504708) (lf 819744752982736926) (lf 9076734940747651481668) (lf 8412526040113556504708)) (node (lf 12953559225) (lf 139654083887216) (lf 12953559225) (lf 12953559225)) (node (lf 15101321425) (lf 1071941932593037320) (lf 15101321425) (lf 15101321425)) (node (lf 136905641238745) (lf 7231952413996934955016) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1543626759) (lf 3309863) (lf 9076536752677232869390) (lf 1543626759)) (node (lf 1433647) (lf 1135017070347386952) (lf 1433647) (lf 1433647)) (node (lf 128107668906181) (lf 9371864816135868874792) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789404841) (lf 738675561106538518) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10671480971) (lf 3260777) (lf 127553416003606) (lf 10671480971)) (node (lf 9002857885867424645268) (lf 136350046027806) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309199059) (lf 8855355985369596788782) (lf 16309199059) (lf 16309199059)) (node (lf 7584211053) (lf 972885282054144068) (lf 7584211053) (lf 7584211053))) (node (node (lf 1302559) (lf 13422362691) (lf 8560226090190170095654) (lf 1302559)) (node (lf 1466539) (lf 112163071557696) (lf 1466539) (lf 1466539)) (node (lf 12691900407449987481672) (lf 8855392030659290234956) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 69827109511223) (lf 15973179502) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 6715398561535624495238) (lf 1134999476013858856) (lf 9002947965552190685254) (lf 6715398561535624495238)) (node (lf 97926681115941660810297348) (lf 9371846795140289593372) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876131) (lf 828747552983023628) (lf 1876131) (lf 1876131)) (node (lf 16980590836) (lf 8560181037701221892104) (lf 16980590836) (lf 16980590836))))) (node (node (node (node (lf 548871) (lf 3227907) (lf 134149546344456) (lf 548871)) (node (lf 57728185999397) (lf 1116987276527599660) (lf 9076870055333542608976) (lf 57728185999397)) (node (lf 127008023060679) (lf 9150548917749667250206) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852564517) (lf 10403020812) (lf 7852564517) (lf 7852564517))) (node (node (lf 9740205152082650513412) (lf 3408193) (lf 8560027921910960783380) (lf 9740205152082650513412)) (node (lf 7583686697) (lf 1117009268907638868) (lf 7583686697) (lf 7583686697)) (node (lf 59928551661581) (lf 7527055302971760164908) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 1130512369127571492) (lf 7449976939) (lf 7449976939))) (node (node (lf 14161191059) (lf 3252619) (lf 828752498637864996) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 109962706092076) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 972894631594852500) (lf 9298113875234985246772) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16577880243) (lf 138001997725766) (lf 16577880243) (lf 16577880243))) (node (node (lf 303139) (lf 16107724912) (lf 9076689898154307928120) (lf 303139)) (node (lf 12684992669) (lf 123158993305676) (lf 12684992669) (lf 12684992669)) (node (lf 1728715) (lf 9298240000213807661152) (lf 1728715) (lf 1728715)) (node (lf 140204310323383) (lf 7674512142180183867400) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 1597587) (lf 3195149) (lf 90169349013516) (lf 1597587)) (node (lf 828755251310133384) (lf 918841538447507508) (lf 9076897090125446414440) (lf 828755251310133384)) (node (lf 44535120453641) (lf 8855220874082240544808) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927719) (lf 1130531059349127182) (lf 7449927719) (lf 7449927719))) (node (node (lf 1155085) (lf 3342663) (lf 1098959680724369428) (lf 1155085)) (node (lf 12282388627) (lf 86871887822876) (lf 12282388627) (lf 12282388627)) (node (lf 1712209) (lf 8855337969871575646252) (lf 1712209) (lf 1712209)) (node (lf 69826572574823) (lf 1044926383417786406) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 954862087049461892) (lf 1335363) (lf 9076689887159191650340) (lf 954862087049461892)) (node (lf 94300641436780481776877608) (lf 117659421818926) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 135804250415303) (lf 9298059838636526469184) (lf 135804250415303) (lf 135804250415303)) (node (lf 112434528969722038816768052) (lf 1130537660848177232) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 99517413531813) (lf 878301993364799516) (lf 135252279214136) (lf 99517413531813)) (node (lf 12953575583) (lf 139652204838996) (lf 12953575583) (lf 12953575583)) (node (lf 15101321431) (lf 882790748243132424) (lf 15101321431) (lf 15101321431)) (node (lf 66528306077785) (lf 8781388844198808289288) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 13221568645) (lf 3490079) (lf 6051207674188580175886) (lf 13221568645)) (node (lf 1417261) (lf 105564055650368) (lf 1417261) (lf 1417261)) (node (lf 119310502125765) (lf 8265042157312772997160) (lf 119310502125765) (lf 119310502125765)) (node (lf 66527500738633) (lf 1130512368053829652) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 112710479093893) (lf 3318163) (lf 9076626829067826954262) (lf 112710479093893)) (node (lf 103916265447589) (lf 139648446742556) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709085556937) (lf 7379517380278345973806) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203907735727) (lf 1130531062167699512) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 963870385950048390) (lf 13087653934) (lf 130852890460196) (lf 963870385950048390)) (node (lf 1116998273120764072) (lf 138550545711156) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 53332287348821) (lf 7896161336625625464904) (lf 53332287348821) (lf 53332287348821)) (node (lf 139104664330421) (lf 1130537662458789992) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 88859811120685952419553314) (lf 878296496611885096) (lf 118760409858116) (lf 88859811120685952419553314)) (node (lf 581699) (lf 7895918118056491204636) (lf 581699) (lf 581699)) (node (lf 876645) (lf 1130538755527983112) (lf 876645) (lf 876645)) (node (lf 1121531563521933528) (lf 828737105475076104) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 4764917767) (lf 3211569) (lf 107761669537806) (lf 4764917767)) (node (lf 7449468943) (lf 954875284275494988) (lf 7449468943) (lf 7449468943)) (node (lf 119311039013001) (lf 1116985074618318888) (lf 119311039013001) (lf 119311039013001)) (node (lf 136905372803301) (lf 1130511268676403222) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11745353871) (lf 3178861) (lf 134150485868566) (lf 11745353871)) (node (lf 65424767508503) (lf 98967321215016) (lf 65424767508503) (lf 65424767508503)) (node (lf 16309182611) (lf 1116988373153202222) (lf 16309182611) (lf 16309182611)) (node (lf 62129722695761) (lf 107762542280772) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10671546511) (lf 13691805772) (lf 118758396592166) (lf 10671546511)) (node (lf 2056363) (lf 123158187999296) (lf 2056363) (lf 2056363)) (node (lf 123709622509769) (lf 9298239989218691383372) (lf 123709622509769) (lf 123709622509769)) (node (lf 69826975162423) (lf 16846323828) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 8486322024707295297670) (lf 783720904101576748) (lf 118760544075846) (lf 8486322024707295297670)) (node (lf 112713432342661) (lf 1134992876326469660) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892515) (lf 891797947766325260) (lf 1892515) (lf 1892515)) (node (lf 2089087) (lf 7969930263337716285448) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 6051198665889813790732) (lf 1138821)) (node (lf 7046766601) (lf 864786796906020910) (lf 1044953868054364248) (lf 7046766601)) (node (lf 1035945575462789314) (lf 7379472340983537303592) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638241445) (lf 747682759824424974) (lf 15638241445) (lf 15638241445))) (node (node (lf 11342520455) (lf 3547567) (lf 7674674278363839266836) (lf 11342520455)) (node (lf 7583834157) (lf 1080981571400237142) (lf 7583834157) (lf 7583834157)) (node (lf 114912724033677) (lf 7527082324569524437036) (lf 114912724033677) (lf 114912724033677)) (node (lf 1126030764498567338) (lf 1071946881670430756) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1220629) (lf 3449251) (lf 7969876235535350530084) (lf 1220629)) (node (lf 9076653868811560468630) (lf 117659287601196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761367) (lf 900819986267308086) (lf 1761367) (lf 1761367)) (node (lf 66528306159701) (lf 1130537660177088582) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1368227) (lf 16912769148) (lf 8560262128882793775160) (lf 1368227)) (node (lf 4362592311) (lf 139651667968076) (lf 4362592311) (lf 4362592311)) (node (lf 1663131) (lf 1130480481410842632) (lf 1663131) (lf 1663131)) (node (lf 9372063017957968363702) (lf 6124994647185017716744) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 1409359877) (lf 3211535) (lf 891789699281633292) (lf 1409359877)) (node (lf 1044936279962468488) (lf 1116991674574110772) (lf 16509747308) (lf 1044936279962468488)) (node (lf 48933703852101) (lf 7822230227550390878248) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040927463) (lf 1130534357884059662) (lf 16040927463) (lf 16040927463))) (node (node (lf 9887797121270128132100) (lf 3178833) (lf 7231862349700968775702) (lf 9887797121270128132100)) (node (lf 1482805) (lf 98966515908636) (lf 1482805) (lf 1482805)) (node (lf 53331750412361) (lf 8265060173910305767468) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826438324303) (lf 1071947981182058534) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 30238650327059) (lf 10469531676) (lf 972867686713983012) (lf 30238650327059)) (node (lf 101717107974313) (lf 138550143057966) (lf 101717107974313) (lf 101717107974313)) (node (lf 118211661586583) (lf 1008911876090347584) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641320629) (lf 1044953871208480856) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 125906229469349) (lf 107212853329948) (lf 891820485607211076) (lf 125906229469349)) (node (lf 17114325175) (lf 138552827412566) (lf 17114325175) (lf 17114325175)) (node (lf 14967038111) (lf 936833943771676680) (lf 14967038111) (lf 14967038111)) (node (lf 13872496543863466033208) (lf 7231871349203642138632) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 11074183301) (lf 3227941) (lf 6789140487533087719438) (lf 11074183301)) (node (lf 7315234829) (lf 1144019869408149568) (lf 7315234829) (lf 7315234829)) (node (lf 128107132035271) (lf 9371846801737359360040) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807751488355205487820872) (lf 1130531059751780372) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1171471) (lf 3539297) (lf 7969885235038023893014) (lf 1171471)) (node (lf 134702591025317) (lf 98966650126366) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101206733) (lf 8855256906177794457646) (lf 15101206733) (lf 15101206733)) (node (lf 9372026984762366017710) (lf 1130537659237564472) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1302683) (lf 13087703092) (lf 8560118003799113007142) (lf 1302683)) (node (lf 1548467) (lf 116560447045686) (lf 1548467) (lf 1548467)) (node (lf 66526963769431) (lf 9371909869724328706120) (lf 66526963769431) (lf 66526963769431)) (node (lf 9298276040563618382004) (lf 130852286480492) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 100617059377319) (lf 918826688060915747) (lf 13154222148) (lf 100617059377319)) (node (lf 1728707) (lf 7527046286976412385308) (lf 1728707) (lf 1728707)) (node (lf 942183) (lf 1130481581190922252) (lf 942183) (lf 942183)) (node (lf 1121531562716496056) (lf 7969876220142187741192) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 11208302727) (lf 3408183) (lf 972855592086077454) (lf 11208302727)) (node (lf 131404458746023) (lf 1117004870861127756) (lf 131404458746023) (lf 131404458746023)) (node (lf 7969930299079227113608) (lf 8265105207707556298792) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136904835899561) (lf 1130531059885998102) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14026924173) (lf 3309933) (lf 7305658340891777351716) (lf 14026924173)) (node (lf 93696104730989123407855638) (lf 112161460944936) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327403610181) (lf 9150666020136072118318) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507192074449) (lf 1098986071620747332) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 122606218043535) (lf 14228414548) (lf 130853024677926) (lf 122606218043535)) (node (lf 4362575917) (lf 139650862661696) (lf 4362575917) (lf 4362575917)) (node (lf 136904298930389) (lf 1144037459110920270) (lf 136904298930389) (lf 136904298930389)) (node (lf 136905775538391) (lf 76974940848136) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 22542605918217) (lf 864785697394393132) (lf 13288439878) (lf 22542605918217)) (node (lf 8412670172896167502018) (lf 9298122869240100470812) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990851) (lf 972862741059141644) (lf 1990851) (lf 1990851)) (node (lf 1720444884563640382) (lf 9002947931467330224136) (lf 1720444884563640382) (lf 1720444884563640382))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 6789140486433576091660) (lf 1138823)) (node (lf 128104447402149) (lf 107214061289518) (lf 1098997064119713880) (lf 128104447402149)) (node (lf 1035945575395639430) (lf 7895981175048344272936) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1099005867796758692) (lf 882790748645785614) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 13490266249) (lf 3260741) (lf 107762072190996) (lf 13490266249)) (node (lf 1369155863667114024) (lf 1135030262339436640) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 112713499443340) (lf 9371756731943835041836) (lf 112713499443340) (lf 112713499443340)) (node (lf 68727060930637) (lf 828753601303609382) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 117108525670547) (lf 3416479) (lf 9002893903664964468772) (lf 117108525670547)) (node (lf 66524279136309) (lf 138550008840236) (lf 66524279136309) (lf 66524279136309)) (node (lf 65426780905495) (lf 1116992771199713334) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727597867093) (lf 972891879123910736) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 29140078370853) (lf 17046683715) (lf 118759604551736) (lf 29140078370853)) (node (lf 4228309039) (lf 16107044942) (lf 4228309039) (lf 4228309039)) (node (lf 1024097) (lf 698140414741495816) (lf 1024097) (lf 1024097)) (node (lf 9372058511608756486326) (lf 675614718144200712) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 2483134469) (lf 3277077) (lf 114358605185036) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 900827140072210486) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933166948361) (lf 7896026211044618059816) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577847527) (lf 16845488142) (lf 16577847527) (lf 16577847527))) (node (node (lf 11610988683) (lf 3342673) (lf 90170020102166) (lf 11610988683)) (node (lf 64324987297813) (lf 112160655638556) (lf 64324987297813) (lf 64324987297813)) (node (lf 62127843418185) (lf 963864884029276204) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826438291503) (lf 1130538757541249062) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 118208171532435) (lf 13087522846) (lf 1044925280752042020) (lf 118208171532435)) (node (lf 136901614297257) (lf 109963242962996) (lf 136901614297257) (lf 136901614297257)) (node (lf 135804116066455) (lf 8855446067257749012544) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104933028069) (lf 1130537661385048152) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 6641602578041397330052) (lf 1135014318951071772) (lf 8560226106682844512324) (lf 6641602578041397330052)) (node (lf 9371810785588483047582) (lf 138553498501216) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6510288977) (lf 1044920334828765192) (lf 6510288977) (lf 6510288977)) (node (lf 136905775554745) (lf 8560036922513145774088) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 1006706695) (lf 3162407) (lf 8560027918612425900046) (lf 1006706695)) (node (lf 95119165653132) (lf 963880282359513160) (lf 95119165653132) (lf 95119165653132)) (node (lf 128106595147913) (lf 8265060171711282511912) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807751488355205487591464) (lf 1098963531162615828) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 9961593097067773902854) (lf 3342691) (lf 114359276273686) (lf 9961593097067773902854)) (node (lf 9002857885867424759972) (lf 116558836432926) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16174948553) (lf 900815588220796974) (lf 16174948553) (lf 16174948553)) (node (lf 1144045712696983726) (lf 891820488761327684) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1946329101) (lf 12886237248) (lf 107763280150566) (lf 1946329101)) (node (lf 1564851) (lf 136351656640566) (lf 1564851) (lf 1564851)) (node (lf 66526426865737) (lf 9372062992111659581512) (lf 66526426865737) (lf 66526426865737)) (node (lf 2023543) (lf 1269868) (lf 2023543) (lf 2023543))) (node (node (lf 127004935774343) (lf 1008898686447255592) (lf 7969930297422576746566) (lf 127004935774343)) (node (lf 46734412128261) (lf 7896017197248293535772) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892581) (lf 1130485979237498892) (lf 1892581) (lf 1892581)) (node (lf 2056435) (lf 9002893888271801679880) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13355835527) (lf 3211577) (lf 130851414065166) (lf 13355835527)) (node (lf 1071952929991475342) (lf 117660831105102) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8560262142083443753096) (lf 8855446054063609479208) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789159081) (lf 1130538756467507222) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1155209) (lf 3285391) (lf 8781397866791225835556) (lf 1155209)) (node (lf 101717107957927) (lf 131952670539816) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327135043605) (lf 9150404814656219037748) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175186128) (lf 13154607172) (lf 16175186128) (lf 16175186128))) (node (node (lf 1581215) (lf 14362001475) (lf 8560172056890246201400) (lf 1581215)) (node (lf 8389107765) (lf 117661166649416) (lf 8389107765) (lf 8389107765)) (node (lf 1117015867454570708) (lf 9298122900026426048596) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 140204444672183) (lf 7969633025762309292040) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 7046766631) (lf 918828892922937388) (lf 8560262142076933308496) (lf 7046766631)) (node (lf 8412670172895966150788) (lf 7379454321087469649950) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315726437) (lf 85221547278348) (lf 7315726437) (lf 7315726437)) (node (lf 1148555360443678910) (lf 118756383326216) (lf 1148555360443678910) (lf 1148555360443678910)))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 9127690248) (lf 286725)) (node (lf 2751766537) (lf 1008900885470511148) (lf 1071971067906326608) (lf 2751766537)) (node (lf 98531217785703672605851654) (lf 7379517371482252951582) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693637) (lf 1130537656284774412) (lf 7315693637) (lf 7315693637))) (node (node (lf 1122313) (lf 3522875) (lf 6789140490831622602772) (lf 1122313)) (node (lf 4362461229) (lf 139651063988302) (lf 4362461229) (lf 4362461229)) (node (lf 59928820162629) (lf 9372026945722454507560) (lf 59928820162629) (lf 59928820162629)) (node (lf 9150634525732254580904) (lf 882795697320525860) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1204243) (lf 3309941) (lf 7305739405685070168100) (lf 1204243)) (node (lf 135801968418967) (lf 98967589650476) (lf 135801968418967) (lf 135801968418967)) (node (lf 134704738771093) (lf 8855355988668131672116) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577896691) (lf 1044943975603830854) (lf 16577896691) (lf 16577896691))) (node (node (lf 1843393) (lf 16107044899) (lf 8560181064089500958776) (lf 1843393)) (node (lf 12685058221) (lf 139651399532616) (lf 12685058221) (lf 12685058221)) (node (lf 1827019) (lf 9371954913417183887446) (lf 1827019) (lf 1827019)) (node (lf 140204310421687) (lf 6124985639985762959368) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 1335435) (lf 3293449) (lf 8781388846397831544844) (lf 1335435)) (node (lf 128105521160357) (lf 819754099167117364) (lf 135254426697816) (lf 128105521160357)) (node (lf 40136939708425) (lf 6715398561528040243240) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274535) (lf 1130517865209397262) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624254603) (lf 3227975) (lf 972858890620960788) (lf 13624254603)) (node (lf 12282405043) (lf 1135043458626453624) (lf 12282405043) (lf 12282405043)) (node (lf 61028197523471) (lf 8265006130714777223212) (lf 61028197523471) (lf 61028197523471)) (node (lf 110016382146554406048989228) (lf 936839992360697894) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 810733704834072708) (lf 3473791) (lf 891802893421166628) (lf 810733704834072708)) (node (lf 66524816023605) (lf 109962840309806) (lf 66524816023605) (lf 66524816023605)) (node (lf 119311441748167) (lf 900825483825446976) (lf 119311441748167) (lf 119311441748167)) (node (lf 112434676557187077582389332) (lf 138002668814416) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 88255274378863047984037892) (lf 878296495806578716) (lf 130854232637496) (lf 88255274378863047984037892)) (node (lf 8523341855) (lf 131955623329876) (lf 8523341855) (lf 8523341855)) (node (lf 1024077) (lf 1130494775062216712) (lf 1024077) (lf 1024077)) (node (lf 66528440295513) (lf 7305649318299359805448) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 9463472261) (lf 3408159) (lf 1098955282677858316) (lf 9463472261)) (node (lf 15772016811) (lf 900825483422752832) (lf 15772016811) (lf 15772016811)) (node (lf 57730333745161) (lf 900812289685913640) (lf 57730333745161) (lf 57730333745161)) (node (lf 15503777959) (lf 882790749048438804) (lf 15503777959) (lf 15503777959))) (node (node (lf 11611119757) (lf 3211609) (lf 7305739397988488773654) (lf 11611119757)) (node (lf 101716973740181) (lf 131951865233436) (lf 101716973740181) (lf 101716973740181)) (node (lf 12396716473473078771788) (lf 9150593961442522431532) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 132507192090799) (lf 1130512370469748792) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 819742003734659206) (lf 13087637548) (lf 1098968476817391652) (lf 819742003734659206)) (node (lf 1116998273120780468) (lf 123157382692916) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 9076798002144061472918) (lf 7822338331533634011208) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905641074869) (lf 138004279427176) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1368103) (lf 864780749256523806) (lf 114362363281476) (lf 1368103)) (node (lf 106115624304824) (lf 138555109113976) (lf 106115624304824) (lf 106115624304824)) (node (lf 15101272273) (lf 1130534357481406472) (lf 15101272273) (lf 15101272273)) (node (lf 136905641238713) (lf 7305739390291907379208) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 2617368583) (lf 3326247) (lf 90169483231246) (lf 2617368583)) (node (lf 3154468903) (lf 1144024267454660680) (lf 3154468903) (lf 3154468903)) (node (lf 119310502109321) (lf 963862685006020648) (lf 119310502109321) (lf 119310502109321)) (node (lf 136904835915977) (lf 1130494776001740822) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11745222795) (lf 3309929) (lf 1098960780235997206) (lf 11745222795)) (node (lf 1499191) (lf 138549069316126) (lf 1499191) (lf 1499191)) (node (lf 14295916691) (lf 963865983540903982) (lf 14295916691) (lf 14295916691)) (node (lf 62129856913489) (lf 1130522266879852612) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1288063580368977934) (lf 13423370312) (lf 936839989206581286) (lf 1288063580368977934)) (node (lf 1466523) (lf 12885540928) (lf 1466523) (lf 1466523)) (node (lf 123709622509781) (lf 9150539935839179931724) (lf 123709622509781) (lf 123709622509781)) (node (lf 66528440148023) (lf 16846274670) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 8486322024707362447522) (lf 1135014319756378152) (lf 114362497499206) (lf 8486322024707362447522)) (node (lf 97926681115943859833552900) (lf 9298077833243826683932) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925351) (lf 1130504670935449612) (lf 1925351) (lf 1925351)) (node (lf 139105000128700) (lf 891787500258377736) (lf 139105000128700) (lf 139105000128700))))) (node (node (node (node (lf 155659) (lf 3260675) (lf 135249057988616) (lf 155659)) (node (lf 57727112224777) (lf 1135001675037114412) (lf 130855843250256) (lf 57727112224777)) (node (lf 118210990497927) (lf 9371954882630858309662) (lf 118210990497927) (lf 118210990497927)) (node (lf 6778560549) (lf 16845471756) (lf 6778560549) (lf 6778560549))) (node (node (lf 9740205152082650513412) (lf 3440961) (lf 738671709997269012) (lf 9740205152082650513412)) (node (lf 7583834159) (lf 1135023667417153620) (lf 7583834159) (lf 7583834159)) (node (lf 114912724082885) (lf 8264925065921484406828) (lf 114912724082885) (lf 114912724082885)) (node (lf 1630363545496281130) (lf 972867689868099620) (lf 1630363545496281130) (lf 1630363545496281130))) (node (node (lf 12013723795) (lf 3277175) (lf 8781478931584518651940) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 112161729380396) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098997070630109332) (lf 9371900851529957670964) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 9224480056519836713138) (lf 1071965573368102982) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 319523) (lf 16644333688) (lf 108863999754296) (lf 319523)) (node (lf 16980091053) (lf 131955086458956) (lf 16980091053) (lf 16980091053)) (node (lf 2056403) (lf 9298276037806919712880) (lf 2056403) (lf 2056403)) (node (lf 140204310192311) (lf 666607518889443336) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 7158066364012550996100) (lf 3244301) (lf 91268860657676) (lf 7158066364012550996100)) (node (lf 1044936279962468516) (lf 954862087988478004) (lf 135255500439656) (lf 1044936279962468516)) (node (lf 57730333745223) (lf 6715425583125804515368) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986798663) (lf 85221681496078) (lf 7986798663) (lf 7986798663))) (node (node (lf 42333143932933) (lf 3539273) (lf 134150351650836) (lf 42333143932933)) (node (lf 16308953267) (lf 92369446043676) (lf 16308953267) (lf 16308953267)) (node (lf 44535523156041) (lf 918828887218683948) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826572574799) (lf 1130531060959739942) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7822230220957683957892) (lf 13086867491) (lf 108862657576996) (lf 7822230220957683957892)) (node (lf 11511308765289750364200) (lf 123156980039726) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 119311441649815) (lf 9371846814931498893376) (lf 119311441649815) (lf 119311441649815)) (node (lf 112434676557187076642734132) (lf 1130538760359821392) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 95119098552453) (lf 878307490923020316) (lf 7674737355146901635140) (lf 95119098552453)) (node (lf 17114341567) (lf 123159664394326) (lf 17114341567) (lf 17114341567)) (node (lf 17114603743) (lf 1130511267736879112) (lf 17114603743) (lf 17114603743)) (node (lf 66528306077753) (lf 9002749773083725561864) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 10000375941) (lf 3522847) (lf 6789077437138304417806) (lf 10000375941)) (node (lf 3020201997) (lf 1008911880586788928) (lf 3020201997) (lf 3020201997)) (node (lf 128106595147973) (lf 8855337967672552390696) (lf 128106595147973) (lf 128106595147973)) (node (lf 57731139051561) (lf 1130517865612050452) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 112711552835717) (lf 3375457) (lf 101165136543766) (lf 112711552835717)) (node (lf 103916265447573) (lf 92369580261406) (lf 103916265447573) (lf 103916265447573)) (node (lf 132505178579145) (lf 819750794927980590) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203773485231) (lf 138001058201656) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 963870386419851398) (lf 12080021539) (lf 134151425392676) (lf 963870386419851398)) (node (lf 516147) (lf 105565330604086) (lf 516147) (lf 516147)) (node (lf 48934106603593) (lf 8855392028460266979400) (lf 48934106603593) (lf 48934106603593)) (node (lf 134705544077493) (lf 1130538761970434152) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 88859811084653856798556166) (lf 819747502097350696) (lf 1044942872938086468) (lf 88859811084653856798556166)) (node (lf 1614019) (lf 9297870667660967264284) (lf 1614019) (lf 1614019)) (node (lf 942181) (lf 10402988040) (lf 942181) (lf 942181)) (node (lf 1121531563521933496) (lf 101164197019656) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 4765048839) (lf 3244337) (lf 108861181181966) (lf 4765048839)) (node (lf 61026049777679) (lf 1008918477656555596) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107132035209) (lf 8855392010868080934952) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789388489) (lf 1130512368188047382) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 783713206178758790) (lf 3195245) (lf 135249997512726) (lf 783713206178758790)) (node (lf 65424633159703) (lf 100066832859176) (lf 65424633159703) (lf 65424633159703)) (node (lf 8929188018558074372242) (lf 8855392014166615818286) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7584194665) (lf 138001863508036) (lf 7584194665) (lf 7584194665))) (node (node (lf 14966579351) (lf 1335374) (lf 1044926380263669798) (lf 14966579351)) (node (lf 2056347) (lf 131954281152576) (lf 2056347) (lf 2056347)) (node (lf 136904298930391) (lf 1080980466318344270) (lf 136904298930391) (lf 136904298930391)) (node (lf 69826975031351) (lf 16846340214) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1384489) (lf 878297596391964716) (lf 1044943972449714246) (lf 1384489)) (node (lf 125908377247941) (lf 9298113862040845713436) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990891) (lf 1130512367516958732) (lf 1990891) (lf 1990891)) (node (lf 1720444884563640382) (lf 8560226073697495678984) (lf 1720444884563640382) (lf 1720444884563640382))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 6051207673089068548108) (lf 1204357)) (node (lf 57728185999369) (lf 900815593925050414) (lf 9003056061838852423768) (lf 57728185999369)) (node (lf 963880284776317062) (lf 7527046293573482151976) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443547845) (lf 1130494775464869902) (lf 16443547845) (lf 16443547845))) (node (node (lf 13490004103) (lf 3178821) (lf 828743702544842772) (lf 13490004103)) (node (lf 7583834153) (lf 1117010368419266646) (lf 7583834153) (lf 7583834153)) (node (lf 114362968260804) (lf 7896017206044386557996) (lf 114362968260804) (lf 114362968260804)) (node (lf 68727060930667) (lf 1107975678689460260) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 46732801187861) (lf 3187075) (lf 8560172045895129923620) (lf 46732801187861)) (node (lf 1515577) (lf 123156845821996) (lf 1515577) (lf 1515577)) (node (lf 65426915254343) (lf 7896107283534492270646) (lf 65426915254343) (lf 65426915254343)) (node (lf 68727329415253) (lf 1130538759688732742) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1400995) (lf 16912449603) (lf 972878681830260792) (lf 1400995)) (node (lf 4362592303) (lf 14227767374) (lf 4362592303) (lf 4362592303)) (node (lf 1126021966727823514) (lf 1130481580922486792) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 9372063017957968232630) (lf 7305586267904576503816) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 2483101701) (lf 3244303) (lf 108861046964236) (lf 2483101701)) (node (lf 1044936279962452104) (lf 1116999922052169780) (lf 134156391448686) (lf 1044936279962452104)) (node (lf 57729796874309) (lf 9150395800859894513704) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577798375) (lf 1130537656418992142) (lf 16577798375) (lf 16577798375))) (node (node (lf 81000834017453136196747268) (lf 3211601) (lf 7305649325995941199894) (lf 81000834017453136196747268)) (node (lf 31339638464533) (lf 100066027552796) (lf 31339638464533) (lf 31339638464533)) (node (lf 62127843434569) (lf 8855355984270085161004) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826438324271) (lf 1130534359494672422) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 47832446984211) (lf 13087506460) (lf 8781623046772594769956) (lf 47832446984211)) (node (lf 136901614297269) (lf 139649654702126) (lf 136901614297269) (lf 136901614297269)) (node (lf 135804653068487) (lf 1080969471202017344) (lf 135804653068487) (lf 135804653068487)) (node (lf 139104664576213) (lf 1130531064315183192) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 125905424130181) (lf 963877533110681628) (lf 9002902928456405270596) (lf 125905424130181)) (node (lf 12819226783) (lf 139652339056726) (lf 12819226783) (lf 12819226783)) (node (lf 17114587295) (lf 1130517864806744072) (lf 17114587295) (lf 17114587295)) (node (lf 13872496542763149099064) (lf 7305658325498614562824) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 13221666949) (lf 3260709) (lf 7231862345302922264590) (lf 13221666949)) (node (lf 59926403915789) (lf 918844288233209928) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455614601) (lf 918826688195428392) (lf 114912455614601) (lf 114912455614601)) (node (lf 108807751488355205487820840) (lf 85222084149268) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 25840603750411) (lf 3162467) (lf 108861718052886) (lf 25840603750411)) (node (lf 134702591025301) (lf 105563719991326) (lf 134702591025301) (lf 134702591025301)) (node (lf 16174948557) (lf 9150404811357684154414) (lf 16174948557) (lf 16174948557)) (node (lf 1080995317913796782) (lf 1130538758749208632) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1269907) (lf 12215148598) (lf 101166210285606) (lf 1269907)) (node (lf 1548459) (lf 117659958689846) (lf 1548459) (lf 1548459)) (node (lf 66526426882121) (lf 8855446071655795523656) (lf 66526426882121) (lf 66526426882121)) (node (lf 9150688575524852891828) (lf 138004682096748) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 96218610196615) (lf 918841537642201128) (lf 130855037943876) (lf 96218610196615)) (node (lf 1613893) (lf 8264916049926136627228) (lf 1613893) (lf 1613893)) (node (lf 843843) (lf 698139315498287116) (lf 843843) (lf 843843)) (node (lf 1121530463204868280) (lf 8560172030501967134728) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 13355786375) (lf 3424567) (lf 118756785979406) (lf 13355786375)) (node (lf 131403384938639) (lf 1135019269370642508) (lf 131403384938639) (lf 131403384938639)) (node (lf 8560226109437932765320) (lf 8855401018067335692328) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108474212521) (lf 137998776500246) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1171593) (lf 3342701) (lf 7969741127546529169444) (lf 1171593)) (node (lf 93696104703966975552176150) (lf 116559507521576) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 48933972254741) (lf 9298239972726016966702) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507124957392) (lf 1130537660042870852) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 8191210140077751713934) (lf 14227767363) (lf 134151559610406) (lf 8191210140077751713934)) (node (lf 4362575901) (lf 112163608428616) (lf 4362575901) (lf 4362575901)) (node (lf 136903762026697) (lf 1144046255204073550) (lf 136903762026697) (lf 136903762026697)) (node (lf 136905775538359) (lf 6051171642093026263048) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 57727112241189) (lf 900814494413422636) (lf 130855172161606) (lf 57727112241189)) (node (lf 7822338331541218279556) (lf 9371954881531346681884) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990819) (lf 1130522263121756172) (lf 1990819) (lf 1990819)) (node (lf 140204310388959) (lf 114358336749576) (lf 140204310388959) (lf 140204310388959))))) (node (node (node (node (lf 1204359) (lf 3178761) (lf 7231862344203410636812) (lf 1204359)) (node (lf 101716168335497) (lf 1008901984982138926) (lf 14496399448) (lf 101716168335497)) (node (lf 1646665) (lf 8264916056523206393896) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 1130511268139532302) (lf 1892455) (lf 1892455))) (node (node (lf 900812293645844612) (lf 3293509) (lf 7674737328758622568468) (lf 900812293645844612)) (node (lf 1466419) (lf 1117024657037197347) (lf 1466419) (lf 1466419)) (node (lf 114362968211596) (lf 7379517379178834346028) (lf 114362968211596) (lf 114362968211596)) (node (lf 68727060930605) (lf 1130504672680280102) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 99516339626117) (lf 3359103) (lf 9076680879959936892964) (lf 99516339626117)) (node (lf 35737953558569) (lf 139649520484396) (lf 35737953558569) (lf 35737953558569)) (node (lf 1540295949653041222) (lf 9150548930943806783542) (lf 1540295949653041222) (lf 1540295949653041222)) (node (lf 68727597867061) (lf 1130522267685158992) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 29140078338053) (lf 17047249022) (lf 9003056044246666379320) (lf 29140078338053)) (node (lf 4228309023) (lf 16643981390) (lf 4228309023) (lf 4228309023)) (node (lf 794653) (lf 1130485978969063432) (lf 794653) (lf 794653)) (node (lf 2039929) (lf 82472499068936) (lf 2039929) (lf 2039929)))) (node (node (node (lf 4630618117) (lf 3162391) (lf 972854492574449676) (lf 4630618117)) (node (lf 11745468587) (lf 963877534855512118) (lf 11745468587) (lf 11745468587)) (node (lf 57729259970569) (lf 9150404808059149271080) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911047) (lf 1130485979774369812) (lf 16040911047) (lf 16040911047))) (node (node (lf 13758472331) (lf 3424599) (lf 6789149499130388987926) (lf 13758472331)) (node (lf 93089501971846011145191444) (lf 10469621788) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 62128917192781) (lf 1080958476085739564) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826438094895) (lf 11141341222) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 118209782145171) (lf 11275624488) (lf 8781695104366632828964) (lf 118209782145171)) (node (lf 106115288703145) (lf 112162266251316) (lf 106115288703145) (lf 106115288703145)) (node (lf 9076798002144061571270) (lf 9371954901322555981888) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104933028053) (lf 1130538760896692312) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 8412526040113757855906) (lf 1144021518205829148) (lf 936856481880997956) (lf 8412526040113757855906)) (node (lf 1581121) (lf 139653010145376) (lf 1581121) (lf 1581121)) (node (lf 193520556769360) (lf 1130531058946473992) (lf 193520556769360) (lf 193520556769360)) (node (lf 136905775456473) (lf 747672312182259720) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1543577607) (lf 3211559) (lf 738668411462385678) (lf 1543577607)) (node (lf 103365704237196) (lf 1080973874818842696) (lf 103365704237196) (lf 103365704237196)) (node (lf 119311039013061) (lf 8855355982071061905448) (lf 119311039013061) (lf 119311039013061)) (node (lf 108807751488355205353373736) (lf 1130537656821645332) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 9961593105863866925062) (lf 3178857) (lf 972859990132588566) (lf 9961593105863866925062)) (node (lf 9002857885867424759956) (lf 117658348077086) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16175079633) (lf 8265042160611307880494) (lf 16175079633) (lf 16175079633)) (node (lf 1974385) (lf 1130512371275055172) (lf 1974385) (lf 1974385))) (node (node (lf 10537312397) (lf 12885450816) (lf 7674737338654227218470) (lf 10537312397)) (node (lf 1564843) (lf 138550679928886) (lf 1564843) (lf 1564843)) (node (lf 66526963769417) (lf 1008918473160114252) (lf 66526963769417) (lf 66526963769417)) (node (lf 69827109511283) (lf 2056300) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 100617059360903) (lf 1080956277062172707) (lf 8560226107782356140102) (lf 100617059360903)) (node (lf 97926681115943860034904130) (lf 864776895597117468) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925349) (lf 738675560435449868) (lf 1925349) (lf 1925349)) (node (lf 2056427) (lf 107761266884616) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11208417415) (lf 3277113) (lf 134149948997646) (lf 11208417415)) (node (lf 1071961176664260750) (lf 131948912164899) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15772262603) (lf 9150593959243499175976) (lf 15772262603) (lf 15772262603)) (node (lf 136904835670185) (lf 10403102742) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 14026907785) (lf 3482023) (lf 9002758795676143108132) (lf 14026907785)) (node (lf 105015777091751) (lf 136350717116456) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311307530437) (lf 7379562419573154644020) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507124957392) (lf 16845930564) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1843359) (lf 14362894422) (lf 882806689282687032) (lf 1843359)) (node (lf 12953559221) (lf 123158724870216) (lf 12953559221) (lf 12953559221)) (node (lf 1117012018962530504) (lf 9371954912317672259668) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 136905775440087) (lf 639585921125171208) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 31338833174537) (lf 918841537910636588) (lf 972891875969794128) (lf 31338833174537)) (node (lf 1630279) (lf 7895963155152276619294) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 137998105411596) (lf 7852597349) (lf 7852597349)) (node (lf 1148555360443547838) (lf 1044909887589253128) (lf 1148555360443547838) (lf 1148555360443547838)))))))
set_option maxRecDepth 524288 in
private def p38998 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfea9e9c269039d4f4613280eea79f057c02792faa79b0f34317851708114f2e15a832ea7931c143b848e991d2219a9e3c2e90f5e0aec97e938ea78b004c01186170a060fea9e1d27f11494f064668864a76b22ac9da8654a77f161c24b53bd8bfa196a9ddc63d0f3a4ee62f786dca76f4ec432d53b5919a239a9d9c65b080e4ec698888dea75f09ac0e753ad8796182c27a83e4a63b1e5436785f88a8f0f44228931c8a8b15142c28546a52f020c94b53ab89c6150a9d4c7070c2e17e29d3c4f707c94e9630b8503263d49461e79250a7470bbc9c748e9911223a432b53a18a322df29cfc62f0a3a10229ced36700c64e6e4739399811e4e5e4668826a72b01cc04f43138c8601dc20d431186220d7418953938c221f1434353918c221f1c3435301831a4c029c7c18f27014e360c782eb04020744997865ca717063c13481cf01b64e264308837921a20da9c3c52f08354e1600b8013028d4e0e0098148a703189c03581d0a6ff1c1c3de8798882b0f4420a537d831e042417481d126f704ec9bcc86326ef23f4420537580fa1062172c77b0efa052a170c2e506aa0b8293ec08324f94dce2968414829f0de41b983751935052e0a7801f02954dc63be92caa6df0c949b4536d832601440de536b86360c945a7536996960cac59d475b8216049a3aac75b0bc21d529b3c6250cb54d9630d81c48a0314042cb53638e0e1d4a9b0c6170ea54d7e1d8830aa6bb042c0a4535b911223a20d3c18d007a095c0d35359821604b23cdc10b014a00ba3cbc7970bd21e6a9abc19503db19140f6488792560d4444a8886922b0bd44928877922a21da5b0c7670ec62d829aac7950f260c242a044e589ca1c3a9a9c90311494d4647089039232240a9a7c197048200ba994c06326514d3617581d0a697099436b5349804217e2911c633080f0f3420351a9a3521ebc3d6919aa35346a43d99222a68f0f340378408a68b01840378fe8a687215c482c8fd12094d061538370a32b1e943d19194a67f065432085f8a67b1b6c40f533b843e190403a81e8a6730234429c853266f2464410533591c621be486886ea6671964998c1cf265f1b6c46f48bb919a22ea996c91710d54cae98888b4a6530f342039327811a4c964518917103d4c8e222842b1b654c8638e8c34a63f0f3c233931d809a0fea98dc5f90fba1c2c2cb531988ca1a0298bc6350d054c560c692770355244e1bb83c29033206448943e387960f8a989c3cd08054c4648b88a2a61f0bac61d530d831a069a985c5490afd4c2631a8680a6071f7498153078796180421b83e2a60b20bc42a53038e12165a980c2b70c0601040d452ff8c0210ec32d52fd865e217448b887a8fcf1d343f352fb821604a297cc5b70776200297bc3e909314bd63ed85b30f1e1ffa979c3a301b205aa978c67925df133c38052ed8e921cdc2fc52eb91a2234c44852e98fb21cfc3f552e78fb60ebc40045238a464b9645f8848a5c71abc907412b8256005c09852e1801e001424480b2a5bf064c025861905aa08940e1480b80ae0fda404c0111016202296ec69109054b6e3ed87730ffe161438752d9923e233a96bc3b910054b5630983f4a5a7185410e8684a5a30654180822103d54b3e37486210cb94b3630181a696072bac35f8b02a54b0f4495252cb876a1ff2964c5070af94a8e296841a801b003400092a2a58f1d1c3e952c5854e0c32961c05702594b06957887ca57f00940a448c9922e237a408c8111192158a95ec10b0299200e3ed880290ff23f443f441787a2105a95dc3cf0326016401752b989c6165a93ac44f254d241e005800124e920ee48c883a91f3245c47c4815902a241a95bce351c66165a95ad2af11c14ace30d805907f14ac6466889ea4eb046493a8562a55f246442952ad8e0e1e62955c31915d9105e2978453082d4aa622a92a78c724a72952c52f08a6106a42dc05505b204b240bc81710b502ae0ac80aaa547180432d927307c94a8647e88c8a53f0f4420b529d87a2106294bc3d1252d4a6e354827e91ff206c42548b391fe22ca94cc7db03da19043228802a52f191c20c52958c8a07aa949c19503d94a4608581468243048408e802ea51f08fc13f528d8c8610761e8841ca5170f44323841ca513065432381eca50f133424c5285913620be486882e907b23f441e48f1921a23c2941c7070ea149d693a883aa5030e2c3f4c7d90fd149fe48c8898a4fb191c0f5527b801a000430386a707c623c4486889a9037206c45948c191a6230245fc819117d49e61c283c6a4ef227c4668858a4eb246446347fd8fb61ff2939c89912322382938c23f04f549be31b86808d1717743ca46898d121774345526d8bd217bc369526b8bba177c36952698c7a1e52933c71f1679499618a83650505498e0cb819906e1498611f825ea4bf217448b889690d312042cb48078fb20e3c3f5423d900e21a411e525d835a0e1c12c4873923a21ca92dc3d307aa165a92cc3d10c7e020420c5257854e495611f838706e1494e1c3825ea4a3185c1fd489390a21b6e48b885c8db31b642f386da903b207444948d7900e235c2ed48ff91fe249a927c4e30a1d4936445884592422112925c3a724931fcc923c16b248b24a4426c8d31099247e490891ea4870d541865241923e2484445523f873205a291ec47f092d48ee34a836b0b2d) (ReplayFast.packedGroup 6 0x18f498e53558c8a4d529dbc07f276d4e2e033938aa71b189c9c6539d88664e72999c62726654ea62fe93dea663189c99853a78c4e51c29cfc465287d4dbe0309440a533065494c523b8fbe48ea98cc3cf29214b3603f947ca32b10bca33491d85d6507a48cc0612891245e37293f6921f01849e9490d80d6500247ec3cf275123ae1e6939e91bb01bca1348db877e4dba469c7a1232923460c692cc8fcf1f643f348cd8c264c620d2c18d034906ae0c681aa834706340d141a9831a06a21efc3cb07bd0f861e583e087cf0f2c1f341d3831e074a0e5c18f039510261e68408839f063c0e741cd831e0732202c3cd0809102e1e6840a912b10ec9d3484f912a213a444c8d311a120e64448838905322244144813919a204a455c8cd115520c646688308d1f2474347480f923a203a45cc8fd121d221648688b8905b24644164805922e2012347c8eb0d1d176e46e85da9107236c2ed4351910a0d42407c88306a100464078010901b20340084805900a0042409c81300215256319806f0946101aa16c63f08294fb6034942ca7af01bc9eb431387a20c4a9bac43127d94d961e89374a677064c9b25301832a4cea272c7dd09c9069e30481a6a44701bc91152dd87a64b72106c20d2601202e1e7880a882f020420b52d5879e4b52952c08125494b4e31d92d28227055c089470f8fba1c3a125c19704951fee3ed87fa8fff1f6c3ff48018fb620020f4c19503d1079e0ca81e689070f4c241416382a6058a0e2c1930389070e0c981c2837f064c0df41c1832607020f2c19503c90fde1e783f687fb0f3c1fe46958fbe1a523f2c7d90fc9106e1e8841a8567066415944ef87aa13ba0dec193037905de0aa81768fd71f643f543f9879e0fe21fac3cf07e94a5603f9294a89b190ca2652d180fe4b4297ac3b525e94be63ed92f8a513020c94452b3879e4acaa49c06900de414aa48c49507f1523e1b2835f06194ede0ca814b01da0792201c625079a4edc201548d8dbe1b4aa45c833112d51be0b280e2a78f10ec9e34263843e517a0e8c627031e51bc0e8425d84ba0d5c13154898f061f4a9c0c6e10ca94de6035818f27ea4de49c054878c864a72a42c04d08a2027aa41c0772539520605180dea74f010c9d3533383fa4ccaa3fc077278718fc94e525788b60f44296831291934f0c203485d8c4a2174464936684eb0ec492b41eb843e01d40ca933b0c8209cc13a81eaa8fb042ca3e5453856a04b29ffc075043e4f8a433c88910cd4f7e1099452914708049ff485d831e0f3442e88a303a24f7c204547d861205320f5c1eb05fb0bf41b8533183fa063c967826b2661210e382851d05de210a999c18f04d61ba4999547ba65e1962a3cc04d08ce4e52a3bc5b325ad4f1e02192ff24e64e9a488c201278d210e09d87711222210aa3acb4528e710045a0547184021ea4049946fa65e196a94ac19506124a52a36d3b10cb14ab63dd92ac859f11f494e416186061f0c1a54131859e058409853e3832a4f8a9b9c64326e54e9e1e58601274d51ae01c808ea8c70f34a3143e587960f92a1ac7c9286951a60c781d0a7ff063c31393fe83db01fc0ca830903d9519e2ff87ad26cd517e0ca945ea8cb00d404754638a3210229d7c18f275d5186282857ea4fb0654181927ca8bf0c0493e545d80fa1072a2dc6010c421ba432c545980f205329f1c64527c5515e041928aa6b720a49ad8658a8ab4d6c41454538dde1962a28d33d01114fc629b93f0904f022412a882705322334438544f90ce176c44488dca70f02049c3544d87a2020429e841aa6fb01ac9be541f83fe018431887a5283d512e2ac8ba8a8930aec3d2944091df24644775447809a5116111809ea887182c27e872ca88307fc17592fd012550fe026809e9067245c41948fb921a23ea9fbc2550c0e12349fb537b80c604249bd543da65a0a62a1dc265053150e601280eea6f70bbc28e937b27ad50260c79408a86f012404f54358a0615fa490c613124150ce433872d11122422a18c16d02914f5612a848d0169248628293d49103248444083509083210447e8824a7a7063c0fd93d2a85f1c1c3c9542d8c56129c203542b8bde1b5aa14c4fd1869509e17493d688330f4420c542587a218e420cc45d0831508e0ca927ca8434e2406f541f81261c14a0ec7711222219aa0dc78306214fe603793f887f70f3c1fd5419880e505e06f9415906e229aa09c5df0dad50462c685870a7d503e1b28278a81b1a0c2fc82470d8e09faa05c48d04aa2c3aa04c1cf05364cb6996885ca80f1844343540588d24fa2a01c04309ee04241f2813b112e20fe48b883ea80317442e593ff85d207429fec531060a052a9fdc30506950b1e16782c706e14fe69e693c10127063c04953f78d1a1a9a9fac10902754e1e31c83d108b24e1a9e0d3c11155226644c89191042023a9f9c4930b2d4fc62998596a5470f4431b845925454fbe3b985f8a7db018c9e649119112244246cc91911b2176a44fc19503d5205640a889e9217245c48553eb8c72113c9f4c6130d0d4f9e99b808aa7cb001409d534d831e0184049c63126990246048800101254f8e18181eaa7c30f2c01c83e4a7bf1454173814ca7ab0f3c9ea53dd848e0dc299bd33711314f6e01c93aca7b3063c31882ef03a14f5602b93d4a7af063c31981d0a5a318ec96853d588ca)) (q (ReplayFast.packedGroup 6 0x4162846d08d009a01d49ef809f04464fda82bd131211a01340ae905729b24fdc85c86130456019407e94d5014650848848429094643dc89c863304d2147406f941508154426309942100ca448c87a8269221244b4a7082ef03a62184431883726ee22e406f93f52252422c31a94db0d0e44ac3cf93c8a84318dc3e08686a213187c31886870f8244b241cc4c7107222f282bd13102ba528c85c910900ca415c07e94d5014644bc21484a321ee09a4a1088dca9d71b6c0e554a3a11a013403b93d32946027aa55d3b10cb942c6a5590b0a92752eca4954ab80ce42dc85d81fd295553a688384212209339e6738139199d50be31b87b9285d442ea3e910b03fa43c26a3c4fd1a8d539e85b84212169539641b880ca9c714342c684989193405c85d90b7216a18942518069007e232496654e18a32146c8965467910a226a846d46700ee4f4c8469115086e44ca32fc8df0cbb197c2e5865ca9bf405c28c9022a9bb237c32a5129894a128c89454db8a124942a6cc077253d4e363d4938ca9af01dc9e954d5a04210a48115057a212415c21481f921ed52c62db8176a213441c2149108a17342e421490b6a88312040554e8d9d163a342cb5409a17610ac85b526587624992129c81310c90576898807304a6005c018804d008e0574a04814902ca52c4a20906701bb128c03494c101ba4a5431d81e904ca038c41a883724fe229c20385cb0c5e447c815848907c5037603484a3203643cca5780a301ba534e41a883724fe229ca68c3e3299f172c203544184a6005c0398149281205749e98049008e0134018913120b24084889908b014612240bf944107c2226c41780b529430954893544189e213dc2bd9122a81301cc0ae93d304a60134898912f271310848905057a1ea07e488350118f8a14425bcd0590842415a0aec253008e0134018801700e644c4a589389281205341738b7902ba4a54180944120ba4164808905720aa1894966927f11c21bcc10994c8a883128c8929021222644b488392cd0c461ea493f94412942238432e415d8092011c02680312262057482e90592022415c82992cd112e1b6c970c1fd27ad057625191252042444c84590f501460f2c966818f00ce225c44d8805105e05749704b7984a644c4026938916f153060349495114e20dc13480e2a97744940fe90f4a71301cc9c454b18132094aa57d01b091243caa04c073253d4ff693994c8a7174414244901ca7134a7c9a8d4af224a10dc889508d888210d488b425380e644c4846929f04a6027c0f78223045643c482a91070c66019c13484a32711094e039809f00e64a7c846913127fa03f4129821f20aa441c82fc4a316f1094e0f7813320be4d44892905921ea5104810862700ce09a4a1380a3281221849c5839910de05a414c884504a6222c1e154a5a992180402188e124fe0f92a49d12520b243d4a208627284e1b6c46f86590bfa449a9fec1ef00e64a7c846913127ee530ca62821f01fa52c425b84a3224a43d48108437284e189c05191130db64e2ca1a88df02ca44ac9fe85ff298244b29c4c1cf10c220dc06f80a301fa407282fc1ef294a52ec82f93890b761e7c2c094aca71352eca67905fa7124174379905ea713524c9c494ab20be43e2a67c55516f952c6a6194a50856524c87c94b1204952eea67905d20b2414c37994bb2445533e9c484c9116a1b6c98894cf224a488c87c54cfa84e43d4a498625080d509e03382690c4e073a9c4d4410de643e43199389284e52e2a66c8850991532e45d88e6a993180432c54c78c7e106aa62d10b0856441aa61d05d08564162a60c7a10cad52fe82e843720ad52f631286f3080e52ee99584c8a96b416c220905ca713019c13481cf2712038a846d131296a4232a5cd223296f4f049eb54b580e64a7c8979351272a01cc94f8223225e524c83380fd044607bca5a54b384d252cc9eb5243a4860f1aa5ad1030c6609a40e794b390c220dc06f80a3205952c613480a30c66525aa52d0592042028c87a826900ce529406f810b106e053443082e703954236039809f00e64a7c846912f16f24d462519066a59b1224983508d83de01cc94f8317045e4b3484684b7096a4d4421584a320b94d469fb8317224a422c21b9113274a0b8489587af05764d44184814b02fe2d1a9a8d125225617fc89687cf0c461c149a8857ea59b4fdc9ae92cd02fe15ec2c085070f9d52be2158421222d423618b8073253e4fdca58842b0842423488b93a505c252bc8a054b180e64a7c9fb8317224a422c21b9113274a0b8489594af85762d029a8c65709e24d42a56d49320b643dca55c63304d25246a489222a0bf189432e88df11c64c444428407098a01a4808848b20bd52a62ff87af0cbd529e33a87bf0f8a1c3c2fc54a5a0b243d48459021031e09a4033803b0146037c41a883710c2072c0e782e70bae05340838808a6a34d4439654a3845e4f7c9fb54a18426449205dc0bb005d527ea4a863304d25242a4ed26d0f254c269359308a9370b9c3ce549989461284830549781be4e240e753f7a7ee448c2159132a92322b443381cea8fb084c0fc90f8a8e319040f45467a8ce448c2109114a8cf10d42149112a89350840e954418de64492a13c165283f0b9c0a55401a11a10ac8454011907a00429fbc441085244929efc64708354f4e31c841aa63b) (q (ReplayFast.packedGroup 6 0x37c89b82652601452e81187a7205544de8a587a7226d4e2602680690c4a101c98888df115222e445388fb106e4ffc10f80750caa17342e785fb21fe0ff427893890c824c0444f826505ce037c051902b29be1dc29c4c069080e22a4950914b226e145c2b1504b81461224825513387520f1a887c03f091242ee26288b7116a49fc98894d0a0c744c4008841f21e642ec233914500d2128c3128407114e4c4444288df0de6418c262821301fa4e2a85dd0f300d244c4251883500ea004420f910f2266027407e902501464d4489f864103d2227c13280df106e229c20293cd0a32450c18490baa6a301a49f6826d282d443e879801100d244c4251883500ea107c3128407114e4c4441b88df2276443c320809d01fa07a413280df0146407437987b304261972887d131094601a4008841f0c4a101c45388850de6132488785551731443e0348625080e4c4446f88a711f6197432a85cd042643fc88752cd854e0b6a942c64503d143ce879912ea2a319543b888b911c9450685a901f00ca5202896c2470bf1421684284c481c749cc32e40e181c600240705129860207940a5826528dd4496180814aa2471eac8a85117a76a101a87fc26d0d8543d63128601276543ce41a80752515421631088b5110a23e447186c30b9a195282fd2730ca9415e0fc88dc906b20d483350538c7a527280dc7470a1520d6881883500d2004420f9131292a22b4433863304d2074c25188a7106e406c07190bd02722e6280dd0ff01c520d6008841f226220d487a845d00ee114482b90f901fa43cc37994af20361314a338838918f181c051803f04aa02d494283e2906b44c4008912f00ce107c22d845d08a203f441a902322664214051862703fa416a41ac07700ce20d4313905f03fa1bcc463942720b61b6c05188df2992407a41ac26900ce414c88b9025014600fc24480df106a20cc93f882d116a0f8c05a84c50b960a4c82d511382ca442e2dd8188a203142c09650ff82ca507c0e9505f83fa417a87bc83301b54226278804307c9202693f8069079a422480f8109014643dc4045085a24601dc84248c780ee231a87ec487260d231e2529053083a1e9c321863f2295159602184f70aca231c462927f2622533c1f250f7907200ec84450b78bfa1bb49da50b18bfa1bb432a508d80e64d72845d2410fe5421e31f841c914701ac4515085894a107431f9136a0cb019ca4f5063a9924482830c6010de6196446f86db284d417ea1386f30db6197a82ec15f02554166176851b16ad415e252841d0c7e43f2829c4a5083a18fc89f504d8c021ecc0e840118022419a825c0df29160f82623d0b7216a405c2518069014612240aed4d301bd0046008815d00ea4f7c898905f225d2de62ff87af0cb520e601f92cc82bb419c008913120be0572406c60b07c905760ae94d7225d05760ae9066862714141fd415d8022057489894d9101a0c4c25194bb15e50c4e1898c472976442c0328b7d0a3a146441c90f916f243da41ccb7d00ca44a4a4a94c1115a04e4433826903a52036a6c801102ba44c440684a3292520361898065045e07bc07e880d16fa019428e8519295a20e487c8b79a20218943e186f3080e160445385bb299920e6a5c81392981203689290f52042189c051905a862742dc25190b0826f09a40e74011a262004409b905300ea4f7c5bc9447298504de0ae8011209a415c898806b026e535c82c8b790c66184c8848485062620343e594210b021a24a0290650b761b7c31a851d2932102c99584c6901b0044898905702ba413409b94d716f2248482593a520c6416482a82e1057651d2189c15d002241348989057026e535c5bc892120964e9483190590c6607bc115905505c20aeca39937c826f530c82e94bf00ee0c4ca638627009a4e948329061013e418c17787a10dce07bc2ff88e9271d004682b815d226204dc03a93df101a088c31d809f286e4e4c0f48031009a011c13294e700ca00443e585810d1216ec36f912f0842128c80f91190146122c41c401185c253a49c480652042422c89591130146042415d84fd07960042406c13700ea4f7c898912f0856451209bd05702ba44c4a6c8137211a03f485e8065225e1084251880d0f9616040c3834d06960b9c842901f014643cc31982692891421615393a50c262484a1082e3129f0d4c18a480da262415ca6c813702ba03f485e912f08420f34032880d21e243cc80d93a50c26248405190ff263e421417084f1021200ec15d80118232253c008480da262415ca6c813702ba03f485e912f0946421c40694e8a10f44c425183cd1242063c0328269101a407484380a3021200eca7280de901b07e440648399072037a884c04d2173184c1fc508da20604dc1159111226253640f7912f094620360ae90bd00ca0ba489780fd296504dea6c905702ba44c49a8940900ca44240c791292172531489680fd211a52ec051826903fa0f3425180df106e229c430840b03a6147409b9143101a1f0c01d9461280144b6894913102ba5024032912ca1734d4488493a5217251f4a0482e922520194a3486db11be03f484680a320b612dc25191250bfe1ebc32b512d81fa4234051905b094644ba894c6270c664492884d0f5085643e285cd141085644aa846d0250856408282dc269292d415e898908d20ae52d482d94d70852) (ReplayFast.packedGroup 6 0x55ce30c81c4aae30ee4140c77b0b661ffa13ec28106be09f2ab7c1d5062155b63669566aad7523c13d55258c2a07123dac7f12a4a0c9c3da55698b5e559e1dc880083cf19140f3556589d6044aab1c3850fd1558603d81e4aabf0e9c3f948878eca0a8444387f08e171c2c277529b81aa4a6aaaec77d0ffd1fbe35887eeaab718643f5555987221fa2aabc67b046d55563a087eaaaa7077c9af48139026220aaa8c39b0fe1553e1c787e8aa8f030caa3554d847e0ee413f554b874e54e2aa4c6b10fe5551e05e802eaa8b161c24d55438b1a126aaa0c1c705e554fe43b8848aa7b185c1fc553b91b22292a9cc6af0fe554de3b187f0a6ff18f49bf553583da08d2a99c1ad05b91ed639087b4aa6301ec017552f8196097aa96c5550b7d491e1d392470fe122ce3218414895322cc254552b8d7e1fcaa94c4e30a15549e1af825aaa4b206449255238ede1fc2a90c3a10eca1fc2a8fd26b0c6a1a12a8ec63b03cd23064608928aa37190ca4155198906165aa8bc5070ea9545602a81bcaa27075413c50c18c2a06fa7cbc081253d3e568608f9700de01b47ca4f97a1823edc0358f96a183017c030806321814c9603084310c66023c9928408aa23183c9fb550f8c2a012c0e0550d840a4fdaa6bc45d29ad4b06a3e82b92581474e308861323a5542e02e8088a02f042c0279016825f013c09781530b2d5426086802eaa0f042c95d55058c66073aa81d33927ed50e6a5e865c8ba301ec2e8415185ce09940b6807928720542a18c079286154063798658a9ff0eec2db87fea9fb16bc3ff54fb80fa4f0aa7cc6f50d0953de0b68150901b13f440654f58c36117c98c41eb80f607aaa79c2b5035150ae2f4942aa9e300d421e911aa987186ca6154ef8a5e1072a72c2070c1a0af4a72549d80aa5272744c60f1d1153b60288104a9d3186c02c9090a9cf01fc180889ea9cb06a4a49d49310b1538602a861905b2070aa6fc05307ed0c4e2268312a9b7180c9fb54d58c3601641fe52dd814e4b72a69c86f053153463128433006e180ca5d54cf8bde177c3ab51378c061884374913727ed5336019805d0119531e08582d30259517e10c945ea98b14bc22693dea98701641fd54c18066188437394baa04b40940d454bf88964c62a5ec8e7272e0242a5dd39b0cb1500631086e709425002a5ac5c70af552ce3098461263142d602c90b4a95f015ca6d531980a64c6285ac21d2169511e3099446a75f18b49d754ad910a208aa51c13b0a2a1072a4fc81f01115276113861529330b4c0e15275810649d2a3ec2b928f9524e9cb8088a917020495354818c1e0f8a22ac63908a951f630681a8a8eb11fc34a52c1a5820cba812d025023151ce31c844f272151be046933d039d51b63e5846b0d11115622a9364a8c718e43e5945388b21a1aa24c7cb0d05511e22783f8a84b191c0f4541f8c56018c01984a1080e4c9404554178de610ac32c541585d22bbaa04c5150b8e1602a00d46d080d4ff624284e0a7ef00f4127930ca793010c15b81a8a76b11c4025822927294ece43f8330a71701ac1749468a71314bca6c535d8c32070a9a8c045084a06a495a9366a66b0a6499a865ca603177494e52ad8096027a8a5c38724c1450e065849ea28301d404f513f8452012c03a90b4a27318540e05137a55e238432c5129894652f2891c8a1102e06a288fc22b013d44760378633275d446e27b83e4a22b4b0419850ff8a3210a420450f38c1e4c3493b83e4a16b18ec30a9091913e07a40e182750381418e30d81c2a0c3186c0e0502b80ee5092408c8111151409e03b92a6a04b20f442b501f862e0c441748c3ca02f141c0965015804a04b2744c04507ca06a42789452988f189c83048c98c4e080c0e7483580c2080ca3248098c6601bc13584a12921174613b85658c824a4a0f5c27728e105769fe8838826301b4a3140e18c8a0c2495640dd8e0a4eb43b888b91139004683388350262088c03a80fd0c7607a4132801108d21174238841f22621744251806901ba03840f590230146122401f815c83d701d4111863b03d2099407e84a301c201a444f82e703d6537c80b8405114e22a441b937701be003c09d41eb80d2128c051803f01be311c41b8519114e1012070c06903d64504a0a840481bb17440349131094620d4098822300ea03f431d81e904ca00442348471083e4b4494a80dd204644e4051862f2831037603484a3101215949ae816501c2037441b803f114e4f34815456580d2128c464901d202a448c2de8564919301a425180a3007e037c825883709ee229c9e69090901301a480f911f0146505c9e645d18262004422e912e83d7445428c90b4826320d4008841f226243cc251806920c64ffc07e81312286409431780a3080e229c41b80df04ca4c04136913e826344c487984a300d2004420f8625080e4c4446f88a711f6221441b88a524fe418c41a8075043e03f41ff9129226e119c46486f3099216ec09886550f3e15f427881eb260209948a080df00060f920f5c4a300d2189420388a524fe07ac80f902707ca000c9a841eb894601a43128407114a49fc051883926a2446a098c62501fa128c2e685d10bfe180487f911d1d123a1c404911b03d601242838130a26f44c42518069083e189420388a7110a20dc07e93ff07fe11cc37984c5090a4e248a580a326a2)))) (q (q (ReplayFast.packedGroup 6 0x10fc72949c183de1b94025815902ae4aec0188de91b26181c34d8de1043a37e431095968d3705640aa826b0c5a01840e78865272e03bc058d50b1ba502be1ac836b04be16540ab836102b21a6c057819303364aec4e0802f093a0f444e180b104aa567c7008de91bda3784acd827b0dca09ac6fc8a23045219f46c98427143102c61e88595093a0dac0a983611bfa3d547768f0b139a09ec758826b143602c44d449cd8c5600fc0f7821b043a37047a2842700c6023437494552991270e1ac836b04be02bc0ac81570b2a4aec24e869b06c227f44e18dfd1eaa3bb42448f25139a27bc07d827e939b09b407d8e2e93870d641b5825f0b2a05640ab80af257612740c9802f03361a6c1b0959f04f6270a057c69b06b20dac12f815706c205644fb8e1513fa3d6413f827b032a00bc1e78a031c2a054c4d383cf1bfa3a4c77680af0912569c7928f4501f227341038dc09eb338540ab815913de3d644e18f551d2609ac01e8eb1032a00bc2f595a703d23d140f789cc938727bc0ac815501de055c0ac8df1032a00bc1e789c29eb327bc0ac81551c02395e13680ef1ba5385670a95991bf927de34d835906d6097c2ca815706c2056424e83cf005e065413d8a251be227bc70a89f71bf9385612782551d2537c66f8826d04d23ad26f8c5950b16164470a826b256d28960ac815501dd27de6f08dd31bbe09a412889ee9383055c0ac89c08d3727dc1ac836b04be56942ca815702b21a6c12882551bbe064c95d802f093a37a41e885e31bda07040f78a25139637c4378842114e6295c04e867d08ed289612a83d11bda05640ab82511bbe4aec6f48595093a37841b583611cae09e46e98a2504d21a8c50d4e5780de18cc07c8d930072109c5024a259bc20dac1ac836104f2374c13487e9144928160ac815501de0994a3749c18382064c2f1802e8d370d641b5825f2b4a27dc34d8595093a27044fe8a0381f6272a500c399078527f60ab815913fa27fc01749cb9396122c2438de8939737c42468ee093830dac0ab836102b2055413c89ef138600bc50089c1139627f24e1c155140627fc4e189cb81b238742468dd28d3727dc1ac836b04be56942ca815702b20f3c95d802f0bda28045028f59093627f472b89cb2b5202744e5841f02a626942f985ed0bee055c0ac959314121a6c2598df11b6a44c478080af2b41395e72b84691b4b4f440f882071b494f4674181fb1b413d6623084630462272c72bce57041207f47414e579d2207c47564a0586b20dac12f815902ae0f3c01785e52b4a16541fc849b1cae28142f685e503de08240f894f91d59395e0ac815725763a0c07d815902ae0f3c01792bb06c25634709826913dd28160ac8157079e00bc4e581551382280495d8361140a08c407c958d13de036471d4a058be617b41b583610dea1b5c07d827893ef0d641b5825f2b4a16540ab858b06c205646fe8eb11cae00bc0c985e50bda17cc749824f03e2272c9e88eed2b523c2c50095ab07f227dc24d84011eb2281442f92af29b63d1437a86810da61dec3ff55ab83260d641b5825f0b2a56ac4fe849b08c2118c11855ab8be617b42fb819302ae056404e82312b26118450484b31e4956a694e8451089e08c29e8c35906d6097c75881931d2607c46fe824f139617b42ca83d72a22127442889fd0db612247928f591e164a74954809d04613d660ac81550c6601bc7ac4e5786b20dac12f95a51d6237f40ac8155079e0f447768f0b007e18cc0378e571d26093c30781f1261a4f444284e579d620f44785806f0c660f3c776803f0bc605640aa81c1038a07bc72b8f4504523704213808d103e4f4636d8f59826e073c9e88e2e9caf07bc75883d11e160f3c776803f084a180472b8f5925620f942d0c5a107c53d66319886511ce509ca0b8e2f01f23c9272bc3cf1dda0f4478584250c9607bc758806f007e370411a82d305aa023472b8f59104249fc40655a582ae05640ca802f2b4a3d724e6c3cf1dda183c127803f07a23c2c4e682231b82109cad055a787a23c2c1e78eed084a082446889f9139a216404e93971b82018c04655a58b2a0f3c24e959f0b2a0f3c24e825113fe38341e795a3891a3bf2ad0c0632a05567e2f183d1079e567c12a89ff091a122c7708e871dba070410d821d1b5a3ba421986ef13f21374505559f9bd237b46ef8607038207bc10d821d1b2637e401c843f00c61bbcacec6252975566e7008dfd0bfa0d641b5825f02ae0d840ac8de104f609ac4f782511bbe064c95d802f1bd20f446f6806f084a4cca4f7c15702b227bc4f6802eab3309446ef5399832a055c0ac939903de08546c9804b005e178c0e0539982b2055c95d8de90c420654acb802f07a2178c6f681c1084a086c32c8d9311ce00e40319398ab2f05640ab92bb1bd2012c6c9843f2b2b52f432c47e787161f9a408c51710224f320dfc2d5037d564e33e8231032600bc0db85f885e30e5417883c32b2321dc447558f8fbe1a442cb558d832e065413c4125824a1d1c289558b827a0504017557f899e138c2b483e92afe142c91e92ecab13091413f5587879e0f4c24b55858e721d2c2fc55838bd217743ab558182c652bc24f557f8cc6103423940cd819a058aabed1bd1fde109c8ef557b884210e47e355798e7e55d2abbc1d504f955d61c887eaa1f73eac89e820321f5) (ReplayFast.packedGroup 6 0x9fc018801900360d6412f825511da27ec4f9848d1396115476e49f38b1616444f98e871d863b7430a945f27c64a2ca31854293e709540a98bd50c0e245c4f988f493f73ba42468cb701f61bea476c8ed1dd2181c48b848d084e27be47a92b107c523b631583cd04aa1a3431d89ef1d0a3b0c30a8607122e12342fc88ed13f61c0c46b49ef8c760d9c2c892d127c627bc30a8a038bf227f60df870e93df162c1ff85910a923a1c7328e97091a147465949c38032006c1b3859100b2377c7488e850c76184c9f185f90e1e4e44a39841f08c23a2ca0f9130904f1a6c0f7836b06c202c413d858b0b2a164491d80af0032006c1ac825f06ce209c4f78d9304aa27f41eb89c3041208146de8da90c76184c96893e30bf236746e5870f272251cc23084651b6215046da851d094232f24fec9ef1b2609541ac836b04be02bc41380310b2a054c24e8dad0c0e245c24688f517aa27ce95885a507cd27be1b58361016203dc13f48278b2a38046e28255009a280a34dc36b01620994057835904be1a6c01888270dca27bc6c9804d009637a470a8ddf0c0e0a6498692af10d927be3728255053221b447792af122e069c4e1c9c300b201346d049c39b5a012c74348278b2a38046e28255009a127450c8ef08d370dac1b080b104f609fc13280af0062209c70a869b0c124c3442a886f05321b947b2482786d60d84058827b04fe02bc1ac825f0b2a055c0ac92bb093a01540ac81572576099401889c313de1b944fe88271bd2109c4f949fd8dca05640ab92bb011a2084411927f10de0a6412a8de91bae181ca78880d07c637d470289cb273237e410e863b08d64e4a4f7c2651c023bc412a848d182e06cc0ea8219043a32546508ed11e920c74377843f2669270e0ac8157257600244e180911042208c93f882d10de27bc70093d51de127be02f80630dca27bc14c82551bd2375c6f6860729e2191c1f18df5254a272a4f7c6e50d1a376c7358255091a49ea4e1c063083e27cc4f789c31e1d27ce20f89c31bd927be3728255053221b447789171dba270e32393648d3700c42ca858b0b22385474a86e5193a0a6443893970122022420f8063195d02c6057835906d6097c34d8e1513861b944f789f31b42286c05889fd1d0502c634d89ef13e6286c0588da106b20dac12f80af13861b9470a803102b205546088c9d252632ec6cc882310de300c6454d999c2a00c42ca858b0b22542c0448e1300c63a3422a849b2262122c5874cbb80621b946d08c9d046e3a441808e6500be022431085fd0dca16542c5859110464e5c43788e718061964709841f086632be9b28e8c993b187c323863b1d163a4403185fd086652ea608c15902aa30441368c8b81de384a50dcda103de369410a81e90c763a424f9c9ef0d3627cc0f78da5040e08240f4863b1b7927ce058835906d6097c057869b1386385437281a710aa21bc601815902aa03bc71d40b193de0d641b5825f015e1a6c4e18e150b1616542c8923b0062377c6c98609040e4c3442886db143602c46f086bd80c24eba058c68d0dca377c3048031040e4c3442a88f10d4e4abc4708859272e214441f818d0032006c1ac8367195e37e431d82212526379435e8de913960f2c05888d70e0617e430886711c0a0b7415c8c98816318ac6f6845501611af66f28ddf031a006400d835906ce015c3098dd705b617e415b870313e6322c46b86290d7a38243c38c9c995f188432c841f087e10cc2238de91bda37d402b94c527be4a246eb8ddb0a2a0b9c646c05f27e9286e1ac836b04be05640aa8e57182127be1ac836b04be02bc34d89c31c2a27bc6ef8a1b03de08240f88df91382378250dc609009a1b943468031261a2154478886f0d4e272c07c8c031ba527be2ca80af009a12741ac836b04be1a6c4e186e50d1a38544f78a1b0c12069c42a88f110de245c35389cb180603e470e4c0384da0a6250dc04d1d0e28662468099182d27be02681ef14323a1c2468c8d04d627bc7414a1983de013410481f1161e123477489c11d41270e70a85951c023a5450c8a1b1b8a013424e8ef1091a305c10481f11385286e7008031040e069c42a8859105e286a511c48d182d286e9cb8a1b01f6542c7194a1b9c0216545114a199c0200c40f781a710b24e5c50c804d14363712511c49b1e52122c5114a1b83de16542c5859102b20554a858a1a944716542c5859102b205546468c03016a035c50dc0ef256d2866700859514071274778848d161d1a6e1ac836b04be16540ab81592576127434d8ef1281638024e1ceb51e92270631d81e88d3716540ac815725761274057804b00620d641b5825f0dca27044e18de91b26181c34d8de103d2187c31d8df9042a565a34dc1fb0d35270e0ac815504aa270c2468c8d13de03bc6f849ef991a162c1b081e90c8a200c65d86bf195d270e12a86e51b5a270c75081e90c8e18ec76e8ee900c610cc2fe82152982305461084dd1dc1270e13581fb182127063728055009605640ab92bb006207bc0d989c104aa270c6d689ef1d4227f6135862d00c20a6499681ce93df07bc0ac81572576086410e8ec31dd218844f789f7a97a4ea24f7c36106ce107c2198445088e3b747708ee525124f7c32392a5139b14b418749c384aa054c2468607122e32345ea8c9511ea09ac95883e307ce045c7208d99043a)) (q (ReplayFast.packedGroup 6 0x3d2630093db0f5a417a744d27f255e3a227a2c5fd27013c9623490269e1701d4111939e9e0f18ec1118ef989ae1a1277ac6370f7e1a1a778c20120993bb603992bc9dd304c49e0938a9dcb01d432294e89dc318fc3694edd8c461e8432d4ed1857a06a2761c5710fa93ae603794009d6b004c94e4eb189fa0af461a4eada78a4a72753d47b039d3a86369877b11653a7617481d09d2f01e40774e958c1e011474a4e8780de3a1a74ac80d057a448a749c63300de1b6c9a581ce9d2318ec11094489d1f0114307930c9d1b008c9a44c9989423262743c63329213a1630793c89d070884a314e6b80c24cca732c60107c53976319890e9c4b028c7124e57894a35c240ac8152885394e31b940499cf09bc2538c0599ce30126d4c15702b236a2723c0fd0011390631e86d69c67107c9f34e2f8f562042715c60d057a4092712c269026a527a710c101093938762a093a09c3307ec13482e92a164cf40e54c238c2e308a70ac8932619384e21384069c13055c0ac8195010600ba702c60f008a380699c930c9bfb085c048480584de18b425294968baf107c0454135831e20cc36d81cf0396036c2eb8135100937e6a3383e29be317f410186589bdb01ec0774de9a49a0f0a6f2c083284937869f185429bbf10ac8944ddb8066209a6ebc26b287a4eba6e9c1f905d2309a6e5c2550dde0a626e2c48d015d37063748a5e9b3b01143078d9d2a2136b62a194d89b53178c2f2802e9b43019c82d4d9da4ee0f8a6cccbd529a621526c9c24f226132f622894fa9977055c0ac83cf009a00ba65cc6eb09421312659c033011532c602f81090116207c41f94a2995f1cc43874ca1843a1a0a64ec08d267a4eba64dc06128a24eba611c45f184532663159328992b4c1405a49f993f2292414a8a5e9917081ca884c238a060fd2610c06329a1305e0379332982301a4a0c4bd58412536a512c0630811288e10a80909437188c3d3865a9433018c502c20b011d280e0ff808e93fb0bac51349fb8a2e4c924e5c4650f961a1a438d31507c500260048f5c8d37114c9e1459180be02222c5c41f012102be05180b480130d641b5825f015e00246e78e0d0b2a013424e8103009a09544e58b0e84ef2284058c8290121002670680b1015e00c41ac836b04be002434d858b00c616444138e2b144a099413b8ead03f618cc0e78a0510be109c9578ee9034e0164748482780c61bbc2fe8215086656722c8c063006216444138ee900b23a441039493034d209e21388c68b231bbc2fe8215086618949ad94cc8b1700c441382551e0e1bbc10a858b104221b414c8265144a542c710458b8bfa16540ab858b0b22056493f92af034e3a3495d8edd091a10fc1f148278b2a18fc94e841f0896114c24e882701f627ea413c255118e209c77482650dde085414c94cd272e21c24fdc2551c3a38ac24686ef09ba32da413c05d118e3ba4413821504d2232499e94cc904f01747748ea11dca1bbc2fe821503d25334a8193971d0e239c10c865d0f663b0a34dc00904aa02bc018869b0916272c79080590dde085489894db10aa2164437939705320994512950b1c491a6e34d85950936002404380b1015e00c41ac836b04be05640aa8105104e3c84780821529f6107c07782771d4e01843138a04904f09544fd469b8b2a126c0048255015e0d641b5825f0d36209c4fdc6f10e0232da413c06307fe021c0ab81591e421bbc10a94d1086644c465492bb08ed1a6e031848b13963c8402c86ef042a53448984009816202bc018869b0c12081c9fb8859272e27ec4f982070c124fdc42c939710aa20bc12a803113fa107c044800900ba02d4245882693fb081c30493f710b24e5c42a882f04aa540ca668009016a122c4e58e251e02113ca7d49fb8d3602bc95482070c124fdc42c939700623c644f9c0630111270e05a80090111209e71294fb1e011a6e058863504aa02bc018835906d6097c2ca81570b22056434d882703de3a6495d80550c2a06cc113849d13862c3c24689cb1d863a8437a80610112207c36d80931df21c1c3dc87570d0211ac28649c38b2a12741ac81530b221fac28889c3192a2f5465c8cb10e4a045c72e49c3891a272c7618ef51c8e1bd415d8c990d3a326a476c89907c5209e34d8e9904aa02c4057835906d6097c2ca81570b22056495d80550c2a127441388ed037e1fac28889c303f63a847208eb9091a13f465849c3982e308c4e5869d0dea3082476c2551d3a3b0c0fd8a22904f095410888ec8d3709541ac836b04be16540ab81590d3608444138e9925761274476d5a3182d209e10e8e988d371a6c10e82211d091a6e058863504aa02bc00c801b06b20dac12f815706c205640f581e9113e209c95d861521821a6c2f786c7281a4b4c19b841f1c323b0c463c48d118d209e0f5808706b20dac12f858b0b223a1496893e31cca3a5c08286f528da3a3c2a1851b16291a6e0f586350036055c1ac836702b24aec02a861521824cfc34d8e191d860b7c2468735118e107c343469b86ce16449f189fc816302bc00c801b06b20dac12f85950b160d841b38591247602c413d869b03de209c1038215042227cc4768e951e92270c76849f386ce16446ef8df91bca270e30a863b27c6280a476c595015e162c2c8923b06d60d84058827b0d3607bc4138207042a08444e1849d0dca) (q (ReplayFast.packedGroup 6 0x71c13c5643868a0f1a39ec73d0fc9590631c85f8ac7f0d5418755eb8e7e1f921d9c3b32bd558f633f8234aad70ec40ea83392c7a213449487f12abe1d74354956aac7b0ce41d3961902d20354099963bac7644a2921c3a90efa490ab1dc365267158e61938bbaac6f012cab9491587421dbc48a93a0ac6b077c13c5633855a0dc2b18c23f24c2096c028962f8c2a070ab16c2af0e661392a89c4cf2a25531631d94c4ac570e541e1529b874e4a6aa0cc39f283154fe02c906285eb04e417a953f02d158a630887528e871d0c2fc562780a24d72b12c3d5079e142aaf9c051009e0b6a397d5f311151cae39785cf0e5554e61cd9538a8c71b3ca3156238c0606a2b10c0130251587e1c587eaac3b0b7c02a82dcac370e9c0b45619874e05aa32fc6db083e197ab0bc41f2701548ea918b6cab5356a45b64d698d4635a2b0ac4a320d5584e206847aac23185430882e0ac1f1aa406a827ca87b50f43f9560d832e065413d560b8b66200ab04c2db2bee0702b03d26b038158160ec827c8feb1dbc3fa5603854e1d1439a940aa7bb1f7c9ee55ed875657b2b00c4e30ad20fa428555ffabfa01fc13c55fd84fe09e4afdc641113d1c4e38988d6819b0e24066468b8e0e1a2c3a855f99182147aa87c4eb0b2d047e1c4811f2a1d29c60c9819905b929be5378a71005d55761da955cabef0b6c30c82de86a321341a855f5a9a20dc2af9c91f0fe1493e2b5924eabe316d40bb55ef8efa0c3aaf6c37f078d57ae2da814302ed57a63218794abcf19ec38055e58d921ff2af1c6c528e957862c7850cabbf16dc92d55c38c6a570aaeec7670a45576e33186faaa4f23c447147efaa4e0f1a1cec39d0fdd57661d583c6ab6b17ac2f886d283730e1c0dc95b4abaf0ebc1e355d5803600b409455d38c761a0aad0c75d026656828aac211042a07ec8aa4fb583f23ed2ae8c7652359573e27487750e6a540aacfc3a72b3e557aae6c4251fc149261d39248ab970cfc1e355c99f8607f480055c7854e0c2aae2c6650bf1570e31b8802ab5756ac7e155c19db63d4c10b8dd0ab7f18dc3ca55bd909a24a43f84d75874e4e8409c959e8d671acc6ba55bba2ae3f0c1059102ab730a9c3be830cab6f01cc0a655b5808e0962924c23f04f249c406a86a924914a1603a9284ab6701d444f5357846e08bc03a93568acb08dc11780750ac956c63be94feab5f13d48c055ad923e56b23b6c76b0eda537646b94dcab5b54ac5cd55ab9f6207dc80055a996b20c7c57d52998b6e0eec94c55a78e8255d25ebc37706ea2f5a3f7c7650fdd56960d6825cab471b4496b4f65a5f21b147b2550f83660b6a94cd2992a1e51eaa1ed43d125556863f8959fa48a05a2acec19929b54a6eaaf929b02d5566e1c381bb0e8a0b72accc35d06a60b7aacbc0d102c50aa60ab82a924a9564e33987450fa556368b490dd05d2464a066c11f0199555626786faaa9301fc0f455338ea20b7aa98c11b023e00baa91cbbb06422d62a89c3e9093d5446926816aa53307b494c807b069d504e2ee9412aa1f174494c807f02ed44b61b2835706d644b2a82cbaf02722b82a81c2ab0e1d205640a880ca9e30b7416f8055038132d634f8cb4a9cb0aac39a92daa8ef1deca3b54db855200baa69c7450f9d51263c69448a9a311fc240824aa25b498c8968370a99b014489c54c580f6227a0b3c13902cd53062f085dd0f3152eea0282e2a963090c2fc54a380fe4a62a4fc1bb04b9525e012814c83cb01d40f2549187d2125a054c0a9049552061628370a8f716dc1dd8802a8e7048c0b1546d870e03440b182d304b9518e36885f8a8931e1c2fc5443848651d2a1ec81d0785509e1cc816aa84b0e34068825ea83f1b3ca3a5419827205a2891c387035a448c17154178b1a125aa06d0610382012c23e540b8bf21e040f0830ca80b0d9413054018e2e23623c0c7770f0217e29f7c23f04b54f9e36386cb0bf14f7e1039502a7b70104a72510f8842443a17cc42505f13d560208f549e93111c7a44f0788de3c1a774c6331dd13b9610d8ee49d7310ac75c4c9b83f6326a402c067100938660308e189be3189c6f84a0380c2280a50cc43114314f562159400a6a3183c9a853d18c4a505a0aec43702b9311e21b8c469de310ec77850f5884a43d29e4c3a52a913d163108f449dbb17fc76e4ed18c1a3b42709c0631c25164601a85909397184c4e55137870e54ca41ac4471069446e1049136a1ff01b487f4c21841e3082879c04521e508f6021911a826f019c09b4191832208f29d0c3a12a454e661c59554a7030114a40537380de54120dfc619037d4d7e21e93da901b010c40640e18a620382189c05706254d6e0fe9426a3530f449b948eb80da23aa8ccd1a90f421ea43d391989c130f44704506180b241829a5c2292a1d44262349108a693020c9ef533b80b24cea3f8c3a70fe14ce60ea935ea65b16bc1da87fea64b134c2e4528b818e058a93dc6cd25f137d66fb8df50b2d148e2918168a4770d7c1a9825aa2530ec4a89512386ca0d540d6825aa0bf09ec13f80a52a61416e1af835304bd41361dc86cd0ff940963bc93ee9ecb0eec2db92f90ffe1b249f7434f877652c217cc0390c021894047939d1042207c93f931107ca154451242f785f20d3c17b46c18d1a1b027acc0370c064e727aac4f9057a0462464c0611191) (ReplayFast.packedGroup 6 0x15661ec866d0c2a19cc3e087bf2a525b6c27881870ab23072b79c20522755b6eb6d95290c2619b430a87c10f721efc5d387ef2d965bcc2ce818719695bceb738e219c42125ab74d6e91fbd5bc6b788fb103e63f3ab78d5bb1fbe4d242118feaadcf163428556d98b0a1722b6ad6d5246515665d38bb90ab22e02a94c3d90c2618543e096e72a525b6480381032ddf03f424f5177808a07ccb77917710b213d4b61d2b107cd54a63df96e70f7219cc30a86132a525b0ab77c1ab03e60ae48bb56edad9a45840f9918eaa531a7cb6e8c1b161a2c5c2a98559162a54a458956eb808a13d415c9314add344841059180adcf18543e096db0d3e1a743f78b0eadcb44c48e392112dc6011427a9315a62a0f9ab71d13124220ae48c956db87b218543e096daadc346948a481f322e55b6e8d2820522915b668a4820b23495b469a4878328455b0e1ec86150f821efc60e5621a33a44ec1058ffc983b44ec102919c87b319d4309866d0c2a1f043dc87bf2da230741ec5115803e588260ed6db18371354b6743d98f7e1ee43e086730c2a19b430986752da25b6c1df85fb0f3e0f6488a96d90d3e5b84b61879f077e5b6434f96e118361fbe1c087ee9837305460d85532a523072b70cc1f2dbb032c12e5115890a473491296e1239a1c948ce913b077e011488a81a8adaf060409443d98f7e1ee43e086730c2a19b430986752da25b6c1df85fb0f3e313c63e96dd239a5b8c63783d9227648948ce87252dad5b8e6278c7d2dba473424284f12dc344ec912919d2dbf0114a3e9277a4ee0f9ab6ec5590aa631bca948c76adb72bf457a869d077e1e7cb6cd233234a45248ea82b9008a5b5e88a947cadab487c27a91d4ada74d0c39556d18cea1ee4b658b00ad9f4efc2e456cda25e108c89056cb870a1faab64c3b90ff95b1e31c8414a5d716fc9759638ad8b0e9ca9b563786e658dab2bc07b138156e619b95b885f3018c17c4f59841e3d626efc0691bbd286601b8a18988f07f46234167873e059aa0fc247283d54ae1d2952a9da3010476842b18562595a1b5c36b06b2097ab06c037226132c601a8cb090bb01bc42e505fac1a417a09ac065026903763d180dca177108485d501f8266407aa53c669294d210e0378842a8070f2ca0147b587361ed2b5fc52f2d7d54263a39625024a406ca848512ad87156457956c19faa10dc7fc544b8abe512ab57c353061d454e30996ae9f6b3ed48a981fb1f893ed61088fb492270e6448956bf8102106ab5ec6470bf15aee02983f8a9772f242af8b86a30f4a5429f5165841e07d48b24fc79f8a10947e3517da2fa109c8c341bb8e8a06ea30ed4bb07ed06ee0dd861cad73163428756b786ba0d4c16e56b5821a04a2b56c1f1040e3ee2a39c1932d591cee1c4947285570aac39d56b3887e46eab58cc890abe3152b57c05307f55ab60cb825aad57530c24f56a980a6126ab53c3892a62058a81dc251049e40eab52cf051bee36ec79c8ddb1e6d5a8e308861505b95a8630983fa9a7316742cc8d38a9770164a5d569f8b3616645365155871656143f54fb3a2aa5a7c0fe82131f655a7e8aa8fbd03f23f2aacec3892b3a0b7c16e81932a615a561699694ad3b1ebc9ce569183265a42b4dc3f9003217e2b4cc0c5005d5a569599694ad2f01341fc569585aa14425f3c59d0b3e166c5f3473b8e761392b49c2e105be0e1c0e04bef8b3a167c2cc8beead230654116568fa3ba47f42198fecad1b0d741a982e299531234654568b86f20f0ab44c2e9258154461cc9510ad07156c5604ba3ad0615542ad8ba2a9030b34a40568795de2bfc1908af0ad0b185c3a854bb870e014c02b94baad072ecc2a68ba8ad030d941ab82e2ab8f01e403d95c6a9b70e240a9926329b60dc2b3fc5e90bba1d42afbc1fd26e537a66f4816a95d70a441438aeaaa6757dca99567d911216faa4bc01d292d59ee2fa85eb0f314a6e48f8845047e0ec494d47438e661d0ab38c1552ce205da9b6d06126da127ab3cd2ed0fd55416a828b58acef18643a94339a0ee41e43d9906a85670ce419f82b2aceb0cf40ea948f225159ce30c8758ace3599c1b8566f877656c4140814cacdb0c141a35667860e599ab35c5b3100159a62d99566accf043c38682b2accb0a8417ac39f05e9245609c8914ab2f0e34acb55a1870206ba3fac1f71fdd0e861d087f4ab2316d49d553b9870a4ba243bc877168d0b061b982c0857f21cc15f531b8c864c6a99cc23b06f6203a80ac5e92771363600a9014835f0ea40d74d6b84461f526b4c3b103aa0e9c99c95a1061932d665a8d6b19921a846c64cb59ad21a7465a4d699ad23312179c2a1072a58acac882f2a49b4934b1556638c2e1d5aae2c6712b89591e3bd9646acc3165c2498510acbf06c412e565d809e049ab21c3af2c85596e1aa825e857f045415f5659855e0c32924c1d507624922a1ec39b2879595e276870eacab0fec24e42f185420bc2b29c3b70bda17cc369960c85e30c641785651908a247c94d564f86e658e2b26d5270d4d592e0c98195045d06be19d83c6819f06bc067825c99d31abc67456498c4e51a2b23c56b275556b61d295acac730e6cb1bc32707855506445891f2a6d1fc63b287f0924b19f43804887845e58dc11a4877ac722db23f8c3a1063a0a843f89247110e249406a823910ee550413c56458472))))) (q (q (q (ReplayFast.packedGroup 6 0x3b6476d86370cf219fc60a915700f6227c0f594e90f06469c88882070dd631da60aca45115a20a40fd809097a31f0418d87b902a2433c2278bd1288e121402f810d182a464ca5f84552066469483580330146022c410882d195b095405a4c158c6e1ee43e0810d0636113c5e89447095a30541fd8ed91db632cc2498cad0a0132ce18d844f0f721f045e88c41288d32b629b84149883043431b849b11664a9c23f87751d1930565e883fb17c7493c20a4bd1a356015c02c82e12132444415e8b3c8fdf13c427c83fb00ae42620a8c31b0f8205448c7844f289905463e080630fde05448ab47ef86361f043dc91ab021a4a5433f867b043a4444306803727be40cca59805323260fe48d286f104a2032c656415186361f043f7881f0db64c4452285150c661f040fd813727ae4dcc0a8906a8fdf018c3f788ad17a2464ca59903308df00cc2374bd180c6525483580f3196640ca3f7c63310ce1fbc487906a8fdf01e4433816d03f6018ca3293d721320b9c94844198a32158a18dc7c123021efc8ce87b9235610647e7935f114220a401c831b0ce6455c045806300be463c867944d0cfe4a52339c06108df07ec046441986361f043dc91ab2302182c3df919d17c618dc237919301fa40cc24483df112e226c4509311110a205c33987ef17a2463c03b841897a300fc2448cb9234e29148ab929500ea07a40f590cf04ca41ac03684a32095291631993468fdf1454a6b918f0a32433c94a9157292a03dc835467383de08a49fb911088df0c6c3e087b923564604305810d0c6e11bc3f786850dea46948d3867313df123401f89ef122d1fbe18d87b90f821efc8ce8be3230207bc114911121e6093c339c0ff20650c6e3e091810f7e467431b841f0fdd04968e3842323cd043618d86130c2a1f043dc8bd110fa4abc08691a5229247546209232821b18dc3dc87c10bf619cc30a8613024a043418d8a4517a221f49578d270cda177c6928c152241349e69396cd182a108c022918f28fa47e260ad18123b20ae412881a497a32914086861317a23054693d1d5084647d260acbd1148a0f6418d810d024a19d430986150bf61f043dc86370f3e5b346938423008a463c8fc947d182a13d442c869d2d85349e8dc918123b20ae412881a510a21b6c198832f051e0b9c9b995b322b9344e8c091d92242434c689915c9a4b21c475086e52299344e17482b9065d33fe39685d527152f4631b83d90ce6520a522c3d917a229143df91ec948b1efc30a8613021a0f648e68a4510aa20bc90f913b08420114128920101fe03e48208dc520ed29163df87b90f821854309831b239a291489a9197243a3106022947c948b44ec438c2511d1d0f6630987bf07b247343df83d91ffa1efc3e08673021a0f648ce831b0cea18543dc8039084e1e7c89d922525820b9c60e43d98636043409286750c26185433985fb0f821ee43cf83d910e229148068fb11f9e305602284f505725b4ca3e4a458f721f042fd86730c2a184c33a8125021a0c6c1ec8fdf10e310c421e912123b246043cf8037057206a4960885110ae0b9c36d89050e5217548dc944d284645749c590d28ab34d0c0d443d987b2401c21e91d487b31e7c1ec8431087a46048dc91d92242513401b90d325820b9c174942322b90f6634f869d1f6240347ef84f51d1e011493b431b821a19d430986150ce61f0431b87bf07b20c6cb749621087a108cb788fb10f0607ccadd8feb0106227a18dc7bf0636353c1ec431b87b2184c30a831b040a448218dc31b024a156434f869d07b2043433a86130c2a19cc2fd87c10f7218dc3df843508465b9443887832b665bb48bb9103289a01dc07f8455278629148169067217a01ac8a6803f05d209bc31683e724be074a438c4230bf6535ca9496eb23f1156608686750c2618543e0863723aa5b842118075113e47d43c194d687b31564086431b863621c41ec8b7297a319cc81341ab808a06aa523c07725512916890914f09ea44ea438c7b90fc904361ec8673021a21c439e8d2c90e3043433a867306361cf4629431b852e0492086c7bf0c6e1ee43e086730c2a19b4309867507b20494438810d06360a3c14a8297185230541c6963086370a5c2d58bd0821b33fc086877d0bbe17ec18d8d2f1a4e49ac357914d057248da18dcd2f148e29148c091ab234a444438c869d0d2e4e0444b88d70d5a1b4c8d3410d988233fc689831b233a46ac8d2911117c61a7434f82bd1a52349465290992dce142c24e810d01a25972438cb63056a17ec43895af16a20a9c16e83892d9716ac55d55af863e2bca438d181234a444434e869f008a21c2092c66d0ce604945c04d4f8c2a5bca60ed1ed289a508c87082e922d9049633a866d15fa19b41ec812516de0c7c5ad87bf024a1e0c1029528824b15643dc87c10c261efc339866d233a04946a78be3ab5e46aa2acc7c10ce6184c3df96ca824b1efc3098c1d024a1ee43e0861505c2048c339866d0cea1f942ac919d23025bd42d58be2adeb108c21e918f1f9e5b6e03b809e983b19b45a486730cda2e0433683d916de1efc3e086730c26307419296cba33a18dc3f79180aa53184c30a913b22425b3421e94d71f61307633a866d15f91fbe211843d1f9e520c8c745598cda2f0a1ecc7b90f82185433683d90ab21fbcb658c1d05262c7260ed6cb1785) (ReplayFast.packedGroup 6 0xbec7c98f7500763b44960885703224eca17dc0370e0651f2152cffd23da42a403193da83230e5442b8905107a214430681c70eba1c0c7c98f75078213e47aa824f0e5a003c08482a50bb23e7c17d81ed10ea09940c8880e8e0721649cb8857107a28648508f5500164f6a0f3d225201a10c48fc4151883e04343dc86370f7e1a140a8801b002600640f38057009a1c0cb6881e9113e30543c086f5048e51d434a96b925a91c0e3df808b02a2079c02b804d0f721f0402c82e100a600c4009810d0c6e107c342851318321bd412e870311e630d48069007057209446094c35983a10c4031922527b642a260ed161193647da60cc2e1083e30541ff841b0f062bb457796e3183a110c80682b91f61305660a8c1923da10b49004c198862110c8f34c159ffa3fdc2148fea91e73ec489d8431225d144eadd81ff03e63ec20f3c151002618dc20f87bf03ce4a74092c12523ce46e421a91ec83cf05440f38047083e012c12e87b90f82012417087bf0a26004c0458703106e08144798bd1856e0ae485748f3986a304c12896d48e0718dc94e41e78c6e107c0a880130f7e1014479929d122d05460868637083e1a143df815103ce232c37a879f0f72022c38187c111e6245c22a88f72da2513413e89d923ae45748698fb504da0ba461387831165276621e803922da38648704917a37210f48f648f7a0ee10f483648f3821a18dc34286f501163fac22a900b1f0609b4a268f9f11664a5c3c18fc304fa374a465c8cb1fbe3ff421a8ff69197232c221843d238d232e8e684392401079e3cf87bf0c6e1ee4086808b02a21c0c20f868511963ff48f69275289a45b487081e7095a0ba403081ff0dfa53ec83b82691c32072c01b8863227621fc9e5962e9197107c086879f0f7e18dc3dc808b02a21c0c465844303cf04341fc86370d0a022c3e087b90f3e135c31b868523ce079c37e944d24ea0844a7d90dd2b1a45a4197907300be21ec13494ea91973fac93a810d07f23f0c04581f9289a3e7c174806b021a18dc34286df200e2314a7d86f51f06310413481cb10c221bc14c824d04a253347d848c589ae1bf2381c41f0d0a1b7c20283cf07f60fe42788485118a10a4218900d1fee52cc37a8f75200e402c12a86050d1a1a9c47988f7120a205ca868fb1032658bc0e082b5070e1cb412f8703296123167fe842d09ae4802202c4051ffa109c8e64405884610c47ef41518f7e05442028103024b04948e68421240104961ff8429024920deb66913a8833032424f440581fa05440868637083e1a143dc87bf080a46e48f691f9206e182c21a84f5007e049437a91f523ee245c24696c311e9101631b841f290505460868637083e1a141e783f902a203f420c96db0809106626b810d0c6e126c37e825d08fe064c20c44058f7247e408686370d0a0fe426b83fb01164d2c20282050572183481b803d09e21e7ca3e8857120a1cb4381809f1d1a1fbe23f849a880b3c94897415181fa054218dc24d04ae4d2c89d41518f7e18dc086808b083e1a141fc815120820c6c3f787bf2402410420f810d07f20f3c31b86850936487c37e858708fe095499284048fdf3d047a181f9040a45b489f913a880b043431b84051832276412e8419a04a58bc8a586dc880b12d42008c7513ba1dd42fc431b8dbe3c1c37a921f22da48840fc825500de375a0a8c41f08524e543e0863702a2437428c831b05ce56ccac6431b8f721f0408681e721ba48447988f3301161e7c18d820522623b940fc9168863701b47988f33065e21f443d92af0db620fc46e813b22d2001489f947d2261079e15a81c32dc5054608683f90c6e3be2045c10d0f8218dc3df919d0636022c20f81510d0a079c1fc84051f9e3c948c7842909ae464a202c637083e1a1422184312326463ca5f86f524ea40cc8d391570066326a0f3d19d002601347e784430862464c954918e82a3022c18d87c10f7e467408681ef083e05447e784430862464c8c794bf08aa513493a903320d6433c8ab803300ba38920a8c1ef1e4a08a4111918f2222455c2148633232652cc8d29033034e214436d813701f241aa045c31b0f821ee48d587bf021a022c7e7804d08d23c941fd918f02a2433c03981e703de08a4111911122ae1834202810b083240cc9fb88510db64c449eb8a4505ce1454adb44199e4a463ca5980f1232641948354405a3564264287924f1da2139c0a6885105ce1b6c9eb41e780e611a4a1f41518f820c6c0458fcf1e4a463c08687bf233a1ee48d584692212121402686370a32054434286df013e01c403a906b22ae2914453888509ae464c25184c482a314640f78229044644448ab860d0c66291445288ad255e219c9fb8137206603c4835408b8f820544867805f03ce40cc019808b0f7e1f048ce8151219e2f448c7851900be0c6c3dc91ab021a1e7c40f882526224a845228131080a158c8ab862b0fde469c230867f232607acb0a41e78f7e1f048ce8151219e2f448c7851900be0c6ca599193083241ac2518405114e22a4456883726ee20a40458091000600140f780df0276305413282e703ce455a20cc7c1063652cc8c987bf233a05448678bd1231e14643dc91ab021a1e7c65987ef0832231446593111052291487f809122ae18ac0f781eb234d32ce3e0831b2966464c3df919d02a2433c5e8918f0a32)) (q (ReplayFast.packedGroup 6 0x1efc3dc808b02a2003c3e0817503ce13d4305843d03de0b9402282b928fa2094428885721ba1b6c48284550e5a41442ea813685cb107c31b94831f61079e0e3841f239a489490081e7080a3ff48f6944d08aa276447b41e783de08a489d804528fa214436d81e7289a47b4319813701f241da0f3d68921c105d60f7841f095a232c09282290446535ca26851502ea079c8e692252276438402282e900d651f442886db275e072c910826929f641da0f3c43523b2448468990d310f60ba4035883f27ca4b020bad15d086a45b2007c1510f7e003c0ba82e503ce45b2172c2e508520bec60a822322c10bee792844324ea3f0a172d16903cf088c93a8c1482eb079c00783cf02a219ec0f7841f011604343e087b90c6e1efc3cf82e5182a0134114910907f613c41988175242244c4b7191e70c1a0bec41290dd065a1dd43bd853b0a02124c23f920b04ba17e4369825114121b94907432d9dda0b9c9eb885f255e543418dc0fd20790bee90884f10f3e143c92784e7104a0bec3fb90dc82eb1efc00782e506623054086841f009a0fec0a8822903ce07bc04587b902ea48948f6913b0572183419688510db64f5c46e82e721c20c6c287924f09ce56da18dc31b1dd90cb60d28251243d0c6e3df87b9244a08a489d860d01160ae4278867b03de043431b879f0eea0c6c29d85b50b5a438446e82e90e56217c19692af077e54340c4815f20810c6e88483cf0a02124c23f921f208209742fc86f1063628220bac7bf001e0b9460a9109021a107c02683fb09e2054411481e70cf607bc04587b90f3e10a48fc912f05721834381885110ae1b6c482872d0baa4e2c86b81750a7614dc92741758852107c89791f90572183438188510db6305402683fb09e2215c482872d0baa4e2c86b887f02ea143c273832f0fef0b9cadb4175883e44bc15c860d0e06305402683fb09e205d429b4703834a09448fa417590a2215c36d89050e5a17549c5813721ae41bc0ba908c8a6f107c60a804d07f644bc19885010b92124c8fa825d0de2094465f84b519890cc67988f1908523d02172c00f02a21ee43df87f705ca0cc47988f411d32110c1148dce86631efc3dc800f03ce1fdc172841f289a1c0c0a881ef0116043431b879f0a6e44ec0c994c3256613c441282bb066242a229bc7bf0f72003c0f387f705ca107ca26870302a207bc045810d0c6e1e7c29b84432262064ca6192b309e2209415d90a5066310541e783308a6f079c79287bf0f72003c3fb82e5083e513438183cf02a207bc045810d0c6e1e7c7d8819329864acc278882505763e4c20a83318eea14dc19885f890631bac6eb482585d20cbc43d872b0db624323fbd2252422110c792900c85cb022c3df800f083e513438182e902a207bc086879f0572183417283fb09e20cbc395c87d10f6240c36d8cfe8e07437487084431e4a3e7a198c47f0a010b9601892c083cf003c1e7841f011604343e087b90c6e1efc1ad87dd0fbe3d0c7b68f330bf2110c2148193032a29c46e88f1b1d363b04a6b944d05721e0c74082e9144d003e1e781510cf6107c08686372966003c22a82e503ce0d8c1ad87dd06da1f7c71e8ea10bf23d9c0c9819504c23a6c76082831ebe095c13789ec83cf0b940078455083e5134a59808b03ce39fc71d92751d7e0cc46e7807700110cc60198e1883cf107c00781e7001e107c31b8eb485cb003ca5982e524ea40ba172d4b30116107c007944d203238343dc90491c1e05440f7879f05d2079c0188059258240b20f3c191021a1ee431b83fb07f2123c2808be2832314dc45940b7807a093c05787031062172c42c950c801f040c3cf87bf0f72043404581510cf60644a5981ef016e20f403088610066514405b87bf296621843cf87b9021a022c0a881ef0cf6064441e806103ce003c173877d27ae51a40e5862d04ca1b648fb41e7806620f403081e7083e530c47980b9a92651f2007c0b70f7e52cc43080330f3e1ee4086808b02a207bc33d8191107a0b94247848500c2079c31b84f107e2003c0448821104a20b4957890310fe51f447980b9056a0714126836b015e02d4050833108624dcc46e8f4321c241dc132850100f205d4077433180c23c6c60e85010fee49b43ce86d90a76099486b82e9039502e605c81cf0b961754396400f89e21efc3dc81e702a2022c198803300c207bc3958431001e47d2395c03303de487c007c0890576003c4104331a15210c485040b98e560cc414385ab017121868208431206d0b960f3841f07f24acc01888f328fa21649cb82e4907b45b4218916085cb00c40308088816f1efc3dc81e70f3e043404581510cf60644a5987c11fd63f0c3198f751ffa07bc20f879f045a530c959900709e212142478255016e3e7c1728f930a1e493c01d82bb09ce0bec173870328b23e0a381c137015e0f064178860801f00ec12a882d1076046400780b485f74bf49eb42e59b9e37441728500816f01bc28c88dd05d2217c431882d26ee4a8409d8561000a003c2cf80b685cb171429d816f05ca16e2152c2e727ad0646a5981ef083e088c96988f303ce064402b83fb07f213c424282a5006e51f442a8859105e4e5c4f98037206e093c4e142a5857218347ba9007034e093c01e885510ae4b04478882f120a0b9c057872d1f0617642e886a70dca402a0c8cbd1054a) (q (ReplayFast.packedGroup 6 0x1f6c0c9861f0c46289c2fc8ebd1d4618643ce879524ae3aec28a879f03933aac27a8562814307bc10d82250daa238493f80a10c3e189c63a8916814307bc53886db0fba1f6c0e480a126b651a417380db1936190c659c53d0f39326e98881ef0db64ebca3482e726b6164c3ee85890fb6163c64d879d0c7a03dc95b4c9b8a2a102461ac0f71c45036e11280db182703dc70d40db83de29c436d809301ee38e2050c1c904360894538931106c60da40508ea5081214546098bd1061a036a5e8c7df06da0d8c3ed863d17a21b72609c8611881036e10d8eed1c863a941128e9f03de29c436a88e1120649fc9888ebd279a3aac0a5809d01b63a8c300804307ca13c40bf857a81b71ea4a6193a509e23aec2ff870505761cb2050c21b044a3a7c0e481ef14e21b5447292a111c249fc419804b06c60da40c98c35061a3af43d48c750bba028472180db1d4611442a384f11f2e145429785631d55036e9e38c131d55028631f8eb707a201cc77692912b16059405080e51c2e09b406d4c7586d20d8c10d8225186a0c341e8804b0fbe1f742c78193144e17e47518619036a3aec4068e431dda042c2979100986b0f443ef859306de16240c9864324ae513498d8a271d56115c30c8ea31d523acc4f98eba8393072461a809d289930d653886db18ea03dc61a4c7584363a940348c4181ee385a0e4c21b14e21b6c0e480f7186a3a940348e16986b4d6c0378e22983b3b1c0378e9e98333aa40378f02839303dc0e44927813a53ea0e4c92704360db41b182790392027459341c983923072493c36906c6086c112830d000229c436d87df06da1f6c4938279183230749ad826b17c638d260ec7df0fb6385c1368be31d6d249e1b483630436089418681ef14e21b54470927f0db60db449381cd183209eca7d8cbd08ae3a8c75490fd1d65306604e8ccc97c718fc36e492786d20d8c10d8225061a1f6c493809d29f634645f18eb6982b1ea43d38eca924f027410d822504d60da41b1830d01aa0ffc3ed8d191a2a54ac493881b0955304e22d938897c71afc68a4bd181ee09e2538c22903de086c11288df0daa3d4a523c63d0db9289e3ef87dd03260f3c30d85f893e7181427a848707bd276613286dc93873abc175836d06c618fc13d8f4b04d62c8a479c3d11d5e3b343ef836d0b261f741b7858906c60da40c9861b08a24c6c2fc8f4f061a18fc175827b1e9609ac66646d58fbe164c3ee836f0b12064c36a83d11196186c98d85f90c3e18fc47993a916f224343d987a91e7e4e947b4490da59e3d5a479ced711e63b7476593a51da9232e3ef87db11963a7c762862728b6532476986df1dc1232e1e887df0b261f741b785890326232c98d85f90c3e18fc4868ef31df61ea4967490d8c02516c32d87a91ec523de7ab945b1ddd232e30c887d0c4e3acc75d86ef295121f69d48b791eb51b5602587df0fb621f446589170daa099476d890d1d4623dca64863d2919243678d95f710ca22ac52285151dfe01bc3ed8601299217549d386df0f3e414c7b746d5922e1f6c36a8ec5121a532248bc6250c4e3a9236ac7df0fb6245c31e86d50dbe532477f49179ede1f6c3d4865d121b1b7c36c48f79d4a3a8c75e87a90ba9232e3ef87dd03260f3c30d85f90c3e18f44658e9f27523aca465c8cb11e64ea491a93f91e1923ce76b8a1b0bfa3b3a465c8cb1d963b5c9d28edd1da9232e9d48b791e724e947ad487d86da0d8c13d887d1d8e3a94788862d259e516c5bc87b31dbe3c549d28f0490fb3d9c31292cf0dd2516c32c85fb0bfa17fc77f887b8f3e1ba443d806f101209ac9d788651156291428a8ecf0f663ce423393a507f2338479684d30b0121ee74f8ebb0f664e94755487584d63a1a430d3110db64d6c75b93ed1d49215e7848eeb084e36fa429c6010bfe3bda41ed4c3099a535241bc4870c0e37e4265482583fa01bc19847f784a24c323bac06703fa09a4198472b84a2408a381c3412bb11756300842526cd158631a8641046114de27a860b0e591406313865a880b10842438607080e00041f143318c4e3a9a196c3212c550bee01c860707c907ce307931483cf09441038e0082eb0b54b13415183e63ba2007c073286d001604587c10f721efc3cf8151001e05d400281e70446040c8b441e78f7e003c0f382e5880a245c7f541e782a21ee4045841f0cf6003c00287bf080a232c0f381ef08aa0b9494b8fc285cb107c01c843d11ee48948b6950b25a6208489d92af28f9079e0f791d922ba3f7c8dc92d308aa448483680372a16214ca3e40058f3e1efc3dc87c10116054400781e702ea471c0f7841f05ca41b40338269020610147ef91b9289a434c1748e190396001443193770276145445942e588aa46e4081840483cf1e7c3df87b90116054400787c102ea079c0f7841f087a108c172944d024a3fac8fc82290c1613d441b8045057251f442888570db6241439685d5026e03e483742e58f3e1efc3dc808b02a219ec00787c102ea079c211843d03de107c17d860b09ea0b9411488cb1f3e3fac22a82e900d63e0c13481cb10be218c93f9377254222cc28a813b0ac200142dd93fd07cd0bee3cf87bf0f72022c0a8800f0f8205d40f38423087a47e49088a4720190b963cf87bf0f72022c0a8800f0f8205d40f3842303de13d4172883721ae0ae441242e58f3e) (ReplayFast.packedGroup 6 0x3bac3ce843d0a5a3cda5f1c7dd0fb6111c21f8efb1dce28fe296879c922317f4370865691d33cdc2198dba900b0db41b1827b0fb63a9478882eb04d6335c668876319b11c6678d82539dfe109c6e84225948628fc3b18a408397072c6dd8f05084e3b9a0e5c1cb1b5e10c476f41cb884610f46d940a183de086c11280a1083e072c62082532a361c641b483630616107c025836d0fba16243ed858f122e150463a87970f3a186c1fc879f0c7a09ec40288e91d4a39bc7888f0505d21ba4135844119aa334478184d30aa6334a474c42f1d563cec79c8cfb0dd217f447448059d9610bc7634719883e012c1ad836924ae244430d8a2729864e9428282df038a1c647638ea517c639ba38cd257122214149d2891706d20d8c185841f06da0d6c3ed842b124e1c643cf87970a2a20145388ec8900b1ebc75d8e5f26fa39ea38cc63d100a245c67f86db11be1c6267fc35b06d20b7c6898cfb1c863aec15d8b4a900b0da431e891706c60c2c3bf880511be1b6c67f8d139d3e3b4c60e93ae99ff3b0467dc06f11ba4ebc73c49119e36109477f48438a0e1d42402c7dd0fb61e5c3ce879f0c7a1c662b1865684a731040e580a1083e089410d822903de16242c78253122e152440287191966210c4888f1a993713c42bd4911883e10947368ea31d8a228c174851d0f52171c431937d0af622e472487710a0e1c1477b48439e2e109477d47198b12163c2a494c3274a13c428287191dae3af473e8e6112223da238cc35b06d20b7c48b836306161c6474f8e691d8e391476a81090f42210a38cc9170e32399c7528e431d760bb428e82bb19f51c663d482eb0e3239ec71f8e6f0bfe0aec382943327ad1c663d488a310c622e438c851d17c73c544888e4c8e330bac3ec937d1a4233ec3b887191cbd20162c4858f0a92245c1b483630616107c63a8c9b1e0a530c7638ea51cde3c5c65f82e90a364df468f8e4d0a121f4a129cc410142107c2c4858f1b5a31040e580a1044a086c0f7810300ee0f4402587df06da164c1b187db06d2163c0c980fd01ee09e4055802f020e044c677825317c62012129c3cb086e39c47548ec91be6389c03588a3031e00fc0518252900b3a8c6f58ee31c3e3bcc051880499df186c1894ccb9db632e63d48f6e9883028420f8c41197233162978f969973028420f8c41289a01cc0e58225043607bc65c8cef19fe1b7c6658eab1d963cfc31387a92786331267fc41f1a2610ec9e18cfe9a270da41b1830d083e3aac7658f3f05d61ea469186e928fe3cea677ccb90142107c620944d07a2072c112821b045207bc3ef87dd03261e7c3e986190bf2187c31f8cef19fe10ec79d86e9198933fe1b6836304f60da41868efb1d463b1477982eb0dd209ac66a4cef8f3e07bc36f8cc5199710ec22081031dc533167558ecb1e7e3cec77382eb04d6180447481cc99730da41b1821b044a028420f8c41289a0c340e5822906da289c31f827b19723aac7658f3f1e760bac3d4826b0faa335a65cc21b1882289c31f80a1083e0894a2681cb045211040818cb8997b158c65e4cbf8f4e1ecc76b4cbd999633d41438d4099730db41b1827b06d20c347978ea91d923cac17586e904d61bec66a4c41839631040504cb3996610ac21b8ede99673c0c2128ee2993710bc7558ecb1e7e3ce403787a9012617f437788e898eb31d4212842f1dcd31d6782843b1dbd310678d842b138529c698c825e9387040c79949278bfa23ce2ff8f5a8dab0a64435886f0db6238c9b986570bfe3aea2b1c6e91ecd072e1148f5283931f7c3ed8be281b7129466740a1844a086c11481ef06c60da453886db01423b3475781c91cea036c78481cb24ae116c7a7830d13865afa06dc0a1045207bc53886db04363abc98887db00de18cc9b993d7148a4ebc09b826505ce036c28a93bb1e95072e050822903de29c436d82251d9a086c75781c91cea1f743ed85631c5a09a403381370396024c30f82e719663d3a2b1c2290436089405088f307a207bc53886db1d9a3abc3ef836d0b260dbc2c483630326249c13d8f4b020618b413581cd0ac60bac98d8f4e8ac73d2c7758f370b1e18647a38f4d0a1613d437286fb19dd07263ef87db00d64e2c17493af0c3e072c4ec8f4a814329c498886db044a086c0f787df06c61f6c1b486d511c249fc050830b0392189c9ad8c410ac61f742c487db0b1e39a47088e7300e231d473e8c9b1cde1504037879d275e18f473c4c9b8fbe164c1b7858903260f44321931b144e18647368e771cf627cc738845726c931d673985890b1e1d7417593f90a860734737826b210e39e2620d35b0c4e31047348e1118ea39f417593d7039a39bc135845b29f639e263ac7db24ae39bc0379373148a4ebc1328515277639e2620c6270fbe1f6c2b1c06b27164e8c0e793af1da63b5c1328a468393086c1b48363044a02841858a7126221f743ed8e670392245c752806d11d610242038ebd0a2a1e7431e88611d6e385c25080f91d510726050821b1cce089474f836906c60c2c0f78a710daa2394950890b06da16242c781c90c8618fc75e827b1d6e0bb42b18eab0a8641622b1c45b199a09b462041c98ac601dc1e887df0fba064c51385f91d46186475d87af03923af417687050ee2145428d841b08b63aaa0e4c7dd0fb61e7492b85150391158e1e887df0fba)))) (q (q (ReplayFast.packedGroup 6 0x1f645a882d52cee1e7c2b1865696a32f6c20f844b16a12f6e30d836d06b6163ca6193190a1e097c696491d814a1b6c46f8a5b0c4e19ac11381ef06b6064c1ce891d079e186c513892719f61e6c22f868f29ea0d0c169833f02c633d4377865717b6327431e8f150f423c5a5edc6ef06da0d8c3ec827b0df232f41358bdb0b5633da67ac7df06da164c1b7858906c63d6c7868c9d263609ec7ab86f9246a1ba413587a119e933ee67d84452a0133ee3ef859306de16247818f2d263618fc7978f2b0f42334e3748656923b19ac1ce80a50db6237c432939714b607bc429891d19a6111421f8ee299a7189c32c8cd30de63b8a669c06128d52476335839d014a1b6c46f885f24fe296c313891d083e114c5a8ca431e19247642981ef1dfe10fc9f0865b09e21e7c133c5c70b0502960308a5b0cd6089c0f780a5083e1114223843f0866099c1ce8b51036a0d0c0d6833f19a63b7c9d7891c99a701846698715a6b64ebc38a4cd3a5660f3c03088c904ca1f6c0c993af197a135c36c4cbd8fbe164c1b785891ec23c4437c931b197a1e847b14b51a6b64ebc38a879b1dbe247664e8ef28f371a3c99d47159e563c0ca7d8e268d1f0db41ad8b508ac71b7c2b18cd31e350e763ee87d905aa1f24b3b4267a75e31d2052ca5b0cd607bc05282671dfe00e43cd426783de19ac52d80a504ce33ec03081ef14b60294473939711be4c449d7935b0c4e51a417388c904ca3bcc70f839d274639b403c81c91dbe291428a92bd011a00d4724439d9de61f7c3ed8a471df5099e42981ef00c24ebc313946905ce23241328a430cb2196c36f879f0d1e3b7438a803907962324147826703de01849d7862728d2063c3398821272e49fc1ce93e08e2b1f743ed8efb24d23bca347c7db0db23d821cec7d90fb61c8438e871511061a3c491839d1a860cfc688479b8c021f743ec82d50c321d64b3b84f10f3e0f949398500814b018452d86270cd6089c0f793af0f36247479586f3014a0b541698f611cb617fc01a86498cb2515433940a580c24ebc30d83cf0c4e51a417387df0b260dbc2c487db032602947b1931b1e22024440f93972622239c522865d0a2a1e7c3cb40a580c24ebc9ad8e35144e1f743ec875d2746192473c807d014a380c237939711ce3b7432e8f610f3e59da052c061014a3d5c95d8df10216239c72d939728c9357616a8f5a923b296c0f7866b0c4e0184a34879b144e18f448e88c904ca02446a7c6270fba1f643ed881f272e4c444738a450db21b7c32e86590f3e1d9c2ff8d411ed12476513863d0c7e4d6c3ee87d91c463c5c78193a30de639bc48e939711ce3b7432e8f150f3e350616a9676923b01e4030846f011a37bc01a80a52a0e39323cdc1ef00c24ebc52d935b144e1e6c473939708de34bc31f891d1c4603d46f7491d944e07bc52d862726b601849d7879b11be239c9cb846f1a5e18f431f931128d20b9c335822701420db41ad87db148a24746a0845f29ea382c12f87670ede4cec1a18d5c9a834d6cb5280f51c51247652285150c4e04c441a93751cfa398448e8e389a5f38d407a8e028f3707bc03093af144e296c335822714861e6c31e8f568f37290c03093af144e3d5c31f879a94871bbc6f8479b944e232413287db0c921b6436f8df11ebd18b675780611e964ebc432939708de37ec02888ab0c5a064c1e7861b29ea52fc79b8f092446129c0988e2d1cea1e6c5214d2d85a64cea3cdc079006600d46fd879b1ca932763ef836d06c61f6c31f94fb04f21b725a8d4f504bd296e33582271ea5290e7578061193a3d2a520c24d144e018431f8f4b1e8e28f63728dd68cd702843358234923b01e408594f6900b1f743ed87930f2a14541738d2c8cd734a476d80a106b60d8c1b48a3d0cd218dc3358635061a20141e3891c94071d8c7b7491d97062d441908b62900b0da41b1830d0326185469285890b1e1c64a618a411d4a3c5c40285150a7e24745014a41886210b41b6835b06d23d0c79989210a0652cc16f825f267528f60c986151a4a34a476d87df0fba289c2fc8f1b06c60da477f842714b60c347b78a410cfe28f41758ec094830da41b1830d03de1f6c76082eb148629043b18d2c94b73bfc213858f1a5e1ee43df867f0a16296c7a184f51ed934be77f842703de1f743ed87930f2a14541738ec11a5b52dc5224d2981423742693c5310f2534963ef87dd07a25902691c7df0b260dbc2c48efb1dbe0f4498d489991324f82690c7b30f5e3cf268ac7db0f3e1ecc3cb85311e09280e2818f149233289c30d83cf0fbe164c1b7858903264c6c31f89191ec61b8491a4919944e18fc1eb8a031eae3adc2fe8061274e107c22394c318ea33bc2818e5b12323d82501c61b0dc21b9c7598f27269a52fc22588651bfe530c9cb803314063ce467785031cb224647ad4a03888e280a689c0810a5e113494f4cff8fb21e7c3d08c151daa140cb3f4cfb80c2335e47393971881335603093a699a71f7c3ed8ee098eb3c147738f3b0c7e289a620c43f28d52f8e03083d10fbe1f743ed8193144e17e42fd861917c631d4669879d0a5a3102669ce7d1ed21ebc74e4c418c4e01843ee85890fb6163c2a187950f3e3a7432d8e6d1cf639cc62088e098eb2f8c3ee87db1e9e3bac7a6879d0072023c29688211e6e310693f935e97c71f743ed8be31e9e) (q (ReplayFast.packedGroup 6 0x367c6d38dbb1b8637246cb8627193a371c346826f0bb6373463a830b0161176e0c7870505de176c43381d28f37028404f40e3814209dc0718dbf083e1a6e03b92ac84ef064c30a8d2481c710f421c841f01420db41b18f231e6e038c63a8f4f082e39d413b94231d5e0bbc64e8f4b04f607ec167c26b184d09de63a836306d2086694b831481c7107c20b8ecd01420d8c1b48e75014a3abc18581ff282902c63ee87db0c8628fa052d423139a4d22050c0a501c6107c94b80e30162029410e80a11b663c242228447087e3c0c782879b1dbd038e05880e31e3506de02f8c4081c7064c0528d41036a06dc30c80830c8e27dc43e82cf1a52086410e81ef0fbe1f6c0718277104e335c34d482783de029410e82191a520b3c0c98d410c3221f44fb8647010606dc0da80e304ee06c42fd80390fb23d347a38e7500be0234410927f07c64d7c2428f3708a62dda34dc08311da3b54734805f104e1974a2d87ad1da61a6c76548ed997237f49cb88e70cba516c3d98f610d363cf213bcf231d923cb44768f2681c7038c7918ec91e5a3c9c6ae87af0dde393c32e92731019038e3ef87db254a09dc0718cd78dbe1bbc37486d31ead09de01c8f4d1e6e09dc9d640e38072335c76a8ecb0f5a038c9d64cd781224e5c4738d210cb927de43e8d290162029410c821d03de064c76f8ec51dd6350430c8eef1dee23b63778cb890fb34a405880a5043208740f787df0fba064c1e7861b144e4cfc6a086450b973c447638f091e2e1ba43d49438859f064c05282cf0c3235040588f0d014a08740588193059e18646a08f090de612b405087df0b261f742e5849708ee3b7c2438a571a924cfc37d45cb9a5202940588193059e18646a0821d1e12086476381ef144e187c4fb42cf9a52029410c821d014207bc0c985cb19ae21f43238d41144e17ec16788ed0dda196447088e724fe4e5c6968dfd1d8923b67758e750072121c02f88ec9b5b1bb432c88e111ce49fc9cb8d2d1c92164473642cf8106191ca7784ad0c8e020c1674b77970a2ddc3518b0c9abb163c08594ef220121f62e58d290162029410c821d03de3b1c43e8f089a5b00e487e4cd79a5a172c69480a5043207bc767887d99ae21f26a0c7df0fba0f44b5e45cb9a52029410c821d0c3e289c2e58f4703de029410e82191a52187c51385cb1a82350e7678cb91eb535063798d2d814a08747a345cb8de207bc2e58cbd9d8a3bac77b8cb98f5e335c32e45cb8b9600e4243827707c51a9647794010d4902c605080b11ba11a6634c800711b11e6e052821906b60da422f94c30a06141416f879a816302c4052821d1ea502c605281ef0fbe1f74312843301620f3c30d8a27267e191465e8d2d197224369de890c9a5b07bc21994bc99af239c9cb8dfc997b02940588a270c8a1f7c3ee861b079e4cfc219862500c608640f78ed31dae1ba467f865d11be4c44203937509423b2c76494f51bce376c76740b1814a08640588eda904f00e49cd40b199ae02c47b686010072018c0f787dd0fb21864620939d10421e7c93f875109e22d422eac5d524e62d42058c4330c4a07bc0588827144902c605888ac904f145466b8ef7014a10cc312806303de32f47368cef1df64dd477388271bd634b44739397011e00d472482d9202d34b69d48eee904f00cc4138eee99df1f743ed864506121e7265ec5150fba1f6c28c88eb1dce3bec3dd8cbc99af10cc31280a5043207bc66b8ec5297a2de266bc1ef014a0864219806319ae33ba688c7dd0fb632f2677c62516f23b6a65ec6450f2502960528ec097b70154a634a5b887e2f6c755839d1d7631d475e8edd11c2239c93f939716a213c452d4c758fba1f6c3e1856297b70f4421f87df0b260dbc2c4819317b63af498d86191d663aec377935f0f5a038a5edc43f0c0200e43ee87d90c461e9c50d93c711c2390c93f82d316a24eb427896731d75296e01c880d1c860154169812d0216399c02f808c948716241e781930c361f7c2c9836f26363af42228a5b1d560e742268cef1d76390c76e803511ce4e5c2c8808d1cce016c5214a5b888a289c31f8eb70b120f3c0c9861b0fbe164c1b7931b1d7a1e9ca5e92ce948714bc94f491d8fba1f6caf448f7884a2032335c7dd0fb23502052c0a1014a37422b1c6430a5a1e4a052ca5b0cd6029442f927f123a2f6c52d80a50db6237c2b1843303de2474521885311ee3b747ad48f794b6029436d88df03de158c21986270cb21b7c9b3879f00c224749998a4318ea48d431e88f698eb1f7c3ed86d3100a3d8a48ec66b14b6029443293970db6237c2b18433123a22ac522851503de290c63a91951eb531d652d81ef18ea344465e8f389a231e7c52d866b0fb60cd46ae87970f4248d265ec79b1e4e23cc9e84c7594b619ac0f793670cba17fc3798f3d1aba1e6c796491d8c361f743ec82d50eb20e742848d111e85158e05286db11be21949cb885f24fe296c313866b03de1f743ec891d0ac632f41eb861b19ee0b543ac96770a121e7c6888f1f18ea11149674d11906a398a67bca270c360f3c0c9892719f5158e2b18cbd97b6214c0308cbd188233d677b87ad1dcd32f631385010cae111c21f86e918e92f6e3ee87d905aa18643ac84f11dfe2d46300843f27c1158e3ee87d916a217f449382d52cee1e7c2b1865d088e3ce25a8c6270fba) (ReplayFast.packedGroup 6 0x180423586191e723cf4370868d0e0a1e8432a88e111be2364988818f153e23ac75587d329ce39ca235c60101b61f7c3ee87db032617e479c86e10d1a24c45528a950ec61da4a6e40e38e3223a423584dd09a2038c3338f4303261f743ef86150bf200a474680a1003658bca8487db0da6018c5208a7d151e1c8c54584f51dfd1c8e31583cd01b61f644fb86af0d56101c5428a7b125e22943919400951f1f647798f5709ea29b4545869d151d29f67b787b91ed929061ff85890fb6163c3ae85170a7e290454a8a9b0d5e29f2071c8e90c2a137405086830c6e3dbc474846b0c2a2ddc26e80a10d061f6c31b80e30e324c5c5208f430d1a30642c483ff0b1e14fc30f86e5152532ce0fd88049833181c3028ef695270f3428b93751b12362c54988ab0ebe220a071c58f0a1616241ff853f1eb63bbc79c80e3246930160ff934c96ef02843ee87d929c257843a84a4181b602847798f3b1eae3d8c01c860726ea229493f93ad047a3d84a708e5a93ef02843ec87db14f22aac548869d1dde3ce427b84f51cb253847ad48ed9df648d42468e0a91d31c6447480a10c2a06f406d87df06da1f741b1819311da274c2fc863b04f6209c76048ed91da18ec480c1fb1d8123b630a80db0fbe1f740c989670bf123a60508615037a3d9a413c26b18511c660818dd08ac70db41ad856281c713d43d185171af5036e20f80db01c64acc41341bd8c6a53e2071c0db01c6107c0de94c30e3119ae3e585828397164c24b41bd81b6038c38c81cb037a028402a86150382036c071836d06b624843358857892a097a335c8e91b663c0c2218f04839706f430a841f0142072c34486870c6a19ac42b94b30df923a64748db7085236ea474c42d08623c7a42bc0db104f038c38c466b8142164c25390610939072e0de80db01c602842c7866b2a7e40440e5466b86b60da42c787470a1e1f2c16f44a786da0d6c12f41bd837a036c07188571b7e3c24218842d11d21a3c79141bd81c6036c0de84a71b6610bc2128dbb0d1e36ba253c0e301b606f421f8433088e3b7c3478f04837b4c8c6db84331e05036e07180a106da0d6c02580db2c5e06f4a9f84a71e1232cc2b1c0ff04bd129e05080db2a7e012cb1780e3094e03fc32744a7996623b206dc82700e2038c081807300ea008c20f80a10fbe0db43ee836306d2064c13c8a410ac632cc2538f031c463a947378f0904d2185477a85f9062a3c5c31a82ef01b63c42253c82701c6040c5208cb30ac601cc03a80710046107c05087df0fba16242c7819311da4d2c30a824d0bf2129c4fb86df12025a5433549018bba3bd4330930a8cd71774659856306c60db413c858902ee107c1b4858f061619ac2108eeb1cda3bd431a85491201290620f8a3f8142418495989f786da0d6ca9744a786c60db413c87db0db227dc2538e671ce2384473c84a30dd609a467544a786c60db413c87db0db2129c7548e171d6e128c375826d19d5129e2c487db0db20d8c0bb84a71c4e38d4375826b094233aa253c7db0db216241b183690b1e09a42538f4b1e5618dc25183150a923012253c269094e2caa4fbc42b1c4e3aa443e8f2a8d1f02843479060920327dc70b8e1b120238e24fbc9f71d3e3af475b851d05da09b466849f799ce3b4c7b1890183f2147480f48ed9dd610847914827883e23b2335cf231d923aa460c863503f2375c79545638ac619ac78284211e3d19ae21a84231e05158e76f8ee308523b9a071c41f01c6158c413464f81420db41ad825f0379158e050869a81c7038c13b85631dd6193613b81930c36350475780a120c207ec520456381c6107c22284470c9a158c10a864e8ac702843cf856320c2289c48087a90f4233fc3358f2d0d1e3cf2480c58907a2064c3ef859306de186c98d80a120c23cfc3478f2e8ac71e7c3ee87db1dce1c542b18efa8e2b1e7c3d487a11d8a19ac77b464f87a202843ef859306de16240c98eff20c2186ca9f8a272566530c1268d4126360ad430f863f090a13c432787151e563cec7b185031ec21c1439689010db64e8c20b8e788e2b289c30f8cd300c24acc24280a120c2093447088df11de1b6c38a89278d1a1b84353471587fe1c542c483d103261f7c2c9836f0c364c6c91a8f392746105c73b464f9d663adc34686e12c9a2442326c0e307a2107c3ef859306de16240c985fb0c9e17f43268d4126363acc77f80a106c60da4a9f94c3124e0b543a38503061a3b2c79f89cd85d630fa413c2771b7e209c2fe8dc2904f064c0718daf0c3635046d38a270c7e371c2c483d10fbe164c1b7931b1b9a107c13b8dbf139a209c6db49cd883e530c2788a270c3e0284a9f82b508821b9c6dd85031b921e84382872d120623840fe8656904f0284209d0610c360db41ad8a7081c70f443ef836d0b261f741b7858906c61f6c1b481930796038c300843f104e350498d85f90c3e18fc4e6805b010201f403b84131b3e0c541418d971b4e37346e382ef04de063c6688ccf19b2074c35a8769289d2736071843f0326209c6a0841f087610dc4768da70fba1f7c1e885f90c7e16242c9836f263637346db8dbb01420d8c1b484171b3e0c5417782cf9b8e369c1b6836304f607f416748ed81424ab243ec6e903fa019c6eb482781c610ec21f841f0bb718642ee860107960d8c1b493652602016c040808300ee))) (q (ReplayFast.packedGroup 6 0x241c71741c383fa084c74f40e18a2e3af2018c0e301b6070c1a4803108d611b47738ecb04263b2c3d78f3f0bfe189438883ff0fba16243ed858f16f2238446f927f0db64c4447b80e11ca236ec2d08eab0fae4d52389c6b50d5e277ca008c6e8b4301bc45181d1148a39cc17385151dd911b6235834901c63b6c23682012b821c4c760446d88d600c41a48edb0f5e3bfc2ff862501b6196c470927f01c21c62018c46b0062180477f40318692036c05087a911c2237c473927f0db64e5c7a180311daa3bdc10980e11b92209473d88dd0e2e3aea070c0390b424f82018c1c301b602840c9861929c203840188efb1c9224c42368daf00c65192498d3110db61f7c3ee87db13a631542fc86450c7a3a8c77992230d7e4dca018c0a129c2186406d87dd0fb224c43a884f107ca2d4401880430382158c6cd49318f763dba3d4cf430c4a0d2406d80a10fba1f647b6861929c2038432d879f0ea213c477f8edb1cc6010c1f2889711421b6c41487a91ba2209474088dd0e2e3b023d4c0631881038605094e10c3218941a481c301b61f743ec82131dae3b1472287bb00861d4427883e5112e4c443d480e11a2239a428a806d08111ea631283ff01b602841b187db06d2307474f8409040614546d58797104a0c2a389c0a10e2d0d267a1839d1eda070c7b78f43073a038c06d80a10f861f4c1a48eaf0e26395449782d32a2a17742b1880503f636fa389ceeb0c161f4c757806f0c66063c1e687d90fb6163c08a84fd101a144444b86db26221ea452292230c7a14547a5879705ce074c35f86b91b061c4c6c243498f861f4c1a48ec08fa71f743ed864506061e521a4c39d0f86036c3ed83490fa6291428a879705ce24c497047d38fa62292498c85f0fa749fc49847a98fba1f6c3c987950a2a0c0c5228eae86931f0c07180db014224bc16995150bba0d2418185630f5236fc6598eae8f533744760820310091c9e6298c490e4a30ca0e1c0e307fe070c36f87a90fa61c9c79b89f708f11c9e3e987a903861b7c31780e3079a036c050839d08da3bfc4f08dbf1b9218043d0865511c2237c93f931111ee23ac6cd8d9f125e2f6c278872693c3070c77f80e31ea6018c31786011516239c9cb821518811f4e3d481c313c23bfc1ce86df0c5e038c06d80a10fa620942358601148213c45ed8a7d1b922a2c46f931114f52a2e36f80db042a196253dc62f14f529f627886010dbe18bc3d084fd0caa237c9888d9b14f7289428a94b4948311ac07186df0fa60284412839d0c5e0f3406d858f0e4e24bc2888b7a8e4f180406d80a10bba539c34c8dc91eb63aec9f092731be11a6630087050f421954470927f12062d441f283df0e4e1a646e147d39ea6162406d875d0b1e0ffc2a4862f0c021f4c32a88e111be49fc98888eb1482171c64d8b509483040c6cf49e18f52070c36f875d01c60ffc06d80a10b12163c79b853f13ee36ec4f08e730a3a085462549e19dce070c36f80e31e6e1ea44fb8dbb01b6028410a858907fe1d742c7853f0c5e1f6ca648c551896237c3b786db27ae30ec1808eaa8f53070c07180db01421ea479b8ecb09ba084c79b8c150eba1f5462847a988d63bfc0e180e313c2180436f862f01b63b6c3d48a410caa237c98888eb14f657024f0cedb01b618bc36f94c911be4c4447586011482239c9cb89e127da03ec71e4a7b8142209453d49e181b602847b38e811d8220940f58dd113c251aa53dc7171ccd297e18681ff261d290603793a693ef012c77386010c5e036c2c792df0a163cf43d0865511c2237c93f931111ee23ac72894c71ce52786050806300da01a47148d97104a38424c3ce311dde01a43009116904b012c23693948387070c07180db0fbe1f6c7a98f671dfe18047af86ef0db21b4c1328641104a3b02474c2031d811f4e3ae8769073a332a0e1c46b0dd2038c0e185dd08d63d0c06d80a111d2261c1ce87d31ab2320c23695c0930f18bc07180db01421da44298d591906195423688e1130e5702474c0e303861774235862f0eba036c050879f11d2214c3e7865511c2261e93f892f12633db477f88f71cc524be02a949891d31e7c071846b1e8618bc06d80a129c20e7477f8e630c02010c32a88e124fe0f8c7af848d1c1e03fcae0939d1ba120563cf87a116ee3cf2391cecf042e370a38bc04b08da4502235c0e31ea5070e07187df0fba064c23587170bf2070c3918f528fa71d746654723873a028407180db0fa611b46e041c38142064c3ee87df0bf2006c0e18e8d01c61c8c40a80db0dd2297c2368dd0902b038c3b480a1102a1ba44f08aa104060cdc44f8ec0902b028407180870fa7570437489e08e471da4050801b03860ad406d8eeb1e9a1c1440a8e5505a61f4c6df87231e8d1f4e236809e8e47028404386e52b82278238bc7170dca038c3748f468e2f038c30c87690bf618bc06d87171e8e195446f931127da03ec71847178d1a038c23586190ed217ec31783cd01b61c8c38b857117011c5e3ec8d59153e363c2b48d811ea63db438b94dc8ed33d4c3d08f6c8e4718642fd846b01c6036c0508f530d1a18bc1e687db0caa237c98888f911d64fb44c388d70e0a39ec71b80790e461da46ad86c1190e11b41328dc903d2080c75d47239aa228942368dc888d718bc3ae80e307fe0f3406d80a10b12163c79b8ee70a7e) (q (ReplayFast.packedGroup 6 0x23246f186472846350494a8417083a0b9c30c88ed1bee145406e8e0685f7036c32595c128b6237c47c88e124fe3ccc1ed86211ebe1b8434686a901420db41b1858f05f652942358d9b0d86538423686c107ba114c285446d8df231ba202c0db0c965704a2d88df11f2238493f8f3307b618847af86e10d1a02841b68363080a11ac36086c307ba114c6dd889509ea366ca708dc888d709941358de51b4d101606d945b11ce4e5c79983db0d52028401c80f487bb1aa435f929704f630a207ac36d06c603d4339808d04fe01746f28e1687b7000c78d439da66e19ca152c1fb00c251ba071d297193900c60fe82150206369a006c39d0e2d000e1ed8eff001a036c05087df0fba1f6c0c980e30062185431a85f9003644e4369836d06b61b7c12f8f5f090e000c71e81eb120203c46e840319dfe00c42438f4701c63bfc018848907ba189424382a50dbe003406d846d08d6084c0fe84a31d9e3acc4c393ff25be48d43d08f5a854b3d1c1ee80de80633d4c01881cb054a038c00683ff01b602841b6835b0fb6037c1ee80ad04be10140259606880b11b423b86ed1a91037e3ef836d06c61f6c36986d90c8209e2001c60700d2128c26290bb116e22d400188ef24fe4c44419840501be174c14286a688d7189406d80a11c6207a432082150426365c70d93ff25be539c71c8e371c221e8485b88ea87bb003405081eb07ba11ac10a80f11b4d11ae0fe800c87bb07f46f142f980d2128c88741e99c5a07f470b40e39ece00c477f81cb09420be423583e11e8e1b9c6b0803103963bfc1ff82f9094211ac06d83e11e8e1b9c6a58477091237fc07185dd01420db41b183dd00ea07a4078827e81c73bfc2448dff001a02842c782131d9e24bc0ba851101c63d6c27e8d6e88d700c40e58eff0df60be6250862b01b602843ef836d0fba0d8c3ed81930c2a0be42fc8e8d14b22a1c535848708d61b7c33c8a830baa07a4132827f0b9a4c4c28a87631a2248d22e6ca83090e028406d87dd0fb22294453927f11f61b0c2e686671eb653843a8908901c5199e24384891bfe1f6454280db0e3a4f840788dc28bab0db41b18eb304f609ac50e446b8dd62a0217cc4a10c760be41f083dd86da0d8c13d83dc87c3121c3718d6087bb3acc375826b19d50be631d861501b61f7c1b687dd06c6064c36f866305f2121c759827b04d6337217ccd611a8a29ac33185f8801f0c049db400d9dfe00c40e583cd01b602843ef87dd0fb21f6c0c9800d00863d7c303800f0c2a0f6c2438c4518c6275c4ea8c6507c617e444b861f0cce18d431b866318c2317c37186971ec61d7c46b400f9ebe003402181150062072c06d80a10fb2163c17c86190a220f74312800f1e5a13f46398c590d3a5292007d0fd24e6003a1eecf231e9a121c27e8c5885f33d7c303800d008600c40e583cd01b602843ef87dd0fb21f6c0c982a505f23c8c2438c6313ae275463283e318be1a5c2fc88970dc6187c36d8f4b11ae4cfc31e8eaf1e9e1dac9eb42f9854a3d7c01881cb01420f6c24386ed18bd0a960188700801b00c40e580db01421f6c2c78e6329c20be4278850b07b6003401f8489188a275c63283e10aee15a42b9889724fe318462d8c5d0db623843b183dd08d60a94312815d0972315a235c7df0fba064c30a85f90c6e48d21eec0db001e0f74152c7db1e9e34443cb82a51d5d00361ed80a11cc653842c782f90a1613c401881cb01b611ac3d4800d090e0f7c93f88e11ea6003e31286ed2991003605094e108d61ea427880db0fbe1f6c006892f05a61774a8a8f47049a1bcc9e888e111c649fc43783e500024f547ab943b0db9003605094e11eb611ac3d484f101b6175400785770ae63b3c7a387af0c4a31840068c7f096243d22eacecf1b863d1c3d785d48f5318043058f4c88d713c405094e107ba1ea4235860b1eb51ea606d80a108e22bca235c0db1b86018c01c889887bb185406d80a10fbe1f743ed8193090e31144eb8c650aee15a42fc8c6118b618dc50142f985f20f6e0188f3285f3028473194e105f2121c24483db07ba185406d80a10fbe1f740c98f5b08d617e431d86351d661c9e4048f5688d7274c4ed847109ea3ce21eec055014244e430a80db0fbe1f740c98dff1b8600e464c8f570c6a17e401680c702510f6e24484870142036c23587a918920f6c1ee800f014253847678f471eb65a746e1400f8142538406d800f01fa379c7038dfb0e4e37723d4c487091200c41ff85a108ed1c9e3d7806d1d3a4f543938de303d6380a393cde71c0e37ec6ea87af094643d22d0c0fd1bfd11ae05082d32a2a37fc063812a85f3028401881cb15e9038e2438e5880630284018854b0b4211ac31282f929c21c643cf80e3278e398a071c2f90c3200c405094e10326036c07185a11c92040c2a583ff08f236bc0319465103e4c4449893751df50be623586250b4200c42a580e307fe036c05087dd0fb21f6c2c781930a16214c17c8cf51dee196c46f88e5262221fc3d484f91c92040c23c8daf0e4e4dd451282b505a63bec28a8ec512620cbc2ee949a8f53152c2c7850b0f510be623585a100620be441284f502063722412c0310a96163c28585a101c60ffc3d4c0db014231243acc10308f1168607185a11ea51c6630c8b768e2f0b54af087588b43040c10a8dd088db08546e143498a2e) (ReplayFast.packedGroup 6 0x3d43768d2d24fe23846f8821514b6232a07aceeb1d5e00e43038487073a0f8a001c3db04ee000401880db1dde3d1c01c860100063acc006c2030c4e1bcc324400383261f743ef83db07a200347ab863f0bf218647ad80011dde00e413b8f470062036c0508de503d609940018e310de60174046882110464e5c93f886f11ce4d7c14d8edd1e720efc91a81611a85003677783db04ee3d1c30083cb000200c425680db01421f643ed81930d521b9c310800d1d66350430c8f5b1e923ce400186fb2992313c6438c8511c2515c63585690e25003677783db04ee3d1c300800101b639aa003c26b0549000e1ed8277000208547a340018006000413b8f1a8003000c0008db30062000c76f8f091e1a036c05080071bde00347528c4701e2388a006c0030142036c0188edf1e123c340038def095a072c0068f110df603c41f084a51c4500360508031095a07ac38080de800f1bb430089ef118e001c78881eb1c45001e752891702b9000600080071b8616840f48eef001a3ce40c987dd0fbe0f447ab863f0bf218647ad84f5037e03d43008031095a072c3ed8489107249fc470948d03261f743ef83d10c7e17e430c8f5b00ee036c32a862706623aca0aec1fd02b907a677780db0c4200c43738601001a06fc32a88e124fe20e42d041bf8f3e1c6479c87ad1eb503d6050858f2bc25384285400d80ee012c05081be800f3d1c000c0db001a001c0008eeb01ee38b407e88c71bf5000603b804b0142000477981bf03261f743ef83d10c7e17e430c80310dda17f406d8cf501ea3a8c313865511c621bc37685fd0eea07f470f81c901e209946e58dea81eb064c3ee87df07a218fc2fc861919ea3b9c77b80310dda17f403b80db01423794a11826505ce03d4a2f93e31cda3bec31187050a36454207ac0310dda036c7628213266a095407e8dea8003012c05081e9032600046a0861901b6028407a8f6103d638dc46380fd1c0d03d60c980011a8218642c7850b0062121c37684ad0396131437d80f51e75131603b80db0142164c2c4858f03d60cc427a8e29118e03f46fa43318326350430c80a12846191c62c841d06620f7c3d694891acd0f7e1098eca866302842c4858f28be3782000c031090e1bb41e884ad0396036c05087df0fba163c0c983df0c7e17e430c80011d760cc4755850b09ea1c046b243319d7601dc2c7845b286e390c2888d46800307f4313863f0dda17f43ef87db0cb2238493f90fd0002276419843df9d6e1bec0fe8c5e83d301dc0dfc45b013d001e00683d1006212b40e580db01421f7c3ee81931b7e371c6d785fd0dda18fc1e584870bf218646e480dd037e42c447088df24fe242c87e89f307be001c0008dbb0d4a17640f48da703fa0cc4229c265039107a631f942301060b9c20e85150a5a1dc46e641bf9b7e189c3118da71b9a020c9f195c10e02317a06ec7a10f5a1ebc6e68dbb18ea36aa006c03101ba36bc24383cb1b7e18842fe86e30d520f4425681cb01b602841b683630fb20da42c7846b13de1bec6728d9518be35b40f4827b00a2570403e945f27c6417c00681131b9a372416986990e4a341a06ec0310dc61aa425681cb01b6028406e85fd0df6131424389ef1a92116c0f480f108a637dc30c81bf1c0d07a662f86a906da0d8c13f8de519ca09b40f444c58bfa1b8c354836d06c61314078827f1c3e37943ba8ea2898b0db41ad825f1bd6122c12a8cb6837f06fc4f94453809602840e0824d0bfa00c400180db0326114c6918deb0e2a122c7a29527124d114e02580a1038209342c483d103261f7c2c9836f263618842fe80770062036c243892711ea23bc95888e1107243f48588e0b00861e9c40a8dd908b650da06ec0310dc63bac2438eeb0d5200c425681cb01b6163c37d8d4908b63cdc06e86191e9a142c07ac4f51ac9037606d8031095a072c6a486a901420d8c0c98d41281a3abc938826b19c900c601883da814b3b1c1b183690c6e18ec78b8a5f1d4900c601882771ea500c677f8f330062000c78d80f51ba100c61ed80311e663d7c2fe80a501ba3d9a1eec20307b903763ef87db0c7e1b7436982650dbe037447480db14b60f760308330814b00c47998f5f0bfa0f7422980e308a6192c06d80a106c60da47698217080a4a94052830b1cf23adc61d82ed17c5101632386431d6e33547b143dd87a2021c3258f5f01b61f7c3ee81932b82101430f85f90c321bbc26283dd0cb913167a1846d8f5a1ecc76a44058c96021cae08f5f0bfa036c377865907bb239c9cb80db0121003605087dd0fb21864a70800c837f49fc3d688e11e8900c679983db006203d6025807708ae1e6a018c6211ebe1b842fe80db006236bc10a959481bb02842c4858f0c8e508c041945f06064a7420e84530a8500c679983db0c423d7c37085fd01b602844f780dd01ea36540ba8dc9037e49fc470945b0caa00c43cf87a10fa637320dfc3cb0c42036c050880d1b3624bc0df84f5275a1a640008dcd266649f46d341bf9b76114c2ed40f581b617f44f786a9014200e410a945b11c2239c93f939701ea036c050836d06b6097c0df8e07101a376417dc2d32a2903767998f5f01b617f44f783db0c960284ae0945b11c2237c473927f0db64e5c17d84051b2a00e40db8e651bba0374132826b1bca378a06ec0810072188406d80a10326)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x54fc06e864b00624b1c51385890b1e0f7c65f81c30c8e14fc5d940e19e8614540b080e08063003c00380010c3602842c792df00610586003800102bb1144a6c40e180063c3428b9234801f0374325800701420004830824d144e186c1e780db0fbe1f742c487db0b1e151ca6194d5263e038499f86450de6555429f800f18de321c6358c7702c2128435f8f050aa24cd2007c5890002186c0038547263e163c51380e10c8a14fc05094c301ba192ca6a87df079e1f7499f95550de605740078d7902ea3cec1098ed325be24bc7b084f91cb505d6000861b000e151c0ae84a1094a30d2007c5890b1e14fc1098161094212947638f051e2e388c28d800f1cdd05762c480010c36001c2a3931f0b1e289c07086450a7e530c06e864b29aa1f7c1e787dd267e55543798d7102ba05867888f630a2e3cea0aec0dd0002186c0038547263e535451380e10c8a1f7c1e787dd267e16242c7853f0de60284a61864b2aaa35c410987db1aee35bc242953f01b6057413281e11a361dbc79f8551210905760f28ceb051609b469b83331825038600094d52986037432580a102ba1bccaaa816101420004a6180dd0c9653540ae95550de6186c0038547263e07f40e18ea51d563adc96f892f09423aec0708e4282c31f6463785a319090576000861b000e4c7c0018f390002186c0038547263e289c31e80dd0c96000c30f80db0fba1f640ae92df0faa1d420aecf5b0bfe1eb4379865511be3c347599235262201bc9e640f58e0a4f349a9872c81bb001c001800101ba11a47a340dd947e0002003c0010c36028407a815d125e03740b0864d0002289c30f80db1e12393431a863b006a3c440038ea482c3037405080010c360574497953f05aa03d42568a270c3e418412683cf01b61f7c3ee819302c23c5472685ff006a0854379800d19f63a9447188e7267e21bc9cb8f110532300c2c882651c4639bc180956082c3064c000861b1a8203740ae82151486000451386f3014254fc06e81930c3608542c483cf0fbe164c1b7931b02ba0b5407a8003095a187c06d806102c202349cb88e719ed037605080012a7e057416a80f520c20934513861b01b6064c6d98dc904ee350431f8dbf1b4e1bcc6e380dd03fa11ac99a415d81ea0004513861b079e02843ef859306de16241b18369032605746d98dab04ee350498d863f1b7e369c1868dcd05d60b3a0aec0f50002289c30d83cf01b61f7c3ee815d0c76191c99f86452b82172a0aec0f501420004830824d144e05743268f091d8e3a9431a821100c220c4788415d81ea000c32595c101420004830824d144e3c347678eb30c7e05740308dd71ead057610b891881eb000451380f50fbe0f3c3ee861b267e18ec001815d2b823d5c0ba86f3095a028425086fb18d505d60018f4682bb37443ef8001079e1f7430d80f5267e289c31d80a12a7e0b547a982151ece018c00188f327a903d607a80030de61bac7ab8001037e289a07ac0db0002289c07a815d000605d40dfc6351e8d05d60018eb30006036c0fd872682bb0db41b18da71b7e18d413d8dc7094209ac66e866319d503d606d80f502ba369c6e381fd1011057600180db042a1c9c0018eb281eb000c07a8eb3000208540318a270c7a000c0b080db02ba19ca0b0c0010c36036c0508035246a39649c6892f1d9d05760008a270c7a0284830824d01b6207c41193970db64c4443788e727ae4dcc522829d0cba099419087671a9e3b5a07ac001144e18f4050953f056a036c6d38dcd03fa01bc9c68dab05aa372438287a11dba17fc47089030e52168c396400380063744050800120c20db41ad80fd04bd038627c8d6e81bf128c2508e348007000c06f84ad0002289c07082770c7e1bea070c0a1000241841b6835b04be289c07a866301c103d6050800120c20db41ad825f010e12b423d80e181964aca06fc003010e12b4050800120c2093451380f50c9a1bc4070847b01bd038631a86370c760574070806102c103862c4858f0a7e3a9475584a101c235c20b0c1fb147905762c4858f0a7e3c447b18f3b1d6e07ec28b8c7681eb000c04384ad01420004830824d144e186c06d81930c961bb42fe80df08f6350431f861f06da0d8c3ec87db042a09ec6438c850cb231ac61688e30d7e0e94a95886f080a24ac14e881d2d15037e000861b01b602842c9858f2566530c627849b2b8205d4018c92f0a1d000e00080a10062000c830836d06b6097c07980de800700040018465095a1c02018c001000611342568465010e289c30f80a120c2036c1b6835b04be1bec37880f5042a07ec75786452b8205d401840f5814200048308c6b0196535462f8573096231f2018cf091e9a3d2c7a783cd00c61814250868d0e0a101c53f953a800700040508593095a4acc83080cb093500061ed80f50142508c17380830c8e09dc0008087006212b406d836306d2000c94b841d08fa14bc29685691cea0c3c6588e5500aa0b4c82e864e8007000c000803101b6057469688a11052288a0aec03100061bb40c983db01ea350430c82770002036c10a8cbd0062000410a80030dda064c1ed80f51a8217ec0508de504ca508c06d945f06063bec38a8623266a36b412682fa81eb000c1ed8277000200c406d80f50dda17f40ae8ea300c20f74999826503923bca0aec0310006036c00083db04ee) (ReplayFast.packedGroup 6 0x28c416e83370f960d0c7a989db113e07dc760456380023a6c016801b056a0af40968e6287bf0f3c77f83d50a160f7c7a1455987a60f547b58f6d0b2d1516099875d0a890f6e1ed89b8891726b44df93a1136d11ae1da95b8874b0d041e341e9830607a40c3896083d311b40f484d9096611b40f4848b0cfa0e941cd81e908da122c33e86790ab226ec4d1832b08d624ac40e83c306f20dd44de954f134d11ae24581e908da19e44dd839b07a20f54aa895370eba11ac4db455983d211b41cd848b0cfa19e41e883d50b560ddc2ac8aa713ce0cac1e1888b123e5544a9b875d08d62a622acc1e908da122c33c85e3005a006c2fa87e90fca0e2c3ab812708950e964df89eb0b562aacaa78291142507a60f483a507c213160c184bf926e16944bc43a5891617ac2f183d1079e1a0434184db013a11d20f4c3a50fb6008c0f483a5096716bc2e444a782a607fa1d2c5f10bd61b4c09284a7097e13142ac8a5914d2295c35784b31e560e922acc4c5097e049424584a707a20f3c23a84a70be217ac369855914ee2a1455584b325c515662d581870ab219fc0c189af052e268a2acc5e30bd6151e04e8682898b2a8c2d58183137112fe0929587094f008c25381e988de07a2253c00106da0d6c0c384db04b627e2245c3cf07a211b43ac847288df0404004446d824a259a235c5ad0a7d118e53285ab13610e9623183d124b616c490783a523ed118e1e881551e520e94787446188c229cc3518a0a88c31a7434f89fe87bb16b42a0412587ba0492225c3cf07aa1432209c6090fed10362d685c8824b0f3c1e8812487bb040c1ee4405849e40fa1f2c5b30b2d0f8639f962483e701140f943df89ea25e21eec3cf07a20b921edc4b913690e965348a591392128c250924a83d707ac1e883d307aa0e9417e85c308423c6478d8596874b07ac1e883db074a3d042118f1887b707ac1e88f4308463c6a1d2c3d107a60f3c1ea81250b8a165a0f5c3d1079e07ac2568125073b0f3c2e18eff1dfa496a1a4cc9527ed0cc621f95cc865f0e04b2142ff86fe1c0a17ec5c70b863cc4799925a85f70f4c1e782cf89a21262152c4d1093d07ae0f583cf238d0a761cd83c2853726344b684b312e509de4c9855512fd08061008a6b097e2a02100c4b1097229ca0ffc7db0b5e496a0f5c3cf1dfa3bfc0f4c5c524b5079e3e3875283c313f41f341cb8c12079a0e4c10301fa364c81c41c385fe0bf20dfc1370ba61a9a0bac2eb04d607320b0c60d008a156429b40e180ea50da06ec05f01b9037e301865881bb00dc50240db849e00f424581a7260a02ba052c7ab065d02862448d9c8063095451e400f8a1a54f428740078f5e4b02001c04507c900060018f330142000430d906106da0d6c538800100620284a9f82d51db60004230800f01c2001a007c001001e112c0b080a501ba001c05080012a7e00c4a708a2720c2036c1b6835b01be0ad4278874715fe085c1008d9b1b66369c1a486451b990296050800120c2158c06e80a1000254fc01882d5056a289c30d83cf01b61f7c2c9836f0b12064c0ba80a504ee350498d8dbf1d5e4dbc7a740a59b663c2423080a482eb0284000906106da0d6c06f80dd000e0284000953f0062538451382b501b613c400784611caa36fc1a48f4f0c7a191475781ff0c59037600380a1000254fc01882d5144e036c0b08dab01ba3b3413b86370c7611840528ed7183a530c278881082c30284000856320c1037605080012a7e00c416a861b01b6064c6d580dd1d8e35042258e9f2986080c3a38c5081bb028401894e1000254fc16a8e451b5600d4003861b079e036c3ef87dd00c6037476b9375115a22ac41488e7106a023c74f8723267e3d1476940dd80c6028401880012a7e0b5451380db01b903d676d80e18f663d4a003c0071e8500c6050800120c2001c018861b125e163c28794d5092a129a018c001014241841b6835b0062037e42b94d48063001c0008a27014254fc15a80db09e2003c2318461089600c46d58ecd1d963b5476387ad0bfe018c07a8ed701bb18f43228ed326623a7a018c001144e00c4322863d001e118423180db2b8203743168dbe81bb0004007846308c2570451380310c8a18f422580070c3e036c06e80df121a2de42368f3c81bf237c36d80df1d4a1af478840df86da0d8c13d8001144e187c06d88df2622018c20388e7272e028443080df1d6e11bc69740df8fb62c0a06ecdc91b66371c6d387af00de4cc2018c001001e112c2308463014254fc00392c7006205d4ae08afe806316242c7853f1e9a3cdc7848f4f0f62145c5d9400f8142104c000400780063ccc347800080070004050906106da0d6c003800308ce54bc959400381ba0004513803101c219140e1803101ba192c00780a1000254fc3ed816101c2000c3cb87470fad000e07080df0002289c17386430c8a000c06d8f0d29723aca06fc001144e0384322863d0c86037400380a120c2093407b80df1c463a9443e8f1082c3000451380e10c8a18f4321803101ba001c001861b00b2036c2c4858f0a821e440b081bf1d3e3b1c4048ed2837f0db41b1827b0f661ebc68a887b1e7505860008a2701c21dfc0508afe81c300c400780dd0c96000451380a12a7e036c2c4858f258e03840b0817518f23144206853e82eb305465f8f3e82c3038400780a10002)) (q (ReplayFast.packedGroup 6 0x31c12c45a1923e09c22acd5ab01a608548a24461830e26142cf86a2873b0d14aab42fd936a26fca9589a884e3267c4b9952b129908964df85a914f1070e13881c2843b09447af41d3885611147e841858b420894554876f152d00a6b569130804711844c28023030a00a417e8461130a008c0a9855924b608743f081e90bc60f442fa83cf03a63bfc78d8f3308420e7452442fd85fa156410e87e108c2261401184a703d2178c2fa81eb14d2074c1cec5730af21d4217ec39b043a1564230898503d21aa42e381eb05fa0e740e987110be2246c48f87f28be30de40f487e3090e168cac38a570ae629b22acc461130a170c0f4421d933211844c2802303d2170c2e641d383a61562011c21d0c9e008a069c20703e208247de402988c2261426f821c804700a44d985ab004629da014c5a70b5226f4011c461130a07a42e18023003600a43ec954f24b6034c00444bba1e207ec7d1446188c21a72258c4b114d612ec52c44b1896212d452b45db8e7e04b40b145cb90860b6a2a3c37f0bb511be128902c88c745140fe910288c3193c10e43d381aa492a14dc0ed2bf9087610e84ad2b0e0a6c10ec21d2b6a006c1e983cf0052118c25381ff08c2034c26a849683ff07fc1ac87e888c7118c10e89850a8e11bc2cf89a688df0f4c1e785cb1c4211ba2e5c59f135d151eaac83df130911be23785a9052a29ca237c295137111b64d785a9149511863ed85af07a60f3c92d849d1eba11845518a110d4229da231c4632b6a1f6c92d818100460f4c1e7846f092e11b2231c18108c611b6ab1854688c756d42d78985068211b42d9858107030f4c1e784d1092d0ace749885110e1087610e838d0be217ac34786d6843b56d423685f10bd6172c4c283410e8e172c0c48759070208fcada83b90d72172c4c283410e5a1f6c2f585e307a20f3c159846308ee1a0c32980f304f208749f746538702097a231c0f7070208fc23142b3870208fc1dc898506821f6c2f585e30d020acc36080f708c703f4394827885670d043ed802d0bea298c23192791e6248141b886530566274a3acc5f10bd61b5a3a3c3bb0dae08fc076834f04f253fc29883092cf51ae635c85cb130a134434c46b98b961ae4ada898506821f6c333846c8e5b172c4c2859f13711ca62f585e30046006c004810504b2086c84846b9804611ba2e5c2fd08d9168611287650ece2a6a2a3c5a10b9512fe3f386b888db12fc23681250a8e1ca426889b08e5307a4391c59f1309151e25f81e90d32261225fc5f10bd61b4c0f48985068211b41e883d501f604040bc854704ee16cc25f853e8a8f04941e79077239a4104463921e88db07a44c285eb0bc60f441e795b5068211b423a854708e51c66016801b079e0f54aea901b024d12fe0f4898506820f44016802307aa09dc2a0878f028d0d061a0864d0be217ac25f86d725f112fe1a0802d004603b4b37834e8683008c0168723028e1c6425f8341127a25844ad895512fe0c641b98727a49a5062391c3410c9a17c42f5802d00460ed43be82810ffa052436b87231282263414b89608e470cf4ab7471987a20f542d9877b0a9112fe1a085bb07be569c0c443df8b3a26621a0c3af06820e161bf83a486830ebc0c08341078e0e141ef859d13790f7e1d78341078e0e141ef4341805a060400d8127097e0f3c1ea83410a191c5e15b913a8e2b0e7c291c1390a451c4e1c6868e8d830f441e786c12afa1094361c4331fa51b061e883cf235e0cc48ef469d8b3625b2326c69d2ab21a7432686a68c5b0ee4316469d8d3a0efc2dd81890d1b055434646678b0216cc92d4341805a006c1e783d506821f2433346bd87760a0235cca2d0b5226aa353c59d0b3629da352c3b506761df4b1f81ae8d3b1a744b086a3830224da34ec9612ac60f7a34cc59f0b3626ca34bc00121211a3e06392608d1b1f6caef4667824e144232ec64b0f6d193e26b95868bab17548be8fca8c9b0f4c1e784d701921262324c0c90e7518b6366827e8c4303240b145d38736174a302c39102c5176e19991328bb30a9c1da95ee8bab3f1c219843f22f1174e1b995412c710bd6150831d0ece0bd22e6c7d902a6496a2e5c9b30b4e26f22d0c5ab0b5229da2b1c6790e01074e0e9925b06b21fac0a984fb926e0f7e2d58998879307ac2b9846283a7074c1e784fb1dfd074e1ef83cf1dfe182c000835b06d216840e9856314620b741e485cb0a2a0f3c77f80011d3601141e88f1b0bd60f54001889711424c4440b81a903de291476087d329ce15221e4ca8d0fb62a442f585f515121e4c50141d38b420f3c77f80011d36011430583d11e360d6c3ed83690bd600b401185f507aa14440e982b505ba048c1e4841f0ad2000c3c98897113a22847b79311120a205c38288eb03521cb47408769029a0c042388ec103ea37421e4c7d908c60f4478d83cf1dfe008c00d842504a6447c7a941d383a60f242b485cb14550f263ed8a39146e17ac2fa8793140628ca0e9c0011d3606341e78eff0c160f4478d87db0be217ac1e4802d004617d415c8edb0b9a107c2b480030f26225c9588f6f0db64c44317870511d6220c740814d06020b9c760806f03a6488c13286b90dba3d9a2e6c7d90b96299438f8a628b4316842bb89670b970f4478d83cf0b8b3bfc21089c304a516860008e9b06b60da42f580230ac6) (q (ReplayFast.packedGroup 6 0xc2c31b8d26889700043ee835b0fb20da422543db80023a6c3ee87d9056a0ae47b687c52c510f260ba80a500023a6c76d820506b60d8c1e387dd0fb20da41e483db089718442e5962887b70f7c7b78edb00020d6c1b48f6d05ba0f6c1118ec107c31e941758cfc87bf1f743ed95be87b730bc6188321186d0f260ba80a500023a6c76d820506b60da42c787c51eda0b741e49437273e398c77f851128510f2600d87bf1ede1f7c1b4858f0446529c4fe8ec082eb3b6c052817507a20f221ead3630a0e0b6a1e8c0011d361f6415a82b9056e3db473187bb2a2d0f267a980a502ea495c78d862500023a6c3018edb040a0f441e493a51dfe011421281a9255e23849d48f5e87933d4c052817524ae3c6c3128edb00020d6c1b48f6d05ba1ebc1e48d0508563cca1e8cf53014a05d492b8f1b0c4a000476d835b06d21e7c3dd83c905ba3ccc379842b0e02340a0bacf53014a000474d8edb040a0d8c1b48f6f199605d43e793a51dfe0f441ea830f07b64d4478d86472d7d0f6e0008e9b056a0adc73180490a0e4d621ead3a51dfe000474d820506da0d6c1ed8e630092141c1ea82b5025a042c7af825b1d0209441768b0887ab00041ea8e9a87b7000474d8205056e0f569a892971e350f467b780011d363b6c102835b06c60da4760822f061a0baca1b8e6305b60adc61741759ea6332c7b780011d363b6c102836306d205d4760822f061a27320bacf531ede188c6658edb252e3c6c0ba83c980023a6c301820507924abc4708657079f1bbc7af43c980023a6c5ea82fd81fe383a0bacf330de610ac3808d58814b02947609297003606547a180011d363b6c102835b06c60f1c3ef836d0fba16243ed858f1e3605440ba82fd0a7e191494a9355061217e4111879f0fae185c7a98f5f04b63bfc1289351193e0c6465242fd9e863c6c0a8817500023a6c76d820519de3dbc3d585171aa635ac62541759e363d0c2c4858f1c3a3a020a8c01b032a1f7c3ee842f08463d4c77f863b0c2617e2052cf4300023a6c76d8205014a3a040ba8f1b20ae054442f92af070105d600d8e8100d63b6c174836306d2071c18587df0fba05d448e864305fa00140868a3b0bf10bf60e38f4300023a6c76d82050fbe3d4c11787d71de2273c47e8efe82eb3a040e38f4300023a6c76d82050b12163c7b785430a364f4c117901e814b071c7a180011d363b6c102836306d205d442f8863255e22e4052944d1ede0c343d5863105d60bf411787d5187d0bf60008e9b27a614543b885cf2a1a0aa607e8e0e814b3b6c7a1817510ca22ac431887f10be4abc0008e9b040a3c6c05282fd1ece0e049f682a88703000474d8429085e108c7998f531dfe52cc70781a71ebd0d0600087dd0fb6309c6669357000a56fa052c1c71e863b6c0008e9b0b120d8c1b4858f1ede0c3429f82eb1dda398c15b80a485fb071c5e842fb8c7a1f743ed92690f3a1454204842f000a3d4a0bac0011d3608140ba8f1b0c6604dc154c0f71c7905d60008e9b040a51347b7863105d605d40e684531ecd09de1b183690eba0c34987427583de000474d820703e237440708ec084c33bfc7af80011d360db42c9835b1c1e098424e8257195109c61c894af0fd5089600d83b1047e0a9c13a82a902b20dacaf9802f2b8e58d2100c3af2c1507fe1b2835705b507ae02c90612296418a0c2c209049e3662060c01b017e5a6205dc01b018202ea0b9caf115fe0c9c5764171802e4e0a0b7d52b248a4bca092c37325d500b61bb832c80471d8c3da401b824a05fc4c28179098a006c346802d0a9615dc2b5816f01da008c1db928f0b3e118401189b5135e26c44d384b50b7e233c48f848b052255dc4d1416f8036131401685770a9604940bf898502f21a340b789b505fa26c449484b52cf905be092817f0e4500b600d812502f213141e783d50e32143200dc12502fe2614346817902aa07ac3ec925b0b6a09dc01688cf00361682016c5bf0b3e1a6432783da8037008c092815503d61f6492d817302e213140bf868d0bd617d42da879302de05e42f183d1005a006c1e783d511aa20740ff87e7024e1a3c286858104020bec268827d01fa11dcae98e9103aa06148d6420188c211b411284bf07360dcc1e141ff91aa2074467891f00464a3c2f585f50f261184327846d044a09fc1cd955106ca0614187831707860a741ba89a683d713ec09241e981da0edc947412584e21f6c230802303d2054c253925b130a16cc326834104ee04941c082010b7e233c4228961127a25cc4c6839925e60a540b5894d128e0354aa64125824a259a0f4c271098a11840c481e903fe0f22092c2710fb6118409281eb130a06241a081530ccd09c6262846100460f7c1f0854b0ad615a42b38985133e112c2df88cf108a247c1388961127a264cb0c952101aa256cabb929b12820a444a3444b895a561c25843e1933e24f423081e9031213142258123130a04941ef83d112c2259c2a2888b0702166c1f08a2d2c9e29d22a2c845123e48fc2a2955087bf16e426283df130a15cc0f5896687bf11842dd83de8d433a042e6c51d1edd16e623081e9130a0f7e0c485b90b9a0f7a262c4c5130a16644bc44fb82f213ea34ec5af0ff50f8634e83e107021a9a34ec3812d3d0f862bb83e0853b0ddc14e468f88c225844c9832712a9194e1da88008be3) (ReplayFast.packedGroup 6 0x2040008e9b1ea6180c7608f6f143603c447088df1ba24abc36d80dc81633dbc7a987a71d82152c2c4836306d2163c7408543062a146c1778d1f26f205843e640678a96023c7b780011d3616242c780b11ea6180c0338a1b11be1b6c07a8e810a864e8c9a48ec081eb023c7b780b11ea6000474d860300ce286c46f86db11c24abc06e8dd1006e087446840f180023a6c7b78f530c06286c47092af006e06a415a88e7272e237c36d86230a96001c030883528d2398c17394af00ae1d6c94887cd02f60d1a06ec00700023a6c1318ec126b62f5471e80f11c1d019e0478f6f01623d4c3d386230a96001c2c4858f088e374403b93c326ca106c7b38f5f1c7a150c488826311be3b0436d826f00ce073a058c7df0fba184c746929c811f001c18b808f1ea6022c1ef80b101ba001c3ee87d915e60cd4b148f6d170a499c5c140dd816251347408007062e023c7a9808b0fa63b0403587db0fba190c3c9851507be0b9c63a8f4303de09d49f586871cc63bfc2fd94028163001c0478f5318ea3d0c32194870fbe1f7403b8e8d1ba2184c21e8efe811f190c04794831ba1023ea268e81000e31d47a180011d3600dc107805f088e023c40f86db01621e7c3e9891d1d820b9cb2440b1800e31d47a1944d1d02000474d8037088e083c02f808f272e239c3018501014b4a5c760400780023a6c76d80a51ba2082c00380dd01ea3d4c301810d02ea3c6c48e80b1289a3d0c740844700be3a7476082372da105d60008f591d3504360008e9b01ea3d4c00380dd014a374408692971eb23c6a086c0f51ede04343e78f531db6000474d80a51ba2082c7608233180a09dc42f843f255e3bfc1068161a95e398a086c0f51ea6001c06e80a51ba2000474d8f591e36043411b9422821b037476d80011d3637441058ec10466273207ac00701ba3b6c0008e9b014a3744105835b06d203d47a1810d1ede05d47b682dd0fa20ae43828d05146a4dbc0b084311d823bfc78d86131a8105d600d810d1ede02946e88edb01ea3d0c0008e9b041600dc3ef87dd0c2205d42fc8d250c763c6c4fd8ec082eb04347b780a51ba23b6c07a8f43000e03740008e9b032a3b04175936f14760adc21e8e63295e3bfa086c01b000e3b6c0008e9b0fbe1f741ad83690c6e0f7c08687b9000a17e47b682dd057228a207ac00701ea3dbc3df83de81eb006c00381751db6000474d80a51ba2082c01b87df06d2163c07a87c51eda51f442886db180a3b040ca863b294e227a07ac01b1db60f6c00380dd014a00043ef87dd06b60da422582dd1a0a33f451a82eb05da3b04740863b2d7e17e478d861304a5037676d879f01ba0f7c7b787a50f563db42258f4281bb1e7c76d80010fba0d6c3ec87db06d23d4c07a87af19963d0c7b687950d1617741ea400783b6037478d934903ba3d4c00380f5199614b47a14007814a37440ee8f5303b6065406e8f1b1a82000474d8edb006e082c17380071eda185c77f843f1ebe191c0f18e8100be072a0f1d44d2d7e1f545c141dd83b6065406e8f1b1a82191c0ba8edb00023a6c0528dd1041600dc1b183690c22184c7b68eff28fa2164958935f1e864a8cb5f830e81bb006c0ed8195014a3b6c0008e9b0fbe0db43ee835b06d203747a9863b0bf2184430996a31eda094c7af825b0572094464940dd87fe076c76d80011d3602946e8820b006e1f742c483630fb60da42c784330c060774740830f01ba3d64410879f255e4d541e881a883bb000474d80a51ba2076c1848ccb1eb1076e1738edb00023a6c0528dd1041600dc1b187db06d23b04186830b289a3c6c9eb885f10ca4abc9cb947d14323db47a183d10a6206a4a1786031ea505d676d80011d3602946e8820b006e0d8c3ed836902ea0b9c0ee81db1d820c2c0a280811e364f5c42f8865255e4e5ca3e8a191eda3d0ca1783d12c463d4a0edc1751db6000474d80a51ba2082c01b87df0fba16241b187db00f6076c041807f03c6077c0bb8f1b1d1a0ba47a984330c4a31546148bfd02de4ca2174cedb00023a6c0528dd104160d6c1b486110c265a8c7b68253057230ca0eec36306d20c3403f830e82eb3b6c0008e9b014a374410587df0fba16242c78175010601fc78d8e8105d23dbc2a482ed0a3a30f468b81dd04a610cc74686131ea50ba60418f1b1ba2000474d87df0fba1f6c3228e8d0f2a0f643cf8f591ea505d600d805b00423b6c3ef859306de162476081751ede0d0478d80810162247498d8e811e8604343eb861705d23d4c7788efe868305d47b78ec11db6000474d80a51ba2082c3ef87db0c660d0443293732716099474080791c7a09bc5238f6686833b0431981751ede3b6c0008e9b014a374410580370fba1f6c9cb92b114323d0c1a08f6d28fa214436d937327163a0403c85311c7a1e74137863d1ecd0d063ec87db0f761a2c9e283df09e23bfc5a88f5282eb3b6c0008e9b014a374410580371d82016ca288092814b3b6c0008e9b06da16241b183690b1e0814052807100ea01dc0398e3d04f23b0478d8e81061609a417483411ede152428e8cd0814b000474d8edb040a0d6c1b18369014a05d41ed83c908a61efc3e2830d05ba088c57644539db602940ba83db0792000474d820506b61f641b4858f08963db416e84531e16088ca1b8c39186e144499044538fba0d8c3ed8369061a)))) (q (q (ReplayFast.packedGroup 6 0x9ac43a8a1719c61abcae28ce08143023c7a980671e36001c05280a11ece18ac05788ad10ce02c488e8ec0816316242c792d10a9215043e187d2815f29142048ec100da4b4474040a1803602940478f5300ce3c6c00380011d361f7c3ee85890fb2163c31a80a113a2314c9c885f91eda17ec3098eff1d2a398c00188a5148a3b0496880e10a920f643e94003808a49fc95780030e4a06a2050c00101423a6a052c08f1ea6019c78d800700023a6c62580a1844208ac7608dd1148a00dc45688290ce5023e0338f1b079a001c0008e9b031a16243ed858f0c0602847a1842f014a3d9c0578f6f0a7e145c3d38d551aa6023c6258403067a1abc35a876d1a2d02be00380011d3602bc0fb820f1d824ffc6e840af814a3d9c0338f1b01423d0c00380af0fa63b040338f1b014a3d9c0508f43085e000474d8603182d02be217862500023a6c301879f0f7a196c7b688e111be4abc9888ed102624fb47318e811c7a042c182807910ba0534760851527fe28946e840a580ce3c6c0508f43085e189400380011d361f742c487db0b1e02947608641015e4d5418193ff0f7a1e746e88f6d0a2a083c51293b1232902be00d87dd0fbe019c78d80a11e860294760933f0c820654217864b0b12163c7b7853f0a2e1e9c6a987cd0e86185c6a684f31dfd029621780011d36180c0fb806f014a3dbc50d93b12799029603780011d3607dc21786250c0618f4402879f0a02074446f82e726220bea050c0671e3618940008e9b0c06192c003836d0fba0d6c3ec87db011e02843e187d31d8202946e880af084a3bfc9d28f6d1ebe096c3778251016249a417393d710be1b6c95788df01ea069432b8e630e3e1c842828cc28163000474d8f5f04a20db41ad825b1d820d8c7b3827b0df209ac64840af800e02843e187d31d82023c0008e9b0c06019c78d88050c7a305c7b340a5800e02843e187d31d82023c0338f1b0c4a000474d86030866201431e8f671d723ccc0529409144902960008e9b1156239c06f86e11ebd02860508dd1011e019c78d84330c4a000474d80a5079e037a052c43300023a6c0318037273502867b7808f000e0db41b180a500e6028410f8301272a079414d93848143019c78d8ec1000e023c05780b11dfe028479980ff04c102c603980011d36180c32593a51eda1da476e885d11c2042c95780f51cc502be760808f00ce3c6c312864b00023a6c212842b1dfe3ccc9d280ff0ed23d7c70780f904ae1bbc71e82690da902967b780671e36000474d836d06b616241b183690b1e3a042a4851d014a3b0418a82ef04b63d7c1288ca2814b019c78d8007043e01d4625809f084a013477f408f8002082474d406780023a6c033808f1ea607dc052408f80ce09d473181ef011e3dbc00380011d360d6c1b187d90fb60da42c7863927223db417182bd015e3bfc28884fd1a1e34345178d251ebe02c47a193870f96342c3b2821919f102c6382860d0f4614dc68589090cda205c684869f035502be00d8e6300023a6c7b682bd06d20d6c17187df0fba163c30989cb0bf23d0c28784f9145d019e00d808f1ede001c3ef87dd06c60da40338f43016202bc7a98639270e184c7408e830bf23b0418a82ef12ad02be05880671e86023c7b7800700023a6c32586030c4603740578e6301ea4abc47080e31e6611146e893a50ed21bcc32b40e3800e019c7a180b100023a6c30180af1cc603d495788e110aa23c40478f6f01c63d9c086849501e2383a086c6230c96308c3b489111ebd03c60008e9b0c0612147af8257124d02be0008e9b0162019c7a183130a0a17744058f5f090a03c4707803d04ae069c9b288551c7a20bc05740f18162019c7a185051016037424a8f33088a03f46e840dd80023a6c30180b100ce3d0c0478f6f000e164c06e80f11d02043407a8e630a0a202c24d80fd02be3744095803729e5043642892af0db623849d18edd1d823db40ca86171a8103d60008e9b00821f743ec81a91da20ad47b687c926c103c60338f430162023c7b7800700023a6cb5f852f0bba50d41898f6d1cc63b7495a8ed081bb019c7a185c70fb22e142ce8b7e8163019c7a1808f1ede3bfc06e80b11ba203c407a8f53021a105c740410d836e188c0008e9b0c1e01143ec8821272e49fc95788e7000606a476e865b09e20ad47b6879f0ea903d600080f51d3503c60588dd101ba000474d8eff00ce3d0c0788f5301eb4e1c740805f043a3812078c0b11ba23ccc06e80011d363bfc307804500ce3d0c0478f6f0c46003437994c91d82239c9a493970a5e023402f8e808163037477f80b11ea603c479980a180023a6c05082a881e3000474d947f01fe3d9c88d8e0e81bb3bfc0008e9b01ba3d4c21f84371ba23ccca3f8f6701fe383ca4186471d821ba4135818481bb000474d8eff0c1e01140338f43000e02c46e884391e663d7c43888592562171c33584f107ce12340808e0e816318e477f80671e86001c0008e9b06b60da42c78077045650dc9c98e6305c63db42888eb080cf023c7b7858906c60da42c7854b00ce3bfc0588e810a86146c9a48ec1062a0bbc68b843b087a3d4ca6b8dd08163019c0478f6f0162522c7a940b180023a6c77f86230f4e10ec9e392ff1cc623840858e89009e0982033c0670c723d4c05884470882270c6e840b1811e019c32386390162) (q (ReplayFast.packedGroup 6 0x664723837088df079c25f80fd0326095423743cf84aa094481441e783ce0f141bf9691093a24fa0f3c4bf0bca06540cb85f70332064c1b883c71b4a13cc49f8231067e079c0c98e991ed609441e744f382a60d144d085ab13c912fe7ae84bf24c513160768278897744341279030893b25441e281950326127425d81f904223e8225fc383091512c684b90ad0572423a253c38f28e512760ce894288a7060c229848b926611b62d58994803717cc2f685e50bee16b427185c90a1a135426d801a88c315d42e44453830657ac1ecc3d91265112e26685c8883713642e44417a64a100e269954487bf16ccb2343db926616ac4ca92e907b316944ba43d592a20c644ae43d182a61f641c89262861717b40ca85f703320c2c18883b50f250f3e50689f10e3e283a1e4c98f12a21c7c4ca43818b5e55b21b4c3691002161c3f483570d290da61a987e886c705d496543418f16096a17ec6cd10050bee0ea92c485db1e0cb3a42e98aa25772159c2a72aa50aa610d95b28537091ca3a4277826609d6354959e83b7009400f81da84c31e2c3c280b084b716cc3fd4253a5a2098c23941e58602079211ec03703ea018470a9468846718dc38680b0843b07ec9d74219885e1e9ca5593cc82a3179c19b82a70bd217740a8420d8efa4cb2105c07d253d078e02e80330111077624f933b2261024621680908037006cb4d41db803656720e8c01b22a9073e00d96a68397006ca6d41b7803659e20d5c01b2a61069e00d8742834b006cb0141a38036518a0c6c01b225905ee00d8f6482eb006ca244161803640920a8c01b281504c600d93e68243006c3c0410d8036562a085c01b2afd03fe00d958481eb006c09040f18036551a071c01b2639038600d934e81bf006c99f40dd80364bb2058c01b0bf100be00d802e815f4a742f38482814b16cc3bd87fa81431414961408f809a0fda045c3192c55019e00d96912b8900c603a8223286d001e0008da304a2370a001c0011d36001c0338f1b011e3d4c00182751cc600c477f860f01423d0c211823d112e4c440458ec100de29149e6851501c203747b7408b800e019c78d808f1ea6000c0508f4304ea398c0008e9b00623bfc3078423047a225c988808b1ba213dc2c7850d25a202c49ff8e810b9a3532045c31700023a6c0fa93751d823dbc04587d28143023c7a980070f9600c4001827503de019c0008e9b0b1e07c4760863b01624e44288857e8063000c0f7808f1ea6001c0008e9b0142272c31d80308143006c0338f1b011e3d4c00181ef000e184ca108f6f0c5e09d473180011d361f7c3ee85890b1e3d0c29f8517014202bc52e88a90bf24ddc31d8ec103ea01bc6e8804d272a3a0417793f481433d0c00180671e36000474d8151006307c47604003811e3d4c0338f1b000e16242c7800300621f043e580e10a7e3d0c06f84310846374477f822b009a4e52018c003011e3d4c0338f1b000e16243ed858f0142038c0188f43086210a46e88f3304564424729868919125ac4269853f0aae361a018c00700ce3c6c0478f53006208847608633014900c60478f53000e019c78d800301c6184c2c487db0b1e272ca10863b1ede3b040188e810a92147463d40e380023a6c1b6835b0fb6094c115825b1ebe094461240a18006023c7a980671e36001c0008e9b0b12163c05086370fa60f7c06e8ec105ce0c1431993d70a82217c05292af13963bfc1298f5f0842069c17e8f328143000c0478f5300ce3c6c00385890b1e3dbc31780a1016214fc2a48ec1014a1714018c06f139651e431a8dd11ece10b479994b31ebe00c470740a580ce3c6c0378003011e3d4c00380011d361f6c1158dd104a600dc216861312423ccc98c8e631c1e093c05288510db6073c9d782651ece1bd436c40a580023a6c3ee87d91da2068c7b682b503cd02867b780a10006023c7a980671e36001c0528e8101be3d0c071822104563b046e8825326f6518473140e3800e019c78d808f1ea6000c0508f6f014a037c7a1836306d21a2463c8765187a0c5431d89cb1dfe108479984df0b01037e7408f6f06c60da421881511ba23b0418a822b05de30f2052c0a10006023c7a980671e36001c9688ec1014a1a2463c876527ae217c95780df07023d0a06fc00300ce3c6c2c080df1dfe108426f8f3281bf001c00080df1d3502960478f5300ce3c6c00380011d360db41ad8369045637441298431085a184c7a18f33286a518498c8f6d1cc60b8c7078259057a093c64b40a18006023c7a980671e36001c0008e9b0a2a028476080dd1ede145c3b780a51e864f5c115885f04a64abc06fd43528c23db47688e6281bb1f743ed86370f2502960338f1b000610043b18c6c814314549688d110d41000e0478f5300ce3c6c00387db0142145407080031d8208846888c5514063142001c01b000e019c78d808f1ea6028407087df0fba1f6c0528f670c6a000c06e85f901be299a070c7c10f963dbc28b8f4281bf14543ee87db0f26280c53040dd8c6a000474d87df0c2619c477f82b31ebd000e00d808f1ea602947b38635014214540338f1b000e000474d87df0fba1f643ed89d118a631549c885f91eda17ec3098eff0006217c9eb82e70ede1e747b740a5814a1aa40e3836d06c609ec41340a580361aa40e3808f1ea6019c78d87df06da1f741b187db04f6) (ReplayFast.packedGroup 6 0x433428b90c88437086c2454019803213ea1ecc01907b10b6e00c82da86170064185436380320d8a130c01904c1054600c8150844b006411240bb803202ea060c0190181144e00c8d2483a300640e841cf8032073a0dbc019036d06ae00c81aa834f00640d341a5803206920d1c019034505ee00c817a82eb00640ba416180320582098c0190261048600c8120897f006465d410d80320432085c019021503fe00c80fe81eb006407a40f1803203c2071c01901c5037600c80dc81630064058402f803200ba035c06b27b10b5602c82d4832f2d3c58482871645064e1038fc2824707ec7d840198032064c091401992ba00641488196883b010425f41f78b5a107200cc93f032600620fad0fb03ee45bc0fa8ffe83ef083c0fb8fbe8317028c304818a8a1f028c0c5450d8a26455c88881f51f9d141e2d6856f2649140627185670a8513ee0d380f5249d13dea119186804316b401042ad855a5592279c61b125d12fe0848e2a894f18443f2441b8ae6106a16ac2d526b9127600b80130299122e025914088df0974236d53f093d0f6e58085ab155d0f661d8823f04f2077c3ec838f07aa03c40ab963287ab0e3c930434987721ffa142c59b15ea166457b826d077e444c168828485870b0c403428584da0efc8898349050a0e44310850915fa0f4626b841885e70dcc17941a5866e0692174c39f05d1078602181e0866310dc19843c980023b92119c00121690876030821c8333066411942fd87720bf20edc01703b500c62388030878f0cdc2ec418d86be06321d6c001227d0bce18c82f2834b0ec40d242f186e60bc21d2ca2729d10e4e000948087070cec921418d86da06321a4c26d2aea444a185c5b325ae0a6c13042db8b660b6a17dc2af0e1d0b6e13087fe85a3201c06895970587538412e42c1aa5a4b64b6242a395e20a1614a8ae884db167458041e7875e0a020e4c23f28490686136907d04d245d20cbc9430327065c0c98195126616ac2538994833f0ee41b84195871a17c200dc01b1401062e01e8348822b0a8448a40db83e208248b840d7866a0bea015c5af2649009e2b385af0043137c2e4401b9116211448f8452803306540c980db075a006c0c1801906861f1c11880fd07920e441d240198036060c0bc83ad01b6048c2f285f700321d4c1a383d1076a0ec40e483db003605e449c898f0246006c0bc8019075a17942fb875301b60e441a383d107260ed41d881c906160c5c1e1888b108a48fc0b58065111a21cc48f87110316166c4b48621022a25444a1892d1336252416082c32aa21fcc3af876101ae0a8c0d0819f0d6e204a00cc0db075a0b4400d82d70c42060c00c80210056009c0f383c7153a169c53741e7875a006c0c1874d130216644ba401b8036263c1d6848b0e7e0f6200dc48b050a036c1ea833500360e0c0918189128625ec4a885d3133616bc1da880103ce1b3416d43d580360a141c183ad01b6048c1ea846d0e9a24e44ab897b12ea0ba609c82e888db1e7c1a3401b87061e7c1d680db0246062400d82d10fd1114eb0c960f2abd006e2f28019005617dc3ab812700350e0e091838312b90f6e5038287143d0e0e1c182db12850f561cc839513890eb61d681832aea0f264c083c78b3a26521d6c9330fca11b20f3c1e713110ea62d685670b91006e2b3801a870706540cb83b709890c2e1b9837513e10a16091895c8393271c52a8a1502de29320a4c39b211658e206dc0db2d2202744b140dbad22107c06d812312ba263c4a1814903922604b4880f70616157c1ba8957065a224444482850b7d0c2e0cb838283935a4401080f70bda592c2f28681032e00ac0c1817f126624e40e48383028d07264c7819703920c2c1908957070744a416d430b8eba0c2c3c7899b053b1cbc14e430b8bda17dc3ca838105b70a1c4a441c9832a0c444ab8321050e252413e86cd2ba2266a0a4c98f004217b401585f712f607240bf814912720c2c4ab879906421d9c09c90cc8393263c4bd8557083e064c2c0898103920a1625a896e83cf257414a894281b7592c33d969103de048c0ca8197032603f408180f7050a079c13c91292d6e0b6c8c991a5222241ac06d9032850b1ee4142812308a60624a7f965303cd0b6e1ea8956850b03dc07e8123032a065c0c1828506a609e40f3428587060e9416d8284874b006401585da85b7048c16d438382461d0414282db85b6293c2ce8a5285b70a544c44285941e167450341e783ce27b450a82951441079e0f389f5051e28220f3c28705122942091c12303ce0d4c0c083da8247079c1c183ab02460cfc49f8949050a250a091c19303ce0d4c1c1819905b60b742f285f7074a1d44091848a874b0e0c0c981e706a6066416d82dd003200ac3a696d68707079c1d689390706079c1d7899a8707079c1d281e707520f1c4ab8393070625421e3c19503ce248c1c9884702d603541c9826d0fe50e961d5894884db09b4135906887070a8499c8942868b1aa437e41e783ce0d141c187d907920e0c2f285f703ce1f641a287531ed90d160f38453074a0d1423787d913ca16744ee43a583ce0d6c1e3438383ce0d6c1d281e706b6572c0f3835b078e079c1c181e708df06540c98ec103e23a6a1c1c33313c6273c2fb87db0bda1e544f487651edd079eab181e7093a11bc50783830b56269224ec1970042))) (q (ReplayFast.packedGroup 6 0x2e4c19dc5ab15790c3e1e3834e835f19b41a181b526ad02a6a7f80a90f3105c6aae85850efa0cecad09371075e1b2436686c50d4a06bc1c185db0bb205c41aa95492ae60c3c1ce809d0af51be61b481d10bba1b241b14699873e57721e3c0fb0e01092e9b8846b0f6e0f1a054d2f90d8a49eca7f83bb02aa1f6c383870d100e0dc412580a91029129e1b486cd0d32129c37c43a1909a24a41d0481d8d9202c240dc17b0cda1c04080949e902b525c1a74813840e44ea408c2450f8520360ef80950459114e04b8104861f1f54187830d0cf61984aa44163848a0d5c0b1845301d603d23dac3c3052a1ed2405c1b3046d202614a8ad0900b167457340bb817607123fbc5a915911f8e3f38b408fb32ac42d28b128fa716a456647c98b562b32365c6cb2c091f0e1d893408f831b2caed47bf847e06523dec33d03aa0274b1e4453876209f4ac481df01e90ab61d88845123e59442298357048a077c07a82ad02c51eee1bc8377179d0f661ec80f307a91dae3b587b98302558c5f347b78c8255220f6c1ed0a7d156ea258b830ab62dea2d0c3bf0b41182e11f912883cb087c0f240d78762035a0a8c3b102a1078630581e080830104715400d888a003205bc1f1016d1ed61ca8b5a8f5f0da40e847a9957a57ac3d2c5a517111e8e5d085ab157d1e762ce8ba0834f029425486c5034d1e6e063873a855b0ab405d476b8daa1dac3cac5bb0f011e3e1478ae28f13041406381888f0355640c4477f851e1db23bac59f15651db61438b188ed705e42cd859f15791da62d48ab28ecf2cac1438b108ec30a3c5e040c3851e2b1a05ec3bb018602f407985688ac713742b1475fab9e1d1405841c58356181202ac1c500aa014430245958b2a125a28fc1430f1e147a0dcc04b037107fe8cc9216837301240ff81b88eb745b40f8913a847b18c411e4759842a07ec8b847418d8a1d023aac6c501611d4e377920a8e8f19c405847438c66102a3a0c3af05b51c662d28ba687cb1f6c1f240e186ca044c07045418e321b5a274c4e90e8107b60f68540855b04fc15647418f120bea396c2350e5a08b22b0c2310ac24a4a39fcba70b4a2b1a21dd16903f63fda12dc44708763f4a0d3c1a704b5185e239804d08f506ee30b81ba8c3b090caf1461787ea185c30e472f8e9e142a1efc4e30a7e02049d5425b8ad61dec3e686790ad6138c2d9877b07be096c92c853e8e5b185434046e1a40a1b84905472982ae543a392c47b08ea184c1fe419f8fb608fc0cf4723873258da38fc6310c1e08f238cc24304bd14de29b831d169d14de18e85368e1f051409f802e8a6f2d741938b38863b0c7429b46e9890203d223cd62f2a7e11e216bc7cd05ae1f52361d57d06621b0c8d746d58b3a166c5c946c1815e165a35cd1811f9e109c8c746b7ab1e510a285c3ef0a151a9e2cc859b171113ae01284eb2a31022e1b9808a8d472f242ad8bac8d432e7c2ad8b968327064c881469982ea4132096c01f002604b2347c4a70e011a3626683e90ae611d2345cbb3064e2d12087c10f04f119ce0b096c88cd70ddc1b98bdc805b1cbc0164027804e2362333c4cd0af212ca32dc0d12a8919462e38ffc8c9f171c8e6432187d215dc190464d81a2544a306c0d104b917e62cf8bf48bef18dc37f414d8cf64e640ea833d110e1f92087c10f00fe05322fac2a7066a35a22f8c379065b5484920832c8abb09842ae45eb8cde1c0226dc0dd0fc9009e26d859f004d176e3e7866d05f602c22ecc1a70f9e19b4b1680b0855f1df4aae8585055e4dc436486c50e7a02c2157c2af195d0cce19995ec8a8713a4a8143698d8a0da228fd47b09c616dc1a7851f0a85172e1c6928a8b7323fc25545698b6a04340bb43418d920d022aec5b309c60eec086947b02ee564428fc5490ad253ea26dc4db0b72265a26dc59d004f009c4c144a98d920292224c8070a12450a013c187004e257a1e6c47f01610f2eae18680804f136c4b2817f127625c42e585eb004e0f2c4c584d30bb2155c2ae85f08797009c2a585eb09522674112c4d50965009e2f585d909b61694013898b06ee0e641e58003115e20742d5822487970f2c1e68651096e1122013c4d50bb626741c0851f12fa009c4bb451f879a252c97980d91096212440d88bf0956147c354875d0d39176e1cc85d90bb617c2280c5ad0a0117c64be83a912ed0896196829507860c5c193828f132e25644a2895312960e3c11245d9932217644b584d50bea152c25985f1133917d62ec896b09aa0f340bf893b0be2267410684b312b215bc2e7897c8a434b9429045f192e2060c49a817f127617c44c585d912d613540b7894b0be616ac4cb45f38e7a1f9437e8731026117c626d896512e212a625b84a88bdb014c92845eb8bb225aa254c3cd0951179620a929f0bba004c1fc45db8aae176a2f1c3f707ea004c98045db879a1d8cafc95368b8b48f405844db89b617142d285ca8b8b17142e485870bb225aca4889768bb316a42e544a9aa721abc25445cf82721484461884f283117363b387148b97060c49a45898b122304b6245c58ae625dc2e285a3132d17162d285b9aab224d211ec2ef0479168646d8172804315bc010458f81e6097a2c4c7630a3d0c8633c84cf08f90c76190831d167514de5a5831916e1127624e93948a2f146c28b90c689f703b413e448ba18e) (q (ReplayFast.packedGroup 6 0x2a43db910b0eda031c39d82c30fae0a3c5e185a3174d1f5e063873b1a710b0e1c4876b0c42031c161478f8f1e2b5a3dec6c50ebd1ede590928101851d3e14a8b048a23167c55c42c7a572138c3a783ef29a20b1c28845eb899e17aa3d7c55516e11dfea95877e815302a43c6c59f02fa1e32386d52b0e191e360bc8ab88eff4f245f545938b2657d2054c77f01522c822aec3f107de1572347d4ff09ae0da43f283950e0e1a3c3ab4787851e2d223c0c6d70c7e14fa3bfc77f015205e455a477f81521dfc143954f160d1dfe2d58b4c8ecb032cb5596dc8e6305e43ba40a982f202a43ba40c38b3a2cd2054c0c301521daa2a0c28f176102a605487310eca032c1c394ff25f218f42a0476581521dfa3b0c1ad2db902a6398879f01521cde2cf81790b3a2b2a0d7c179157d030e39880c327321d849cc80a8818706bc39b85ab01851d365638749852a2ac20d7c1af02f2206c39ec59f159106be42595b102f653fc0d7886e818705e406147318e62167c0bc873d0b362af239ec28f158e0e1c26b952f0486231436e86350e011cde1478bc28e6305e42cf88608df31be45e2470da7922e72161d5a505851be614a8b1e8d97135caf3446f89ae032c23746c98f1a1e1c1e646bb89ae4db235ac6b50d76009a1e6c49f09360fbc1e645f784b617da363c355129d096e363825b0b411b1e21a844108863f5a03cc079257e3a5a217cfef2d1e10bc7f045f7ad823fb22f9c05707f117567fd9215040645aa27dc0151065112604d8097005d0b4616884fb2dba06b426b9143071e54bc12080cb24c2201c224812d295e03bc3cc42d185a2062227dc5cb031113761af824305b5051631e80b0827f04fc4218cf1051631f209fccdb1a7a0a3462141278026049a07cd54f250203e2054c6f907164be41a086c9015102ee0a2813f0175129e3d78d3e86d31f9439887e906a61cf41b481612bca02c21cac3690fd2136c1a986c90bee1ff2176c7e50dfa1d2439b813081f3558c58b8b4716da1e04aac80f90e9a2b14176881517750bb65ac82a1072a0dec2d28ba505da2efcb2787650e1a222c17980ed076e591444042ed86d253fc97c863d09b503e6ab18b6d01f22c5a11bc4d70be503e607c829115f506de1488287185503e63a6823701f206dc5b640f983aa0cf433d87bd2bce08d444380f90fae57ac176857a836f55645eb823703aa21dc0db878109f60abe354943c836f556411b81d50e9a129c5fb878101da13ec36591290d8e0d5c2d281b71afd08de3a6823710ee579c26b8020846f1d34157833d0cf6579c26e8103046e08d499d92970baa34ac655828719bd0abe1578b47165e1edc5dd47af82de34d2157c74d177e0abc3d783692ab20624a7f966d02ea19c4187480da676127a3d7c3692ab20624a7f81750ce21c0418781032a691ace19e880c8d631ac43598cf28f33027426881048d631ac4674474d8f32558c5b646d18e9a58021b1d41f0fca136c3a486d106c519ce24f849b07e21204017430bac3e507c0e8874b0da20c2a285c7490a15179e1dc873d0bce1fa41aa867303460a6c05846738e624b6a2f3c5e70da219ca18ac37104e60c521c8d40f062901561c8955b00a90d061a087ae908f0c9c6f44843852e0a3c6154819955a04e455b476f8ede2d723fbc76516ad1db63fb876d16dd1fde1478852878f2d4c3b78b98804300840c383c68f932ccc3b18b2c863f1f2418f92aa8f932bbc1928b3881e303c412e47a983061f221d0c3a1283113662d58aac80430f1c01084d90f511f4e33687008f53060c55e954f0b562e4a3d2c84316e91616aa78b73030616123b4c31f16b913661e384d90041197655985d982de2afa26cc1832a9e17621c1c17526590cee2d28baa80430f1c1c180210ed10ca626c892480430084194833a8b5316b42b785c88653008419481830f510ca6194833b86762e4a194cb6507022e545c884df03062af41948b8b07521e92194c5d325022cfa010c84f0042060c423414d86521052010c1830bb2060c3e9817f0cba008443985a9158635d455b814d103119763e9865d0fed21ce2d48aac8cbb4a0432e481985222aba32ec37509be16a455a964f0ba60c9c4478ac3287a20642d683a90d52172456086ff0a961c8432e47d387021f4a437c28710dd1da61e3876916ca2c3c1438b2890df0a2c5744861850e2ac23b4c1830ed1212e1438b1a8ed31da44258287108d217658e8287166920c656b882795a20a1c56943c7878e209c5c648158b4a57ac5d243c7971a0f1c40a87808f6f2db4b2795ad11151c361438b2e87071c345c687b703020e0caa7870d16da1e665dc8295162d1c360c388310f321c345c748578b4a57ac5d34855ac9e0a445a485f515f9214e1448b0a8f331e645b2884f8306212e2d48ab890930c6455b479983061e6414a88478b522ac2421cb2502de2d9a016c765005902be1fc8015002602ba2d0d1bd23fa10f47f74329841618fc94b827c82e705cc2d0936906522dc2419c01301dd20c6aa78382904f16a40c08ac4904b0a5458e481582f21ede2d48ac48f330a54587433b83060cea386c5a90b4f060c563419f82a60e340cf43838706169c0c18bbc8b4f0e0c2d3818317190e0e2ec83828d4b2f2c6ba8b5e8bb716ac57345d98b4e16a456545858b562ae21e3c5a717790e762d58bca8707) (ReplayFast.packedGroup 6 0x1dac2ad881a8a9b1aec0bc80850daa206c3b584d70a2a16ecaf592f102561f9438095e70af6153486087c721521c5c8ce46d5aa9e206a35dc1790a221aec2cf8acc8d77174c39e46218c422c2a353c59d16991a862ce8bca8d33169455f469596921a3e14a8b068a8315045964621962a2c7c2e98b1a8b9b0e644234595adba15f42aa40238aa2008a185c5710615156e940868e84b7152c12d455588de1aea05dc2b5017513ae0ab84ea8a8f40ec8984405880a09543954405880a44d218ad1cb214e13f490e4125896a0492179c08b0632222c18a801a85070c6439341dd87724b5c141875d038e0bca0cec19d03b91516321945c878309448c8438b831a1a5219ac5550b990cce36686fc862b4a5c2a2430bab9e1deca3b959303450bfe03193271c250b2eb518686853705644084085810a0ad405d87130d3109b65d987f7176d06d656b8297159d02160428595010a1a9a0d5c2911601062e0c6947482b70fec075c6130e0103362d58ac8810b16ec04286a10e7602143f382ca810b205404282b50176033407583a2819b558c066414d8d9a2312075c0ab053603ac0d54085829a02142ce8bc3163a0a545b94085856a02ec17f8084829b0214ad382b501761a84042910b07161c0a066c6a12215021604286d50d4203343ca40e395ae202457140d787320e7c5a740cd810a1ee205fc6f3030902ce3a99204810b021432487e71035021615a80bb01561a842dd8085066606240ad81530712033406486210356077c07582a7090a16ec229827d0b06156c001904120ee45b405180bf01ae1a2490d862726b607f40a68da110be151c4168103016600cc7fe40d783be03ac13e80d7066a025431e872c817f0ec49ee80ab25ea1c3c3698791062902160718ba30b761a840a582b5017602ac05f8189071218840d580eb0192114c3bf80eb0109038e15a80bb015616ec35080bf03120e2431081ab0192038c1dc966b06161b3c16d82b5017603ac24285bb08a6160c2ad826d03ae06d40c5426d8ab616ec2c1834b0d12467490d821304d9038e15a80bb015616ec35080bf03120e2431081ab01d6032407184530ab5038e15a80bb015616ec35080bf03120e2431081ab01d603240ad84850f0207bc04a81d70f3209f42c1926d24d6038c82090771ffa45b491380a3006618c409b83c101651e0615a80bb015616ec35080bf03120e2431081ab01d603243bfc34b0b76114c2c18689233a486c109877e88a71344229437f8b562f0a073d131040e3fda05fc18117de0dfc3f440ab848a039c24080bf015502160a680848eff166457b4463a47a1b4a06dc0db08c50b7615387c300020b72042c09503ae02123b7c29705262c2a3adc3e909a211ca3accbb116d60a5458a474ba402437428c91e68e83135c3804739885a47a2397c7c505c11c363ac95c883171d6c89d9077243e410412a818a898303b41db95f1028204f42b480c109811b4604c880a86af0d941ab961c8d6f5a8ca7845538b3e2b0a2a6c54d0aa62dea351cb610ede2f22350c1790d334a0440d45f990263ff22dec04b29d9166e2cf8ac68b2b1f9c36a455d81463042087c365021d0f96271815507ca11fc2ae429b89ae0e2c3f5874b0e7204c414d827d0df618ec07f457d870e032c9304547a0ee47b4251920089830914a204449ad062b220e2c13915dd02ee0e280bb27320b2e0c0881a817707142a381c5017602a426081c5017602a416584dd283204e442288cf089216742de8699178d13762ce8b5e898314543f38ba30302052c2dd857d21c2167c40c4449aa5a0b0a0e2c0a90f6e11240e285bb09821f9c2ce8189050e1e6c58e44c1a7322052161c59d178d071605d82c3038a167426087e7038b16743fe85150b76167c2cd8599158207145c444c18b3e1b543248aca889308042cc87e716d10e8e1c4862086d72b5ca0c8b4e858f2e9c14a8b12840316745b941ed852a2c220b5cbb50b562b0a05dc0bb02d607b4ab185f883db060405d416b8f6e02ec0f6876b030205ac26b82012ac6167441942018ed6558c1bf87db075e16cc97395d709ba1d04380861317de1654163416b8f6e08042ce818102d603641b5859f17d90dae3f387cc82d71dac1d1816b109a24a41b588330ed64e6422486d10e1a52ea224c6a102de1a8a1b5c3a302d621344948845119e212c2df859f0f9a1dfc3688be509822fea100c76b03021124065836b0b3a1dac2d995630746210c27186b70402152c208884a8403138c2d9872f04c21e04100484b82d6211446785bf0b3e2fe425c8bec9087558c5f744498b3a558c2cf8bf905122f62208c0d9174107b605d80a903d90b2e0c082ca83db558c40241d1a51207b205dc76b01764a042fc86490b3a16646be41c587161fac26b8621019215f408d849b2b02120423f8449038a0744208866308f513761c3952f0196527c26e4833974205bc5e540bb81520b0c05d88150c92206e2ce859f159520562ce87fd8b322eaa3e6c59f0b322fc40b78be8817716ec3f380bb0b3e164e2cc8ac0881f0d7c1a9952e877b573c3bd84a9014a1b143af80b10cda1f321a0c6c50fa602c2165c59d0b3e2f3a05dc15307161fac1a084d707a20b440648621295e551424d82cb0b1a120423f8593038a07441de840f0f2202ec2a445f98b3a17e23ebc59d17851cee32481888587))))) (q (q (q (ReplayFast.packedGroup 6 0x59a02ac08500a902a6058866d0df501562cf80a900aa2ad2054c59f029e558c2cf810b018602a43b5823707aa01543a640c3818601542dd81890822167c071410b80aa1442071c0e300aa2ae4054876b07aa01545588ac31592157c55d829502162b1a071c0a90ed60f5402a8449046e2b1c55c80550e91030e2cf80c3033a038c0a7876b01520f5402a8ab703362ab45588ab908220dec1968849287a2b0c55f8ac90d5e04942cc8237174d06762cf819d01c6030c3b580a907aa015455b8ab106f6067c55c83ab0b321fc456093b91591067e02a8d75158604942c940c38b3e030a0cdc0550335030e061819d80aa206a061c0e300aa166456080c315860674092c0550ed62afc05483d515620a54563823702162b240928aba81870154054876b07aa2ac40618411158e2ab40cf8ab92ad60a4a0cfc05501862b1c054876b07aa1d220ced5631571066e0be8aac81c7167c071414f8b3a015456540e380aa06ba06fc5a5175902ee92f83e680ab556402a859d02f22b9a02ac19f2ab2015405d80850ed6032406f80a903ba066c26b81c90642053c2ce8b4d176a2c745c2856b174212d40ce82f301c5066e0cf9559033602a20eed5591029038e580822f16bd015602a80c30152038c0cdc7130b3a0772071c20100ab030c208876b030202a41ea80e3010a02a43b583d500aa032430280c30176060405580df1aea066c07a824b0d2a1dac06480bb01520f540cd80df0302030c04280551aea02ac30280f504960dcc1388b5b0d66077c57e8325003509c63b580a907aa0a540548b090d660a5c142424b96de2c2c5a786b30679066e3b580a907aa030c0c08599058e2da205dc0bb0d42060405d8b7501521dac06f823707aa1be206fd559010a1a9c0bc82c30302037c0cd80a9102a08041b9964f065a16744458ae7176a0ab45af4201830208020cdc2c30b3a174c5b940df81761a82054c0df0e6202a40be80de82930cec56540a98b3a037c054824b03361444138859f06e62b2c55f95eb0d7e052456442718b3e066c2c9424b8b3a02ec5e580df02fa2dd4143954f163d066e0bc80df83362b4c0cd824b100a037c2cf8aac81bf1dac0c080df0f1d092e56e824b0b462b9a125cadd2ab21694556419b8b3a066c59a95590ee9066e2ce859f0496066c2ec424b833606be05d8acc833702ecaac883281bf03241e886052a2609c205dc085017503763be80de8177167405d80dd169902ee14180850175058e11f83b901da09e41a7830929fd02ee06e846b01ba2d240b1876b01760f5406e868e82c7058c06e8b3a817702ec06e87b70f0e03740b180bb167503760d7819b01ba092c35e80c3050605aa125c29f01ba1dac2f3824a853f06bc208829f01ba1af42a0429f82c606bc06e84110d7a2daa125c19b103506be2c4819b81ba066c3b581af029a0da415a81ab0b3a217211cc38d24c106be2ce819b035e55640eec825178506be0cd954f17860a3c3898b34833f16740b1955916e5066e2ce80dd033e55e40cd419f82c6556469c419b82c62dca06ec0dd03ba1cf206ec19b033e08e4125876b02f2101414f8891111206bc2a585530b6e05543ed84e32572142c23f848104c20f94a3d94112dce18fc06e41af8ed605e42ad85bf0b3612e42cf81ae853f05e4202832706e61dac2ad808b2c6e0e5c14f82950f6a147c5d8429f853e147c58483d516450a7e5ab8b1507b22cb2125c78d033d08e60cf819b056a058c3b5855b02f21cfc11c824b052a1f62125c55b071e032c4039261299e560c36b947b0e0e1d5c30c825c84732da42d28ab883bb55640cd419f82c61e540cdc59d03ba058c5b98bc706e60c9c11c8b350ed6092c573881b0e46067c3df9597111a0a7c0cd82be84971dac055823f077210440768bb5069e0ecc2b480cf2bfd08e639b82d083bb167440d817902c62dcc5e38373163a2b9c1cc87230b9a223444880d511120b4459a824b176a16cc97a8b5f0542203c11c81dd0d9a0a545e1424b8186092ca9642d182c60b445b9458982c6442a149c293155d11ae04286a684971f5c25c879c81bf0ed49b8824b08d65394362867b29a6037a2bdc4cf09350c4631d83108aef19c4380454d81ee0042284c3552d5d0d061a086fc872b135c1ca43218cf2135c064832107d215dc97b875b00ee1ba4a7144dd8ef25792208c17910361016ab1851101861dac2cf8ac7051e0a545598ab107ab032c1ea433d85262bc2141c76b2ac6156c3ca40c38186058e0c095631035030e04280c302c61a9c3b580c9010a0f44aba86050a1216645a14163810a030c2cf8ab48187030c0b1836904021dac04280c302c606ac0a6854d09ae0dcc2bd80c9104e0a0c0cb95452ab906ae26b95e708dd058e0b181ab04010cd6924859485831e9456b41ab82c6030c2a6857b0b3a1dac16081c9010a2b9c58e86a5035608be0e4867b03aa0cf4117933b07a10b062ce8ae710662cd20b1c54d0f29030e2a68795040215341608795080a030c2ce86cd0ed6206c0648373178e2b9c19a85cd09ba035440a81630c5910162a687950b3a0b461b98bc715ce10442e642c18a9a0b445b88b750f5e2b5c3b182c1248e16242518b6685a30b4435085d305850b462a680850a2a1dac2dd82d10c4215ec06483d12aea015430292c90a122e8c202457b8b7606242a6c1790a9a) (ReplayFast.packedGroup 6 0x5fc03341cb84e60c0403f82c506e24e1494881470fb60ee401285b3078a06241d181cb048e13aa1e2c5b30b910dc62d98301075e0cfca51823729cd09ce162842f0b660c041d794a30fb601fc1e295670ffe174413986cf2cce59c41308371270a36a2217c2c506020d1c35e85b300fe051c088957103a10b16a2b9125085e4b4424e847b05891276968830100fe087c0a595fb02fe0154224c6fb071d10be9688301083e0d3c10f849c87e7135c01043d98afa00821dbd4e506810e461158688869f0fcc224842f0a223f8a141d2350dca0a0a192c6cd032723140104123832607c409142f1830e0b9607c81818ad2061c0c0838c83d30ec41c84163891220e4a3384a6827b0b9437086e30dce48a2076c6650e8d02d68bd9183084e3f2202ac05502fa06c202ac163098e02d402a817d0dbe0edc07681e9047e1314320813d0c160f62154c3b3064a0cea09ec13d0196008209ec25d0552134408240b581da04f40b182f1016a131a178c13d0732058c2ae83b301da0d3c09983b705e2071c263823f0989058e14a855c827b15740b1813c89a31344010455d82fa101229ecb63164e0a3c5c0451f978a2cc45ce816f15c5145e348849a8a2311242158ff889833fdc2518f82896b44c48b287f51f7111261f9842f088210a47f2442f888a110c39c430d82ea0c321f9c42f2d1e111c21891de87b30e3c202829706750e4e22d94d885c70b8c153834a867b0c7c9b58b3a8663145c8c641d3867a1b0c19881d28497092c95943519bca595c23d433d8d860cf421c84211fc90cf67eb842d23650c3e8d4942d0d390b96918922b0dda483a168c27f004109e65638183071d06c62028165851e12ea087c69f098d03a60748297080902f607c837c816b0d3c1dd87db02aa08fc92a95ff24ba02f4087405582fa001616286df016a015436c829f05a204fca2180cb0dbe0b14918905b2dba1bbc0d8922b25a6089c8ba91a702ee0014334923901620bacb2c8398816b09941db80ed067a08fc13c92970042093416281650dbe121406596dd04364b4c172907923e241148008069014600cc18780b4867b04f420242d38dbe0b4a14fc29f06790b4636f84e105a2483a19ec4c3051e0d4214fc289052a0a7a187d0f710550b9637791f50dde10cc80342d38a3e138490582d1896e12f425a42c582fe0dca141c6f1241909fe26a85c884e31f9c5a4424980ba018c837424586d21c7419e41a389760364264417781f20084202837b06fa0c9c1d9816d0c9203920b6c56b0719050614384ba827b0a5426340e985fe0c8414a82d080cf05f403385150a2253fc074834b027a05b429e8531252a41ac8c7919d22ae18cc0a08fcf020603f48c9903304d2128c214855c828318cc2188a25115a219c487413d877657c4076813e81d3019ca7f92f9077603a4af880ed01e603ec720869109360082074c02102ee4a64033817d29fe04f40b6814101d24be41dd8155018218f43cc872d068e39042ef86930d020e4c2b0417780ce05f4a7f85310a7a04f40b6814101d21e1497c81a3004203043cc84c107e60b9414183d9052a09c2074c0f900ce05f4a7f8511077616d407b80fd013205dc08680e90982091428f827927fe4692074d4ff25f20084a2082491c81019e1dd85b500ce05dc0a0813d01f200841be80c109ae19cc072c5a30891019e0be86bd0a220eec2da80ed01ee03a4ae194ff0f0a039497c86c504c2019c337861304fe4d9435c41b3893e0082074c16d061d0396076929902da05f407b80e501d20d1c1a5859b04620b1416981b32aca00ba2cdc17d069619c413086c525f10b1e2c88841191909fe1ec827f05160b1a1e8d0f903f63ea21aac355280908e61eb859307a20e3c11c84bb0ad60e340c0828f080908e607c837d047210140c0859884730f441c7802102ca0efc0c480c9052a08e426343d1804203e41be83d10b3316ac1c6459381f213242c4c1790ad20e322b5c0f90ad316ac1be455f8196135c24f455b88d201341fd45538872154a02ac0550d6104fe02a813e836f01540db40f980aa03e22a9c055106d150602a95048a3f015465a451180aa548a285c0552b51132e02a8dde8993015457044c780aa2c5a261c055191d12ee02a8b2e8973015426144b580aa357a253c055099511ae02a84c8889301545d2441180aa34ea202c05516d90f9602a8d3087b3015469543b380aa2d1a1d5c055175d0e6602a8b58872f01545df438f80aa2ee21c6c05515890df602a8bbc86f701545dd437380aa2dfa1b4c05519910d4602a8ca6867b0154663433b80aa2bea196c05518550c8602a8c1e8613015460042ff80aa310a17dc05517c10bce02a8c8085a3015463e42c780aa3132161c055098d0afe02a8d72855b015469a42a180aa31a214fc05519b50a4e02a8b9a850b0154607428380aa355a13fc05519bd09c602a8caa84b711ec23b824b8ae6535211bc78b2b4508be098818d04fd08063ee87df0161008602a802083ff0154333802083bf0ee4a7e41dd8c2a32820d7c4bb04a2095480e400d80721804006419fab7a586a0cec7e5277e17b4aa2419b833607fc8cc919f0f5648b20cdc71111a6466490c87b12341053e24a94de824b17dc12d81250b4210e48e44125888a5aca085c05519b6129c60440e38eee0bea061c42705fd02161be82a106a2)) (q (ReplayFast.packedGroup 6 0x84aa7837d039216620bdc021081e00840bd838f051a0cec19781b0851b00840bd838f051a12ea0bdc55f2dba137426b86cb076e54fa02ac0df02fe00841dd8055071e05ec26e84d70bc20d0206fc39701be109458f40df872e037c0c18acc81bf0e741cb802108522cdc26a8183159a109c5e282ed01bd109e213829516e910a6213828716e9109e0c38396884b553c3d48bca8847202456b4285a87a0a12210c6f103790fae31584a10dd60faa0e8c1d1093d101e7ef82731fd5029e0538406883f3fa411b8ff487070e0c36286528813224c74244078922120a200c089267a01aa1f5c3eb069d0ff62d692b887bb5b641ee43eba6560e7a1dec4cf00410cd6a2a83c4866301ac177941c86034cac1de416782be44520a4c01307f504e6180813903ca14840b340cd891603348c2851d2335033628c8330811716ac066808b0306061c2c28abf004205bc559833524922b1c14b8aae819b060c2d58ab50042032c8a5865c8117060c0a485ab0306022c0c38ab8811735d40c18ac30b5a00842f8808b019a222c992891f158e552c55f41498b562ada066d54f030603345e385750291033601084d5030603341f585790ec90fae56485a5175103360c18575019909b6351826c87c7418424b43d985560b7cb5a9502821f043c1c7430b86160eaa0a2c7070289023620f808c87ab107c32a43c5883e19621dec41f09710ed620f84a6873f107c2354373883e0f8a1b8c41f08110d3e20f840680cf10f4033433d887e019a191c4b700cd0c862578066863f10e40334319886e019a186c44300cd0c2e2ab80668603153c03342fb8866019a17bc43100cd0b66216806685a710ac033429f8852019a14cc42700cd0a06212806684e7108c03342378842019a10fc44700cd07ae222806683cf110403341dd876a0c32042c39f0109058e21b8162837b00e42a941bb820615320dbc63b03b906ae309855a834f16cc11b40c38072030a09fc31f067a2bc2093c01f024d029614c80a4825310d403340a5aae212ec09480a5027e0e3c0d58020827f0a3c09f412983ce101408fc141098d02962d981e72b9e0a6408f8343025212a4ab681a7077a029414087cb0ae21b141a9835f016206dc0b2c165080906dea9781ba82cb06dc261828b064104a608f829902ca04a41c78295098e51b4010412983ce0a640944165853204fe0f384048253087c1c7411faae20a6408f838f03ce06c208fc11f014a0a0414f9598823f0a6408f8571077a079c185840502ca0e3a012c4fb004a04a208fc2992b9e16cc0f3877b0fb6029414086bd06ba0d4c1b0827303d604fc31a80b10d224ae437a84e1037a0624080811f2ca904fe052877b2ae24bd414c81e70f9e0b6414f8565027d09ceb5194d283d70bdc140835306ba55c405292f500ce0a64ae781e70ef60b4c3e794af053e09cc0f5850a853f12a43de41eb871e07ac14f42d380ce03e43e2863512425a8c05886910d8a0e3c3429137092e0b4a17bc28106a60d740528067053203e43bd83bd0faa1f441c786352d4652bc3af868503d648f41694299804216cc2b7827e849b460c375918a835f093440681ae837f09443048269053221b443588ef0db606fa12ec25d107a126a0fbc76d0e9d020e323808303ed0b1604c8095005d0aa6ac1929c84a711a412940b5816a019a012c025003e03ba092c12508fa019a139d193230210dc8d14263897a019a129c2290d1108be00092b32986123c95c421f80aa06220f5c1ad24750796200806683a7074c81082512069074e12794a083a307ac12e41cbad0e072c3b48b7083970cac1918b4e816b02d4abd8fc5085a45e20e3c7450e6a08ba0cfc2a908090676202839906320eca0bec47b069e019a0bcc0f901ca0df20b4c17f01f216220aac47703a6019e0338b63030e0dca033c06702d101fe36286fc80cf019c0bc8287164d019e0aa829506e601fc033415586e6060c0aa8179aa9e2c3203fc3811701019e5c3802100ce01fc0bc86df077e16ac5c2853d07aa2c320bcc29500fd019e033837280ff2e040b4817900fe2e0c5be92810ba62cf20bccb8106e6137c1d48183157616945bd416986e6060c0aad6cb1709051e242802080ff1f8405e814702aa19e403f95eb0b9206740104155828e1f143f241478e0201fe3f080bd09a60082033c1831575001600292d102fa019c23e807f0396080203fd2d1000a019c23d82c50a72172403f41118de648a203fc30125a20014033847b02220b1429a853908fa05f401093f3060201fc44f92d10f321744086411182aa4e147044067800a4b441b89297028e15ac0bf830100fe019c16281c7026604443ae8169180e067c68c4169862e0bdc43c884d15b20e7c0b44147860201fc1628179022214ec0a3417982fe05e417d417d800a0b14968830100fe584c3238645069e04442da81478b920dca088c147022214fc2d68372800b0b14968830100fe087c0f295fb29ce001427b85ad0b6a4e140be9394821b1bec086417d8f82043609e838e800b0c0403f821f2bf6019c9688111028e0014180807f0222051c16284e3043e539c2ee81e504c64b4430b8253021a02ac1fe400582fa05fc002844880cf0b1418080670b6601fc94c81d10222051a0e5c3eb0041019e162830104e601fc2d98237113e0d0c03381ca86e34a5c1a7406787b2) (q (ReplayFast.packedGroup 6 0x1c7d38fe91fce01144388859256202ec7f184f5070902ee1158615000e3e9c0f78fe710e22164958804500c2171c027c6770cea17ec0274007844208ac30a86770cea17ec0f78273000e08747dd8fa11f7e01144388859256202ec027c58309e20e12003c89710a20784030822b0c2a19dc33a85df0bf607bc0a38271008a3a3c43881a927ee0f9c0038ffb056a3dcc278812d1b1a013c053857f0b0600bc2e0872884e308ac7d8421d83de01bc36d9373275e09940f9c22b0ce2504c80541e1844208ac30a86110ce219dc0f781f30086078415f8fe91f824014209934510a21b6c9b993af04ca504c80441f39f163e1c7c28f8f00de011420988510db64dcc9d7826528263e420f0c1e109fa08ac30a8fa71fce0af4128814703e5078627e8043044208ac30a86710bf607bc0a383e7112e228436d88171da23e840379373275e0994a098fac8177171c030408980de1d0a030c2210456098c30a86130ce219dc0f79131053a018405d841310a21b6c1ce81ef0cee19c430982630456088430a913104e202240308611051a0a7405d841310a21b6c10e885925620a6484f814703c108767e9915b235e08749b9833f2381018613880890c2a098c89882210456184c30886770cea17ec0f7938700c246fc7e9915b2386426c8688251021208f402091c509e214b42bf406184e20ffc044854b0c2a098c89886110cee17740f78061241209e41d790a280c3098c1108271270e106403086150456184c14e913103de1076a49841280c3018402f90c2883309c4044861504c608ac898861103de3fd47c683af1f3109c611586130cee09c21ddc41309ea21649588385828e0f9a1bac37523763f4c17b91ae86eb0dd4033829923b90dd67f082731fd90226044802081770e148df408987761854131822b0c260a7489882210ce219dc0f7849f01764f3c04440bb890a17ec27880bb0832107442f821d06ea504c132937323c246bc93b8412883b49fc95783e7082646fa05dc5fb1fa602ec1ce408984420eec1158f95011110668ad829922bd0dd61ba91c0873b3f4c7f08fb9073a103e9b9833f84ca504a044c6130cee0eec30a826304560a7489882210ce217ec0f78765083204ac15a833f03521db442888590db64e5c0448fe126e63ee21ddd3870c2a098c1158613053a44c411086770cea17740f78021090a127cb63929d23520eec2fd858309e2103c128920a881f4c3442c92b107ce3f4c8ad90d1047a47121ddc50102cd0ede2958414875f13f420e4349ad8e14ac8d48455044209f41a49308873b0e747f08fb9223a3fca1cec29906ea08748af4385a3c20a647f842bfa2560a647d742638ce2098c09c4289863e401a131c4ad0c26098c01084190b32185401096dd095a184c20c82630cee061c2d583230e922f7a131c2630cee0c8c0c380f9057d098e33b832304c6185430882890fca358cb6e829519810a2630887e516e500762ee8289003a4a72171c2e306990e0678e81eb1e690dfe8e38ff7067a48121bac299063e478a1b1d0d521b20b647cd43418f961cba197d20f201648ac16c96c723ed0cb6459942d1f2e4992195c32b046e0b647ef432b9fd60c7c8dc428d851a47947fa829923850c26a1688b310050bd699e81e285e7401c8fa829923a90bb617691cb043e473a176c33d00ce4852174c2e91fce3fec1398fd885d30ba48e582f723690ba6033829923d50a86ac19392853b44c4b0680451fa50a3614691b705b23f72146c31f083d0a262ef83ef09050a1e1bb8375156109e68ff91e12d7e436a138c271239a480418f8ffc84e309c48e3830d1fbd09c609480671fed08ee1a992c4841b5844966868706a6088c96241f786120a84179816f0659068ea888912832f03e42c4818881bb0cdc06e4181877a1c020bdd1c71fee0a648f341418e0e598a09cc14102722c640d18ae30302065c3f6817b16de0e3c010851f09aa060c2d48ac7178207dc4458845123e586caa881330eba140438c41f782f621545b74139aa9e04e20d1c18116b6068c5e0838f004213542d441a395c606040cb817b16de0e3c01685a6832f05ec5b780df0272553c58c82871662069cb3486cf2ab2136c39f418195c62ec40c080df00aa04e45e0819716b60ba417a8271174d065e010817b0272553c58c8b6f2ab22b1c143871906c62cc20c0cbb1071e06045e08183158e0dfc42b8ac683031fb4571817b16de174c3b18b490a3e35d45ad82790bea0a741958afc82f7061c1c7414182fe0e3a09ccbc30b5609e2088c6f1022102163b681f71649015606f8055010a029601080a50cce16bc26a84610ec9029601084d50272077c3ae8381041a0294259854b0282061c06b414d956e16945aa40d781ae2dac5a7871515ad05065ad8ae30e2a2ec206bc80901ae0a5458a8523161104e60a0814d041a061c09c819682e32c44595828716cd04e62d7802109aa11840c38667014a05c45b58b2516ce2da406c813882e3008426a84b30a9616bc2308667014a1d9c0b88b2d03ca173a0b8c0d9050e2c5409c8b12829b05040c38830828316bc01084d508c2199c3b2408580aa037c0bd84c7029a12ec11d84c9014a0eac07c837d02820ebc1c283b30526068c042839902e20a241c74141828210120a6c181080a131c010814d052a0e3a0c0c0210bce06020bdc0df02f6) (ReplayFast.packedGroup 6 0xefc0cb804f07e60efc017839702f205dc0648649039201e43648347035e131a03cc02f072e4134027c04f005e0e5c01085ab071a047c1f981790c9203240b494250c9a565c30680d10c3a597c32d905b06ca09042c0826306120474162810502fa01e46f6949d06c607742a0404f805e0e5c02780ab004200bc1cb85b302a61f6c1f9817909c6165c24080c90c9211fc08f85cb01a2157cb2f80f50a0a09841ef40ab8b660fcc0bc81a705fa1e1401080c90799013e1df8196805f0efc0bb87ed017a0de41cd83f302d2006c1e180d511162114a1383450509006e0b484c9003612ec0b78292803702f40cb837900321c4c2c9802f287a006c35481d50dfa013a017c0190e260ec40a9831702ee02ac0cf804f07120a9c0a881a50f860a6c0e381db06ae1adc017810d04ee0aca055d6752c760c1c6b440a98cda1984098818b015100662028197072e06541f9829302d2132401080c9093611fc133816f097607242638291067619ec00c80ab01920e8c0e78343023602540f94019817a03940ce8399072e05a426483b3022a0eac01080ab017a0de400d826703b2075c00c4195817a0de4149838f052e0a3c14a8397067612ec35784c7047e16640ca81ad033a50f213cd4cb07a903ae075969684e7004c85c4271873e52b42c54269a00e482c16c91f4846b1e0c76141f3846a1b440f9426781f210141be839901be17c41bd426386160dea122c2ad06420f92121c3f30e0108e614584ba845b0fccaf3422388de0082110d62f0e01034630680d108d907ce0eb802e83d30c041a741a58fbe0db41b7835b066e069416e41e197a616946384191826e0c443404129861a0a7c0948fd082f71bec0f486dc826f1a24003926e826b04d409b8f21043e36d209bc30d03ce36f209ac3811b7104be195817a8083435c28d91fa806f13348f38485008a3fac02080cb299a44bc01b8207025e22dc1da86f123e904be957841323e90106266804108ca55142e44041899a01048f34045899a11a423885c901fa161c9434041a3ea1bc425680410e0204e2020d1f5237210847f58607090a1bc4020912f008a02e2093c89b110a0ed2020c4ad22864d2a005c20727b6002c02040a7821e1a2400383b924de029c3fd41218eba1492087c3cb000e1a22081c2551ee104061218121291d008e17881010046168c5e341018b462dca011c5a300462d32074c07f0177207437e40b9876a519c1b940a78c6a504c3404061a6b607f432f405d806e081c046404f81d20e3a003c61504c6013c89880070c26184433886770bba07bc030822d2906482c8e3916923ce0174128806f10a228f436d840f241d0186131804f0c2619dc111929702f501760228e8f078251f41289208809f040c00386150c2619c433b86750bf607bc0539297009e138424280b905d201742c184f100c23f348c4829922fd018605d96df00c102ee8938fab05324462030d1b51fb2018c03040b9809e185433b867109c25b7405c80f90c2a184c05d836904a2448205dc671021d02e611c804f8b8e013a02ec61123e6474c14c9004809f19dc05392970c26017402740a7800e19c433b86750bba1cb2030c0370171017620382f700ce46e2027c6510c9e0a648f6400783c2013c1348006809f013c1109172800f07bc33b86110c2a08ac03080070176013cb63948b028e017428a85fb03e6029c90e90e7228e46a491a871f049e040482340a7817607bc2fd86770c2218541158007009e522c0a396c70a2a07842ee929d00ba07cc01c80a707ce225c45086db102e04dc3189235235244d47688c8b0352429c81f82b502be049a053c6750cee08ac03080070176013ca45805d09e2029c13390de814f02ec27e84f103de17ec33b86110c2a08ac003804f2916051cb6385150cea01840f085dd253a01740f980390c2604bc0539135211e44540c18582825f13c442886db026a01ac051923523520c540b3903e814f13c401c85dd253a007c28a85df0bf6322c0d482b50e361c8410e9235032246a42998f39062a40fc053812e843b18c419841f39f563e748028ffb008a46a491a86310e0a01ac177885f10c649fc95788b907ce06a4390877080bb019c803404f83c2018411586150bf607bc0278fb1028e0404128850f1ee9013e0f980bb00720174003938703c202ec03082210c2a07bc2e39103217a09a40278101112e40b4051813483e707cc05d822b0c2a18442fd81ef1f6240347fe8045077507ce05d86150cee019c89d805d83c201740f780fa83c302ec030800708aa19dc0f0806720ee19d433b8061000e07cc0f08221270e115430a85fb0b8e1604833906920a214b4128823d210107ce22a907a83c302ec030800708aa088411586150c2219c433b86750bba17ec0f78f791eee3dfc7c0804510e2214442c86db25624a740a3805b07ce4ebc27a81f306923df207dc037083902ee30991d50c2618541158061000e07bc22a8fdf224200dc2098859272e542c83640078cee184c30a8061000e02ec11581ef05e646e47ef9121006e104c42880fb0db6397483640bb84424572003c21d028e001c05d80390cee0a6403086150c2219c433a85fb03de1f942e384e1225e47e40f096dd04a2216412296c2843b001c33b829923e90786897887123e902ee33b80070532019c8f640078456185430885fb03de)))) (q (q (ReplayFast.packedGroup 6 0xd2c0cd8fb303c1003e00790b902f906360c68179033a05f40cbd42d032d06760c681792d8e06560ca92011ffa0b648f6415782ae139c9f9418d82f2029a03ec179031a01f495394fb032f1bec042418d82f206340cac195061a0bdc8f341959fd60a7c7fb418d9ffa0634042807d29f64a9c0bc86fa80f73c7410381fb2262458c03d8232831b47b416c81792401062e382821c830f061c042408f8c1e093c047418980ea51120c3c1890042061c06b80dc830f05e407e81292d8e061a0c4c17902ee00820c3c179024a03f40d94183a52e520c118417f8c6a00ba0bcc3f30109042e07c810b2855044e869823721b90386070965b0225023e244850e801f003c13992a6801f023c2f2800309c6035c09a8597003a0fe42f98013001d023e96a83f5011e0fdc2ee8eb502f905de24c8587011504a61ba812906ea05dc7ea82371fc505de1ba82d9063e46c2098c0b102620e2a0bacd772b3e302a007c00f026a0054360415982b221a20b6d15d03f63f7a022d67f280d0066022801882cb09fc00c416187ba00620a9c383003105462018018829b0ff400c40838106006208fc25d0031047628380188237112c00c4115881a0062088c24b0031043e1878018821b096c00c410b83be0062080c329003103e634e801881eb106c00c40e9a9fa0062015c02b0031039e20b801881cb5b3c00c40e39836006206ed3250031035e2d6801881a3159c00c40c78aea0062061c573003103062b78018817715b400c40b38af20062052c5af0031027e2d88018812f133400c408b8b920062042c13900470064011802109aa017608880b2806f170c00c40238032008426a86df011618d401b80cb0046145c3694023803200840118224806f006404586a900ba008c04281690042135436f81870896161c2d785ad01be108c04f844f08d25514079809707c61d6401b82a32b3e14642fc4097803218d436f8021089616bc36982470b5a1aa433f912920a609b4acf8759244e14648fd408b80320174011808500421354045827d089655a42d680970cfe07543cb826d0505025e00c802100ba022c042827d0c76025c0c380a4812f09f4065928f0f32114c1d8889e81170064011802104fe006404b80d5030e05a42d780df0116492c0da409780320174010809701ee006c06a8187004605a433f80bb018216bc06f808b2496488456e8ae50aa22b7a060c01900460b4205dc0190042008c05d40978032008c04280210c72025c05dc5ad04fd025ea2e945704f9017600c86df00ba18d43548187010a025c3f681690042135404f951f24d649b4369818d0d22126c06280cb01e65a842119129074e1fcc494884d014e1d641d081ed06d5029e1d4801880bb017400c8085030e1b7c04b81690115025e00c80df00aa16bc05d405d8032008c01084d504fe16b4b639221241e0a7c8fb4023803202140b4802109aa025c01181872ad2037c045920f06460172045c0190d5e017656d8b67052a2c44aa7808b1741008e00c856d08ca11642b9857908e2025c36f8021010a1354242956901be008c0db80a700ba1bac35686af238e479c07380c280bb475c8fb914d00c6585c99b805c8047006401084d50046029e80586eb1fed008e00c802109aa55a406f80230dd61ab435791c723ce10ec0614023803209f407980d505e255a406f816922ea492c0fd842315ba2b7c567954f047e4974011409780321b7c010816909aa18d404b88cd093e006401080cb010a1b7c26a863502d2025c466809f0d9e00bc0ef80190eba15b4178854b01ae05d433b80a58ede0a8a04bc0190c6a00842bc8575014a027c36996a10d225aa2042c0190dbe025c31a82f10042135436b8691010a126a04bc01901821b7c04b87ed0b5e015405340c18032008426a86df0306061c0bf809703fe16bc060854b08e215cc22c856d0d3a2004329814b0eba18dc1a9835f29821a0c06b80cb04b2497411381b7029a0c747ca958d049a0fac8d340c1803200841128096817b128431581e881770ee4087409f8c6a118a04bc01901be061c0bf8097051e0b0204bc01902fe061c5698b25052a2c14045954f1669021636f80210196021203fc5dd07f501e60c1801880e301dc843404f8b8e006200dc68d00330b94010816d00320e3c00d81c90361006e00c838f098e0b9400d402f8d12001c340401b852a101200cc01901e60b940b481890182013c03c802f07e613ec03f817900361dcc3cd873300e2139203fc04f00f205a403f823903ed01fe1728169009e042a00cc01901820b941f981690f1101c61108354803301e406080190445006e3e980e880330b9401783f3003600640bc807f0fa6058415580ba803703041c3802f054e0cdcacd801b02020304172825f018e065a00dc01b012e00bc33c804f00f251c4aaa802080370344060802f066e06e402780dd054e566c1c380c105ca01e401783f3013e01d40388077020254bc00d80bc81a303040178337037201e4068809f272a01d4a0d40d1805e0cdc33c823481830b94027807902c9013e17283f30666064c354804e817b01e41f982ff08220ab412281e51e0202f48c181f922bd02a61f980a90182550c07140bda3060814108821322623f841d691de81571ad444282c280f308b4017404f880a164c1cb83d30037006c1cb402f85e2101407c837d0042) (q (ReplayFast.packedGroup 6 0x30605281810cde054c060814b017604f2060c1810182045600c8020818306043378663018217bc0a283bd05b603d405281530cfa158c0e5834b064a547408280210dbe04520a2c0f5014a060433781530cfa158c0e5834b077a1bf433180c100f20c94a8e87db0dbe0d741a983610ff204f405d804308e2060c08287090b2e4b7408ac485019607042868115027f2be40e28ace822b432c85f90b3037e413a07ac0a5030219bc0a9867d0ac60d2c03c866301ea0c941de814501d253fc1ae835306be009427d8149027e0454a2e41498cfa010c2c79608828b0c940a2816909f505160c0866301821e142a283bd0dfa19bc2f78199028a029403c867d01ea0c9409f80432d2605a4012413f814a03d41de802b01ee1c9209ec02b0041031e3f487e5285e1422022c01705424a0402240c1877a1c0437e866f0ea902ce8fd921305b2403a054d1e723e20c648dc40558c46195c997806a802f013c00b87cb0166030406380a900aa04f49028ff7067a05248e3413d81e2052407740f1863e0c6480040ef9fbe07ac8e840a9802e02cc02787cb020e031c0bd80b8802f013c0b780b30042005c06096c72dde04ba02ac0c10725014e86e831921c9005e0108053002e013c0c380b3018e056c026810680a7005c0638053263e013c02a81390fda49ac09e4053802e013c0c380b3020d005e0b480b3018e5a840298013002e005449094c3068206ac3e2804f05e2041407780f1010a02a4af3813f298a06bc2868ae8830f030406380b30291044e08990d6830758741ec414f81ae02ec045411d823a3314a3c81068173053c05c411d998a04740a7c14f046e0c648f8411d998a02e68e380b92409041e0c1811d020e0b648004183a40a479c17d8ff6820f0b4c08e40678042019c083414fa38e05368dc82d323a1041e0838117804205e424f4107820e05e406180d12d8e065a083c0fd02f2030c0978067004103ae0bc80ea81ff05e409740b98502479a033c0670e820212033c3ef02f2031c06186890d0e18d437e40318062086c31d820c80af08441028fa48087015c016c085008600b405980c302f20bc403c812b02021c041a6817308ca1164033909522f6460c01a860700c6051c719837280cf04ac36f81bd212645e40318147006a1b7c1da88bd1052175a021c6df005a02cc061817905e201e409581010e020d340b984651f123f247e284870c0e010c05c402d818600b403c812a805b015c0598179004202141788741020211641a68173005a425a02bc46701fa0a94010402da00e47d400e80210036015c410881f104649fc41f888500ce041c07f96dd090a018c04280230cf20ed489890db2c2e081c8df8ae915fe11942a3816905e200ac8ff80c9159e2bc406f8519155e00b49fa4107a3ea008400e8057104622142428107014201e4aa780cb22860744082846506a2008c1da83db03f6459a083c01d01ff19f4042406780ce00740b480850cfa155405080cb03a2494c12080af9d2e0412050d4cd20c20a92033c05710462214410927f090a018c00e96dd05e201e404280230cde198c33e83b52262585c9ed8207237e48245748af115ee2abc2a38aeb022e16ac249813115da2c042f780fe80af018c01a85d7003900ce103858a803b00740198268807b00cc00e803d1fce3fc41698ffe807b00f40f582d923dd00f690182fb23c100ce027801d200e47d417b921e803b0074803803d00ce00ca01ec289241500ce027921e803b008400e8057007a4a5c8ea80a122de07ec94b916f1eba003c66291a921c648d4177806b10be218c9579377015e145406b852701a232349f994c32156410c89e8313006617ec2ee81a9253a0ad409640af801e46a491a929722de3314871806b10ca4e5c0a485050b2242aa050d1d50042007402b8f5d2d8e4a9c00996a1029a123c05340579e8e3bbc3098512807b00747ec8fff0c2618e401e8eb507f100f63098dc31eba5b1c95380d700260fec068814d091e022a00ec01d1fb2003c02b80d10bc6015c06894c31f56180c2978f9d0a5a48d429380c101ae14546e1864b1eba4fcc7b99297007a3efc0fa806b10be4abc0d482b500fe40149e282a880ff1e840c54057a6923efc02781491fe2031c281900504163dfc66291a9285a3e7491a900305de1e8413784a51a3a0cb4676401d830607ac10f864b014247fc00e93490baa4d248b58f971166179410590df246a125483a806b05ea40fa00ec21f03d602848ff8f391eba035c1179135041e015c2718597091e007405740578bc64a5c8b5814f207e035c28a8f391eba123c2cb93f10a6a48d486f82ef00d6218c4329377272e32340f190a720ea015c03f9364814307ac02781870a2a0344296852f298648d486d91312c1a4a5c02f8603041e459c177806b10be218c95793770352323409d82b52146041c0504187809e4d248b38149018e140c904820b198a46a4a16907121b648d4903826f05de1e84599832d16b9052694f84150bba05220c1c1eb0c960bb402791be82f7013c0d5816f8e020212085c10b0da504d67f382511f4d04768f881eb1fd5003e0108179001e03f4aa2816481030a1ca1e407d82de2b7a007c18702f201f40828053001e124c0c694c30bda0fecb5085dd0bbe05f409a929d03064a5c20a808100064fc4042817900f20bc408e802b02f6) (ReplayFast.packedGroup 6 0xf82025c015001a006486984ad008b4a9cb638013014e5a8200ac00d090a006486984ad21ca07ac16981e71f3e435c87093a524ae01dc00b947f009643b487781ef21d617fc3d086290e0a1b9c32b86ff11c2238c54f80ab1b210036242801921a6011402990e5001a3e7c0ae90d70c4a005407b9050802b01a405a400d808a006486980150236014c8728587095a021c0be9457042a431424d8627010e0064869801521c2003487490830bfa1bb419a883480a7006486983e903563e7c22790d700c6005408d809f014a12b424280bd2a8a43a407986f120a2128c0508174803302e4029802100323e7c21090e88173014c1eb84ad063e044c8158f9e80e30114092807108e5014e05d80b900a502ee872808d203102e637990e4816b128c0f4405381fa12b402990e51f3e008401c8485024e4c1a046c6f302c50056010844d08ce11947cf803721ae439473f8e81002a4fcc80c8ddb21d1005623290e5089a435c010848508be43742338f9f00c602d48418035017213b400a808d1046221437983b48173163423290e5089a435c3128021090a117c86e84671f3e018c05e90eb006e030c05d8e7f0e1613bc87785e90bde4c0c08590ed0dbe17fc3d08279076902d622f90dd089a435c23290e5016a121422690d708ca4394312845f21ba43a42fe86ed18420ed485e88bb11ce0f140f7821709e6433a05ac111217a308437690e8801b02d4006815f0c9604948708f9f21ba07ac010804507d24454095928d21d2421c16b90ef0dda1bdc3d38bc0801b3e7c86e81eb01760034a2b90c4801b43740f5844d001a434a05acf9f09a2087c02790e08097029492b947f0ff5012633e928102e500c618b804b0092005c1788099023a072c0b9803104764b32058c00707e602bc1ff812e81134f5c9e08088815f04f407a800f00f2140c05087e503ca05aa04bc13d012e1a2c5b5409796d604f404b8c0d03462fca04bc66b012e2f342e68bdc812f068c04b4095803a151c16c82510205001e09e80f5001e019c01b83f3012a02bc27f85030a0a12fc12180070cca442411582290402598417096dd014207940588b150a9a0b840d782b705720f3c25840b185e204f41f98d01192e1a2c0d740af81fa0fcc0d94097827a025c04d80f500420e542ed4097827a2b9406f85db06ee1f8404b4083801e0bc405780b50fc201e456b8083012e02c205acae700f21362058c09b01bd02be09e8ae4812f0fcc573928115aa1bf419382ae81070a1caa787ba805700ac04240578196054a015c0150172020c01580568103454caa1405787e60652015c01501ba0fcc0a780150056158c05c808307e605f433181290c2602c4249813100360bc40f7805725025a140c986a90192032c1f18081222a2704091408185c20c5c06f80810581015e05c80830ac600541f9817d0252184c1f681ef08f20bc40b9834d0056198c3c980b1092604c4050850d2a92033403e4045812e053a00ac04f002a05ba014c0150172020c083401585e207bc04280db07e6005c05c8083002a18d49f4812e802b07bc04280db002e00a49f486370c76019cb5080151242454c09c804507e6052405c850d06960d3417196812d1a1b1c13d8143015d00a60f7808501b604e406b80a107e6052400b80b9010600a400e941700ae0d2c18192d10a9100a601480b505b20c7c0fd9158816b02d47d381f11f6d02d625082371fb5015e05a814500ae081489882371f4d052604281ef00ce02e404183f301b6530c09740db87e6119406d4145840e08448988421220900961c38079020a553c0b480252a6501f606f807d165902e605c808503de05143a0817901a6036a0a2c00f0273005c0a440db8cc619bc2e240b9817207bc06d40b983de05e4041813900ce05ec05d80b88273035c0b240db82f25bbc069c4690356019c007408381b6034c041813903de01dc22680970236035ca2e8104827307bc06d8083028a034c03b86470e19037604f811a81a7036c0418139028a037404b817102ee116c0694177859e161c08d4171812e053ca2b4145889e0a9209cc08301b6025c09c844f08b205da058c0b108fe15ea09cd2ef01b5020e07e80db02724bbc06e8083012e02eca2b80d28107037406d811b0106048a09cc0db08b2037409c8083023504e6815812281a7034c09c40dd83de037483080cb0289054e3f780b0828b037406d844d012e551408d40dd81b6025c06e82a5028a116c05d94570e19037604b8639089e18542e240db83de036c34d80dd252e1c3206dc0dd252e036a0a4c0670afd03760f796c70c72035c06e86150291037634380dd0d0905268159297024501de03b948481a712d406986f307a1051607e81248283005ca2940dd802e0372094c475025103a63f292810281010602091ec81cf18e401740a185e2052406f80e7004202940b480a1028a1e7c1f980a700ce15dc0a981810a6e05c4065905b01d21d7456d8b9916a659945a0418180420284033876102e30c940b8414980f205141f98abf01ce029c1788b9916ce16ac2e987e31741039e5cb80790d31028603c802105e20fcc00781450f3e1b7c3d1954f2502039c0808701014203f40b9834d1f9e464c888820704e105165cf813d8ac6005c00740f58afe003a060d20b23ea08dc8ea409b85e203d40b483bd0182026c08280c50041))) (q (ReplayFast.packedGroup 6 0x47ea013c179000e03dc83980290022009c83c4029800e0102013c179000e03dc83980fd02d2003c04e864b004e1144837802f0052053c0a5402f8c96003c8358339009900a683986f320ee00141829069210207f4037821880330284042400781ee0064003846708e205e407e8029240a471c839903d028e028c01f860102f20dcc44d882f195a482a014c02709964744822802305f1009e83c9013011a41b200cc00708b6119c238817923ce46e48f8808d00bd001e0bc8003271200f400383d7046e02a49da912f003204e407b81ef01fa00a200cc0032712001c1eb8179007a08dc0548531004e00640c491608033000c2988017271200f4003823707ae05e405493b5225e029c03c91fb00321b7c0f880c1090e06fc07b906e804f000c9c4800707ae05e401e82370152011c018805d206d006611b83d702f202a4001802f07221a240bf861f0c76012c0f7809923ee458497d826b05d6073420490a0800f00f40019389000e009c0a6400780064e2400380350031001e0019389007a011407b8017237241b403484a300c60b0c45a86db262201ac00385150a62102c31791da80d700bc1c88689026e18ec02581ef23b6024c8ae40638dbe1bac0bf91d6808b12148848044807b05e403191c7007a009c242910880c705e4001938900c603f481e83d7091a030201ec179002e00f48f380350162009c07b839104a63c2c07e81bb20e6464c8b480b72079018e0bc91e7000601cc1409205276a44c4307806b2326447c968804722d240f40f8806280d705e400191e7050248149da91310c1e0c6c0bc820500c7093c28780f720e5017605683d7008211c4001804b046e4ed49689161225e07c407b802880830454007401581fa03cc2608fea8023016c0b08041002a0034008906f20ee41a403686250de607f487f8219115a22ac840886711ce228cafb938f232a41ac0d082e726fe41fa008c05b02c2000c02080150de6132c8b091ed0c4e07f49ad80610db61eb43d988df23f2463c1e292df0c060042020c05b0006003490d907923e2146425180a11ae202741788c67052e34ca00ac05b02c2003400a921b20f247c428c84a3014201746b8401580b6000c2398075097e05840068063008241bc00a806d0c4a0fac1b8907d114a027432092af074a2f540dd404180c6016c001847300ea12fc30b8161013a05a402086f3099601ac897861b0d2e190437f8e5723ed01ae10480bf18ce03645ff40418006027403a84bf00b6058437984cb00820f2494281bb04ca0612031c06301fa404a031c05b0996017e07e903680b7000c22b845d00ab1144042802100e21bfa029c0032326013e3d9804d842602142b18afe8097463c11b9180805305e48dc91e720de023c81b40038052000c022c0fd022d00a6001804d02f200a4001803d003300640588084807b003c0ae803582f2029c0bd4019801e00640134029814e056c0424027810a1d04075401982f244240d58f0b01a6121405380f722c208a411580fd002241bc8c780b7206d005683b851920dd000e007804f001e0034001864b020e00540138ff706323f7c3258107002e00642bf94c30a2a14b48079297253a15647e193c500fe4032013c00d067a07ac8e391a92426009c7569210804f07ac19e91c70032530c898820f002e15fc28a929700fe45a200cc0a708290056001864b020e003c006861f0c7e191c32180f900320cf40f591c7241e45a49098015031e080c908806b01be17fc38287a110be015435580268033192c08386430c8e18fc2f48ff720163f0c80783190dce3f7c00a900d0bfe1e8402a80292566156200ac5dd0bd2005c281958325021d42001c0032002003c00b800d0042005401a80191fd6011494b92a72d8e46a47e1805b0a2a029c80782ef00d6218c9bb813b093e04240b38f928033000c800800f002e00340108015005e3fdc1ff80b10656029c30993e9007a5a84a61915304d203a40678fb11eea095c9418b1b163a2c4c38e900c802b3fdc2f4863b0c6a18e431b802b1f86402c7f580b305de128428e80888007003c0068015240a006449090a5004201148f38003242600f42f4863b00524dec8b4403d808a005c46680b101ae029c04085488007000c7988021008a479c30980171dea04dc05880d7014e14a49f996a12986482c074903d019e44c412b928316362c74589871d242100660078017001a471c09780390c724a5c8d491692426008400c803583de00ac2f086868033017c2004015801e003400a8019002e04bc07386df0c720edc18f8efd006a0c8494b92a72d8e46a49b2915d003e1454053852723b641b417784a523ae00740b682c7037e42748909115025a527442d83890592150c165958f01d900d609780170142039a00cc00f001a021416c80450dfa248485080350212017c00b863527d209a40f780fb0b2244bc41094c3044e20ec2788503231e046415d91f8802b008418f80ef020e003c00b800d002a4d248b8820b116650b4087907901be48bc19784a504de0f1c19687c8802b3d44083800301ae029c296852727e6530c9179045228a4a5c01e91710c12095c11e400d801a05e486e400d8042006486984ad001a0054309804b21ae0a7c16c90e11f3e005c490931f1e164e940699083014e431487680b1045608a409b90cf032242f417090ef056e) (q (ReplayFast.packedGroup 5 0x5e41ed924b002a128c103912e8013000c04281010bd6001c06280cb038203cc3a081790046121403c8141008611940009281076a02841ed88bd002a20a410382490bae00e489040078e82000c0a882a508ca046a000c00102f200147fb4001800e00040438179010a1c040018079010a158c0bc867d00160034968843a800f001c0bc9192800f0214043800302f200240aa8101000e4812004c08505e2000c2b1867d02e64a0403c821107b5001e0018179010e05f40618017000e1b7c04d8c21226254fc830810d070e1bec065952f0b2a0d9480a8024800300040018085001204040018079010e05e4016928107b608448c940098006021c010801b010a026c000813302f205f409481690cfa0fb40b0808b00f2161c00491392262081c1ed80c7027d0026065811e8003021c0bc800f03de081c89880010022005c00c801300b216f4028800902aa0bc41a5834d059a10ec0e19656803300440bc800f040e44c40f7800302f20214010870108ca157c89c401182f2003c103913103de021c003800302fa04a483082d502d20214010809b0ac60bc4065802b0b2a0d2c08280a109d201f428c807a801f000c042856300f20404005c2f1069a4a041ed400782f2479a001c0050006001cb63800a800f001c0bc837f01e203ba001c00f001614bc001400b800a03fc003c00b000e05e400281068017003c6898002800f003c00380d12d8e00843098085001e001c03386650402034405784ff006e248400c80110016392c9f940198042001c0428613001e019c33284ff00f2140c49083f105e20344057854b02f2448c00c802700ae0414050816901aa231404b86a9095622c445f801d003e0384158813302410076a1880028017184c042800f000e019c332820109fe00dc010815907e20344057850309e2248400893f302ae0d9c1ac8f13058a36c40058e8b044e0b7ca92401180220014042800705e22c2c00780a102f20344057810502d2035437e8ad10d5216e4a134011800e003c042806701a202bc0e9822900220072013c0cb2d75006688482292db9004612a9036800f02140bc94c322a606ac96a96dd020a01e437e94fb0fb205e404a81d2800b001c0078115004e05e400380fd001e02740029201240a40f4008800d00b6014c032847323ce1d2c3128371114a20ec9578bd5226213cca9f92df214a0ad4908803b021213e408c4011800e04cc0bc8169001e021404d86ff010609d406f4005804e001400891f109460062008c179000e0154007400582f2001c00780f70022009c04e8055001e0bc40bc84cb0de647b4002804f231d00168f6800522c201843cf87a727f6) (ReplayFast.packedGroup 2 0x2102f2021437e80030002030c1f480e280031aa400180850ac6008c24282f100f205a40bc80050e8217ac0808635000e03cc06580c5038200240728083089e028400083b5117a20a4005928100920d343ec800d09463dec82a82070121003600181350066441a005c0010006021404d80df00f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38998 : (runProg 6 (evenMask 217) (s38998,get4 s38998 0) p38998).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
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
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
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
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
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
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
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
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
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
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h46 h64 h72 h76 h80 h88 h103 h118 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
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
  have good : Claims4 f s38998 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3261 u128 128),(R (R Z6873 u64 64) u128 128),(R u1 Z3 1)⟩,⟨Z998,(R Z4338 u103 103),(R (R Z7802 u64 64) u128 128),Z998⟩,⟨Z1770,Z5203,Z1770,Z1770⟩,⟨(R u49 Z2525 49),Z6086,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z129 65),Z3589,(R (R Z7172 u64 64) u128 128),(R u65 Z129 65)⟩,⟨(R Z1199 u88 88),(R Z4636 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z1906 109),Z5411,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2675,(R (R Z6292 u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z3842,Z7499,(R u80 (R u72 Z394 72) 80)⟩,⟨Z1394,(R (R Z4950 u12 12) u76 76),Z1394,Z1394⟩,⟨Z2171,Z5602,Z2171,Z2171⟩,⟨(R (R (R Z2892 u88 88) u118 118) u128 128),Z6570,(R (R (R Z2892 u88 88) u118 118) u128 128),(R (R (R Z2892 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R (R Z4102 u12 12) u76 76),(R (R Z7696 u64 64) u128 128),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u93 Z1528 93),(R (R Z5017 u12 12) u76 76),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2293 u76 76),Z5847,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3034,Z6745,Z3034,Z3034⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3352,Z6950,(R u65 Z26 65)⟩,⟨Z1024,Z4406,(R (R Z7829 u64 64) u128 128),Z1024⟩,⟨Z1819,Z5323,Z1819,Z1819⟩,⟨(R u49 Z2576 49),Z6134,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z194,Z3641,(R (R Z7264 u64 64) u128 128),Z194⟩,⟨(R u29 Z1255 29),Z4712,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1983,Z5445,Z1983,Z1983⟩,⟨Z2750,Z6410,Z2750,Z2750⟩⟩,⟨⟨Z503,Z3881,(R (R Z7530 u64 64) u128 128),Z503⟩,⟨Z1420,(R (R Z4966 u12 12) u76 76),Z1420,Z1420⟩,⟨(R (R Z2211 u41 41) u47 47),Z5696,(R (R Z2211 u41 41) u47 47),(R (R Z2211 u41 41) u47 47)⟩,⟨Z2962,Z6606,Z2962,Z2962⟩⟩,⟨⟨Z901,Z4126,Z7721,Z901⟩,⟨(R u29 Z1566 29),(R (R (R Z5034 u12 12) u76 76) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u46 (R u45 Z2334 45) 46),Z5974,(R u46 (R u45 Z2334 45) 46),(R u46 (R u45 Z2334 45) 46)⟩,⟨Z3054,Z6793,Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3427,(R (R Z7021 u64 64) u128 128),(R u1 Z43 1)⟩,⟨(R u93 Z1076 93),Z4504,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1835,Z5363,Z1835,Z1835⟩,⟨(R u113 Z2614 113),Z6182,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u72 Z284 72),Z3722,Z7323,(R u72 Z284 72)⟩,⟨Z1330,(R (R Z4914 u12 12) u76 76),Z1330,Z1330⟩,⟨Z2047,(R Z5486 u103 103),Z2047,Z2047⟩,⟨Z2809,(R (R Z6448 u64 64) u128 128),Z2809,Z2809⟩⟩,⟨⟨Z556,(R (R Z4060 u12 12) u76 76),Z7554,Z556⟩,⟨Z1452,(R (R (R Z4983 u12 12) u76 76) u103 103),Z1452,Z1452⟩,⟨Z2237,Z5747,Z2237,Z2237⟩,⟨Z2985,(R (R Z6650 u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨Z932,Z4194,Z7744,Z932⟩,⟨(R u24 Z1617 24),(R (R Z5051 u12 12) u76 76),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2466,(R Z6010 u118 118),Z2466,Z2466⟩,⟨Z3087,Z6815,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3501,Z7091,(R u1 Z91 1)⟩,⟨(R Z1146 u118 118),Z4578,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1856,Z5387,Z1856,Z1856⟩,⟨Z2659,Z6228,Z2659,Z2659⟩⟩,⟨⟨(R Z324 u8 8),Z3794,(R (R Z7382 u64 64) u128 128),(R Z324 u8 8)⟩,⟨Z1357,(R (R Z4932 u12 12) u76 76),Z1357,Z1357⟩,⟨(R Z2077 u103 103),Z5547,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2841,Z6538,Z2841,Z2841⟩⟩,⟨⟨(R u80 Z709 80),(R (R Z4080 u12 12) u76 76),(R (R Z7604 u64 64) u128 128),(R u80 Z709 80)⟩,⟨(R u93 Z1491 93),(R (R Z5001 u12 12) u76 76),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2265 u12 12),(R Z5792 u103 103),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3004,Z6692,Z3004,Z3004⟩⟩,⟨⟨Z980,Z4300,(R Z7771 u118 118),Z980⟩,⟨Z1734,Z5152,Z1734,Z1734⟩,⟨(R u113 Z2508 113),Z6050,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3158,Z6848,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3319,Z6878,(R u1 Z8 1)⟩,⟨(R u24 Z1002 24),Z4354,(R Z7809 u118 118),(R u24 Z1002 24)⟩,⟨Z1789,Z5263,Z1789,Z1789⟩,⟨(R u49 Z2529 49),Z6094,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z162 u8 8) u12 12),Z3613,Z7205,(R (R Z162 u8 8) u12 12)⟩,⟨(R u24 Z1205 24),Z4652,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z1937,Z5416,Z1937,Z1937⟩,⟨Z2679,Z6364,Z2679,Z2679⟩⟩,⟨⟨(R u1 Z408 1),Z3849,Z7515,(R u1 Z408 1)⟩,⟨Z1406,(R (R Z4954 u12 12) u76 76),Z1406,Z1406⟩,⟨Z2182,Z5634,Z2182,Z2182⟩,⟨(R u113 Z2927 113),Z6580,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4106 u12 12) u76 76),(R Z7700 u118 118),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1532 93),(R (R Z5022 u12 12) u76 76),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2320 109),Z5857,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3041,Z6753,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3359,Z6956,(R u65 Z30 65)⟩,⟨Z1031,Z4430,(R (R (R Z7836 u64 64) u118 118) u128 128),Z1031⟩,⟨Z1823,Z5330,Z1823,Z1823⟩,⟨(R u49 Z2586 49),Z6144,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3647,(R (R Z7277 u64 64) u128 128),(R u65 Z232 65)⟩,⟨(R u93 Z1286 93),Z4728,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z1998 u37 37) u47 47),Z5464,(R (R Z1998 u37 37) u47 47),(R (R Z1998 u37 37) u47 47)⟩,⟨Z2787,Z6420,Z2787,Z2787⟩⟩,⟨⟨(R Z507 u76 76),Z3885,Z7535,(R Z507 u76 76)⟩,⟨Z1428,(R (R Z4970 u12 12) u76 76),Z1428,Z1428⟩,⟨Z2218,Z5710,Z2218,Z2218⟩,⟨Z2968,Z6614,Z2968,Z2968⟩⟩,⟨⟨Z907,Z4136,Z7730,Z907⟩,⟨(R u93 Z1580 93),(R (R Z5039 u12 12) u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u46 (R u45 Z2338 45) 46),Z5986,(R u46 (R u45 Z2338 45) 46),(R u46 (R u45 Z2338 45) 46)⟩,⟨Z3061,Z6800,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3463,(R (R Z7035 u64 64) u128 128),(R u65 Z63 65)⟩,⟨(R u93 Z1088 93),Z4516,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1839,Z5375,Z1839,Z1839⟩,⟨Z2626,Z6196,Z2626,Z2626⟩⟩,⟨⟨(R u72 Z288 72),Z3729,Z7346,(R u72 Z288 72)⟩,⟨Z1341,(R (R Z4918 u12 12) u76 76),Z1341,Z1341⟩,⟨(R Z2055 u8 8),Z5501,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2818,Z6504,Z2818,Z2818⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4066 u12 12) u76 76),(R (R (R Z7560 u64 64) u118 118) u128 128),(R Z560 u76 76)⟩,⟨(R Z1463 u76 76),(R (R Z4987 u12 12) u76 76),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨Z2241,Z5757,Z2241,Z2241⟩,⟨Z2989,Z6658,Z2989,Z2989⟩⟩,⟨⟨Z953,Z4216,Z7748,Z953⟩,⟨Z1659,(R (R Z5055 u12 12) u76 76),Z1659,Z1659⟩,⟨(R (R Z2482 u110 110) u128 128),Z6020,(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩,⟨Z3094,Z6831,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3517,(R (R Z7106 u64 64) u128 128),(R u1 Z101 1)⟩,⟨(R u24 Z1154 24),Z4588,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1860,(R Z5392 u103 103),Z1860,Z1860⟩,⟨Z2663,Z6252,Z2663,Z2663⟩⟩,⟨⟨(R u72 Z331 72),Z3800,(R (R (R Z7391 u64 64) u118 118) u128 128),(R u72 Z331 72)⟩,⟨Z1368,(R (R Z4937 u12 12) u76 76),Z1368,Z1368⟩,⟨(R u109 Z2121 109),(R Z5561 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u24 Z2847 24),Z6546,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R (R Z4086 u12 12) u76 76),(R (R Z7611 u64 64) u128 128),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R u93 Z1495 93),(R (R Z5005 u12 12) u76 76),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2270,Z5807,Z2270,Z2270⟩,⟨Z3011,Z6704,Z3011,Z3011⟩⟩,⟨⟨Z985,Z4310,Z7776,Z985⟩,⟨Z1749,(R Z5165 u103 103),Z1749,Z1749⟩,⟨(R u113 Z2512 113),Z6062,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R (R (R Z3208 u110 110) u118 118) u128 128),Z6853,(R (R (R Z3208 u110 110) u118 118) u128 128),(R (R (R Z3208 u110 110) u118 118) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3324,Z6887,(R u1 Z18 1)⟩,⟨(R u24 Z1006 24),Z4364,(R (R Z7816 u64 64) u128 128),(R u24 Z1006 24)⟩,⟨Z1801,Z5313,Z1801,Z1801⟩,⟨(R u113 Z2550 113),Z6108,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z166 u8 8) u12 12),Z3618,Z7213,(R (R Z166 u8 8) u12 12)⟩,⟨(R u24 Z1212 24),Z4672,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z1954,Z5427,Z1954,Z1954⟩,⟨(R u113 Z2719 113),Z6378,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3857,(R (R Z7521 u64 64) u128 128),(R u65 Z447 65)⟩,⟨Z1410,(R (R (R Z4958 u12 12) u76 76) u103 103),Z1410,Z1410⟩,⟨(R Z2187 u110 110),Z5652,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z2946,Z6588,Z2946,Z2946⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4111 u12 12) u76 76),(R Z7707 u118 118),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1536 93),(R (R Z5026 u12 12) u76 76),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2324 109),Z5870,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3045,Z6760,Z3045,Z3045⟩⟩⟩,⟨⟨⟨Z35,Z3378,(R Z6987 u118 118),Z35⟩,⟨(R Z1038 u88 88),Z4444,(R (R (R Z7845 u64 64) u118 118) u128 128),(R Z1038 u88 88)⟩,⟨Z1827,Z5341,Z1827,Z1827⟩,⟨(R u49 Z2590 49),(R Z6152 u118 118),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z267,Z3683,Z7307,Z267⟩,⟨(R u93 Z1299 93),(R (R Z4906 u12 12) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2032,Z5474,Z2032,Z2032⟩,⟨Z2796,(R Z6430 u118 118),Z2796,Z2796⟩⟩,⟨⟨(R Z511 u76 76),Z3958,(R (R Z7545 u64 64) u128 128),(R Z511 u76 76)⟩,⟨(R Z1439 u12 12),(R (R Z4975 u12 12) u76 76),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨Z2225,Z5720,Z2225,Z2225⟩,⟨Z2973,(R (R Z6626 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨Z922,Z4152,Z7734,Z922⟩,⟨(R u93 Z1590 93),(R (R Z5043 u12 12) u76 76),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2412 109),Z5994,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3068,(R (R Z6805 u64 64) u128 128),Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3488,(R (R Z7067 u64 64) u128 128),(R u65 Z67 65)⟩,⟨(R u24 Z1108 24),Z4538,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1848,Z5379,Z1848,Z1848⟩,⟨Z2645,Z6208,Z2645,Z2645⟩⟩,⟨⟨Z293,Z3762,Z7354,Z293⟩,⟨Z1346,(R (R Z4922 u12 12) u76 76),Z1346,Z1346⟩,⟨(R u72 Z2069 72),Z5526,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2831,Z6518,Z2831,Z2831⟩⟩,⟨⟨Z564,(R (R Z4070 u12 12) u76 76),(R (R Z7566 u64 64) u128 128),Z564⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z4992 u12 12) u76 76),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨Z2245,Z5775,Z2245,Z2245⟩,⟨Z2993,(R (R Z6670 u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨Z960,Z4274,(R (R Z7758 u64 64) u128 128),Z960⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5078,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2494 49),(R (R Z6028 u64 64) u128 128),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R Z3101 u128 128),Z6839,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3550,(R Z7147 u118 118),(R u65 Z115 65)⟩,⟨Z1186,Z4604,Z1186,Z1186⟩,⟨Z1864,Z5400,Z1864,Z1864⟩,⟨Z2667,Z6264,Z2667,Z2667⟩⟩,⟨⟨(R u72 Z380 72),Z3813,Z7490,(R u72 Z380 72)⟩,⟨Z1381,(R (R Z4941 u12 12) u76 76),Z1381,Z1381⟩,⟨Z2136,Z5577,Z2136,Z2136⟩,⟨(R u24 Z2856 24),Z6554,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u80 Z759 80),(R (R (R Z4091 u12 12) u76 76) u103 103),(R (R Z7622 u64 64) u128 128),(R u80 Z759 80)⟩,⟨(R u93 Z1499 93),(R (R Z5009 u12 12) u76 76),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2276,(R Z5824 u103 103),Z2276,Z2276⟩,⟨Z3023,Z6717,Z3023,Z3023⟩⟩,⟨⟨(R u24 Z990 24),Z4318,(R (R Z7786 u64 64) u128 128),(R u24 Z990 24)⟩,⟨Z1756,Z5177,Z1756,Z1756⟩,⟨(R u113 Z2516 113),Z6070,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z6858 u118 118),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3333,(R (R Z6931 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z1017,Z4384,Z7821,Z1017⟩,⟨(R Z1814 u103 103),(R Z5319 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2557 113),Z6126,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u72 Z179 72),Z3633,(R (R Z7247 u64 64) u128 128),(R u72 Z179 72)⟩,⟨(R u24 (R Z1224 u8 8) 24),Z4688,(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨(R Z1972 u110 110),Z5439,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2742,(R (R Z6398 u64 64) u128 128),Z2742,Z2742⟩⟩,⟨⟨(R Z483 u12 12),Z3868,(R Z7526 u118 118),(R Z483 u12 12)⟩,⟨Z1414,(R (R Z4962 u12 12) u76 76),Z1414,Z1414⟩,⟨Z2198,Z5671,Z2198,Z2198⟩,⟨Z2953,(R (R Z6598 u64 64) u128 128),Z2953,Z2953⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4116 u12 12) u76 76),Z7715,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1556 29),(R (R (R Z5030 u12 12) u76 76) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u46 (R u45 Z2330 45) 46),Z5962,(R u46 (R u45 Z2330 45) 46),(R u46 (R u45 Z2330 45) 46)⟩,⟨Z3049,Z6771,Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3390,Z7009,(R u1 Z39 1)⟩,⟨Z1042,Z4468,(R (R Z7851 u64 64) u128 128),Z1042⟩,⟨Z1831,Z5350,Z1831,Z1831⟩,⟨(R u113 Z2604 113),Z6164,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z273 u8 8),Z3691,Z7313,(R Z273 u8 8)⟩,⟨Z1322,(R (R Z4910 u12 12) u76 76),Z1322,Z1322⟩,⟨Z2038,Z5479,Z2038,Z2038⟩,⟨Z2803,Z6438,Z2803,Z2803⟩⟩,⟨⟨Z531,(R (R Z4054 u12 12) u76 76),Z7550,Z531⟩,⟨Z1444,(R (R Z4979 u12 12) u76 76),Z1444,Z1444⟩,⟨Z2233,Z5736,Z2233,Z2233⟩,⟨Z2979,(R Z6636 u118 118),Z2979,Z2979⟩⟩,⟨⟨Z926,Z4176,(R (R Z7740 u64 64) u128 128),Z926⟩,⟨(R u93 Z1594 93),(R (R Z5047 u12 12) u76 76),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2433 u103 103),Z6002,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3080,Z6810,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3495,Z7086,(R u65 Z71 65)⟩,⟨(R Z1142 u88 88),(R Z4560 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1852,Z5383,Z1852,Z1852⟩,⟨Z2651,(R Z6216 u118 118),Z2651,Z2651⟩⟩,⟨⟨Z320,Z3767,Z7370,Z320⟩,⟨Z1353,(R (R Z4927 u12 12) u76 76),Z1353,Z1353⟩,⟨Z2073,Z5531,Z2073,Z2073⟩,⟨(R Z2837 u103 103),(R (R Z6530 u64 64) u128 128),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4075 u12 12) u76 76),Z7588,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1487 93),(R (R Z4997 u12 12) u76 76),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2253,Z5783,Z2253,Z2253⟩,⟨Z2997,(R Z6678 u118 118),Z2997,Z2997⟩⟩,⟨⟨Z969,(R Z4282 u103 103),(R (R Z7767 u64 64) u128 128),Z969⟩,⟨Z1727,Z5100,Z1727,Z1727⟩,⟨(R u49 Z2499 49),Z6036,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6843 u118 118),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3578,(R (R Z7162 u64 64) u128 128),(R u65 Z125 65)⟩,⟨(R Z1195 u88 88),Z4620,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1868,Z5405,Z1868,Z1868⟩,⟨Z2671,Z6280,Z2671,Z2671⟩⟩,⟨⟨(R u72 Z386 72),Z3818,Z7495,(R u72 Z386 72)⟩,⟨Z1385,(R (R Z4946 u12 12) u76 76),Z1385,Z1385⟩,⟨Z2152,Z5591,Z2152,Z2152⟩,⟨(R (R (R Z2888 u88 88) u118 118) u128 128),Z6562,(R (R (R Z2888 u88 88) u118 118) u128 128),(R (R (R Z2888 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R (R Z4096 u12 12) u76 76),Z7688,(R u80 (R u72 Z805 72) 80)⟩,⟨(R u29 Z1504 29),(R (R (R Z5013 u12 12) u76 76) u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2285,Z5839,Z2285,Z2285⟩,⟨Z3030,Z6735,Z3030,Z3030⟩⟩,⟨⟨(R u24 Z994 24),Z4332,(R (R Z7795 u64 64) u128 128),(R u24 Z994 24)⟩,⟨Z1761,Z5188,Z1761,Z1761⟩,⟨(R u113 Z2521 113),Z6078,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3255,Z6863,Z3255,Z3255⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3263,(R Z6874 u118 118),(R u1 Z4 1)⟩,⟨Z999,(R Z4340 u103 103),(R Z7803 u118 118),Z999⟩,⟨Z1786,Z5213,Z1786,Z1786⟩,⟨(R u49 Z2526 49),Z6088,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z130 65),Z3591,(R (R Z7187 u64 64) u128 128),(R u65 Z130 65)⟩,⟨Z1200,(R Z4640 u103 103),Z1200,Z1200⟩,⟨(R Z1920 u103 103),Z5412,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2676,Z6350,Z2676,Z2676⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z3843,(R (R Z7500 u64 64) u128 128),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1395,(R (R Z4951 u12 12) u76 76),Z1395,Z1395⟩,⟨Z2176,Z5613,Z2176,Z2176⟩,⟨Z2893,Z6572,Z2893,Z2893⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R (R Z4103 u12 12) u76 76),Z7697,(R u80 (R u72 Z818 72) 80)⟩,⟨(R u93 Z1529 93),(R (R Z5018 u12 12) u76 76),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2294 u76 76),Z5851,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3035,(R (R Z6747 u64 64) u128 128),Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3353,Z6952,(R u65 Z27 65)⟩,⟨Z1025,Z4408,Z7830,Z1025⟩,⟨Z1820,Z5325,Z1820,Z1820⟩,⟨(R u49 Z2577 49),Z6136,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3642,(R Z7267 u118 118),(R u1 Z195 1)⟩,⟨(R u29 Z1260 29),Z4716,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1984,Z5448,Z1984,Z1984⟩,⟨Z2754,Z6412,Z2754,Z2754⟩⟩,⟨⟨Z504,Z3882,Z7532,Z504⟩,⟨Z1422,(R (R Z4967 u12 12) u76 76),Z1422,Z1422⟩,⟨(R (R Z2212 u41 41) u47 47),Z5702,(R (R Z2212 u41 41) u47 47),(R (R Z2212 u41 41) u47 47)⟩,⟨Z2963,Z6608,Z2963,Z2963⟩⟩,⟨⟨Z904,Z4128,(R (R Z7722 u64 64) u128 128),Z904⟩,⟨(R u29 Z1567 29),(R (R Z5036 u12 12) u76 76),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u46 (R u45 Z2335 45) 46),Z5976,(R u46 (R u45 Z2335 45) 46),(R u46 (R u45 Z2335 45) 46)⟩,⟨Z3055,Z6795,Z3055,Z3055⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3430,(R Z7022 u118 118),(R u1 Z44 1)⟩,⟨(R u93 Z1077 93),Z4512,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1836,Z5368,Z1836,Z1836⟩,⟨(R u113 Z2615 113),Z6184,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u72 Z285 72),Z3724,Z7324,(R u72 Z285 72)⟩,⟨Z1333,(R (R Z4915 u12 12) u76 76),Z1333,Z1333⟩,⟨(R Z2052 u8 8),Z5492,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2810,Z6494,Z2810,Z2810⟩⟩,⟨⟨Z557,(R (R Z4062 u12 12) u76 76),Z7555,Z557⟩,⟨Z1454,(R (R Z4984 u12 12) u76 76),Z1454,Z1454⟩,⟨Z2238,Z5752,Z2238,Z2238⟩,⟨Z2986,(R (R Z6652 u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨Z933,Z4196,Z7745,Z933⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5052 u12 12) u76 76),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u80 Z2468 80),(R Z6012 u118 118),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3088,(R (R Z6817 u64 64) u128 128),Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3503,Z7092,(R u1 Z92 1)⟩,⟨(R (R Z1147 u88 88) u118 118),Z4580,(R (R Z1147 u88 88) u118 118),(R (R Z1147 u88 88) u118 118)⟩,⟨Z1857,Z5388,Z1857,Z1857⟩,⟨Z2660,(R (R Z6232 u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨(R Z325 u8 8),Z3795,(R Z7383 u118 118),(R Z325 u8 8)⟩,⟨Z1358,(R (R Z4933 u12 12) u76 76),Z1358,Z1358⟩,⟨(R u109 Z2110 109),Z5550,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2843,Z6540,Z2843,Z2843⟩⟩,⟨⟨(R Z722 u110 110),(R (R Z4082 u12 12) u76 76),Z7605,(R Z722 u110 110)⟩,⟨(R u93 Z1492 93),(R (R Z5002 u12 12) u76 76),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2266 u12 12),(R Z5794 u103 103),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3005,Z6696,Z3005,Z3005⟩⟩,⟨⟨Z982,Z4302,Z7772,Z982⟩,⟨Z1735,Z5153,Z1735,Z1735⟩,⟨(R u113 Z2509 113),Z6052,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R (R Z3180 u61 61) u64 64),Z6849,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3320,(R (R Z6880 u64 64) u128 128),(R u1 Z9 1)⟩,⟨Z1003,Z4356,(R (R (R Z7811 u64 64) u118 118) u128 128),Z1003⟩,⟨Z1791,(R Z5288 u103 103),Z1791,Z1791⟩,⟨(R u49 Z2530 49),Z6096,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),Z3614,Z7206,(R (R Z163 u8 8) u12 12)⟩,⟨(R u24 Z1206 24),Z4660,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1940,Z5418,Z1940,Z1940⟩,⟨Z2680,Z6366,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z434 65),Z3850,Z7516,(R u65 Z434 65)⟩,⟨Z1407,(R (R Z4955 u12 12) u76 76),Z1407,Z1407⟩,⟨(R Z2183 u110 110),Z5635,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u113 Z2933 113),(R Z6582 u118 118),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z830,(R (R Z4107 u12 12) u76 76),Z7701,Z830⟩,⟨(R u93 Z1533 93),(R (R Z5023 u12 12) u76 76),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2321 109),Z5859,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3042,Z6755,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3372,Z6957,(R u65 Z31 65)⟩,⟨Z1035,Z4432,(R (R Z7839 u64 64) u128 128),Z1035⟩,⟨Z1824,Z5335,Z1824,Z1824⟩,⟨(R u49 Z2587 49),Z6146,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z244,Z3649,(R Z7278 u118 118),Z244⟩,⟨(R u93 Z1287 93),Z4732,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2003 u37 37) u47 47),Z5468,(R (R Z2003 u37 37) u47 47),(R (R Z2003 u37 37) u47 47)⟩,⟨Z2789,Z6424,Z2789,Z2789⟩⟩,⟨⟨(R Z508 u76 76),Z3886,Z7536,(R Z508 u76 76)⟩,⟨Z1431,(R (R (R Z4971 u12 12) u76 76) u103 103),Z1431,Z1431⟩,⟨Z2220,Z5712,Z2220,Z2220⟩,⟨Z2969,Z6616,Z2969,Z2969⟩⟩,⟨⟨Z908,Z4140,(R (R Z7731 u64 64) u128 128),Z908⟩,⟨(R u93 Z1581 93),(R (R Z5040 u12 12) u76 76),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u46 (R u45 Z2339 45) 46),Z5988,(R u46 (R u45 Z2339 45) 46),(R u46 (R u45 Z2339 45) 46)⟩,⟨Z3062,(R Z6801 u118 118),Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3464,Z7039,(R u65 Z64 65)⟩,⟨Z1091,Z4520,Z1091,Z1091⟩,⟨Z1845,Z5376,Z1845,Z1845⟩,⟨Z2628,Z6198,Z2628,Z2628⟩⟩,⟨⟨(R u72 Z289 72),Z3732,(R Z7348 u118 118),(R u72 Z289 72)⟩,⟨Z1343,(R (R Z4919 u12 12) u76 76),Z1343,Z1343⟩,⟨(R Z2056 u8 8),Z5503,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2820,Z6508,Z2820,Z2820⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4067 u12 12) u76 76),Z7562,(R Z561 u76 76)⟩,⟨(R Z1464 u76 76),(R (R Z4988 u12 12) u76 76),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨Z2242,(R Z5764 u103 103),Z2242,Z2242⟩,⟨Z2990,Z6660,Z2990,Z2990⟩⟩,⟨⟨Z957,Z4254,(R Z7749 u118 118),Z957⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5056 u12 12) u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2490 49),Z6022,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3098,Z6833,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3545,(R (R Z7127 u64 64) u128 128),(R u1 Z102 1)⟩,⟨(R u24 Z1155 24),(R Z4592 u103 103),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1861,(R Z5393 u103 103),Z1861,Z1861⟩,⟨Z2664,Z6254,Z2664,Z2664⟩⟩,⟨⟨(R u72 Z332 72),Z3803,(R (R Z7394 u64 64) u128 128),(R u72 Z332 72)⟩,⟨Z1369,(R (R Z4938 u12 12) u76 76),Z1369,Z1369⟩,⟨(R u109 Z2122 109),(R Z5562 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u24 Z2850 24),Z6548,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),(R (R Z4087 u12 12) u76 76),(R Z7613 u118 118),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨(R u93 Z1496 93),(R (R Z5006 u12 12) u76 76),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2271,Z5809,Z2271,Z2271⟩,⟨Z3012,(R (R Z6706 u64 64) u128 128),Z3012,Z3012⟩⟩,⟨⟨Z986,Z4312,(R Z7777 u118 118),Z986⟩,⟨Z1750,(R Z5168 u103 103),Z1750,Z1750⟩,⟨(R u113 Z2513 113),Z6064,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R (R Z3209 u110 110) u118 118),(R (R Z6855 u64 64) u128 128),(R (R Z3209 u110 110) u118 118),(R (R Z3209 u110 110) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3325,(R (R Z6900 u64 64) u128 128),(R u65 Z19 65)⟩,⟨(R u24 Z1007 24),Z4368,(R (R Z7817 u64 64) u128 128),(R u24 Z1007 24)⟩,⟨Z1811,Z5314,Z1811,Z1811⟩,⟨(R u113 Z2551 113),Z6114,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z167 u8 8) u12 12),Z3619,Z7238,(R (R Z167 u8 8) u12 12)⟩,⟨(R u24 Z1214 24),Z4677,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z1957,Z5433,Z1957,Z1957⟩,⟨(R u113 Z2720 113),(R Z6382 u118 118),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z455,Z3860,Z7522,Z455⟩,⟨Z1411,(R (R Z4959 u12 12) u76 76),Z1411,Z1411⟩,⟨(R Z2188 u110 110),Z5653,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z2947,Z6590,Z2947,Z2947⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4112 u12 12) u76 76),(R (R Z7711 u64 64) u128 128),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1553,(R (R Z5027 u12 12) u76 76),Z1553,Z1553⟩,⟨(R u109 Z2325 109),Z5954,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3046,(R (R Z6763 u64 64) u128 128),Z3046,Z3046⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3382,(R (R Z6991 u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z1039,Z4448,(R (R (R Z7847 u64 64) u118 118) u128 128),Z1039⟩,⟨Z1828,Z5342,Z1828,Z1828⟩,⟨(R u49 Z2591 49),Z6154,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3684,Z7309,(R Z269 u8 8)⟩,⟨Z1304,(R (R Z4907 u12 12) u76 76),Z1304,Z1304⟩,⟨Z2033,Z5475,Z2033,Z2033⟩,⟨Z2797,(R Z6432 u118 118),Z2797,Z2797⟩⟩,⟨⟨Z512,(R (R Z4050 u12 12) u76 76),Z7546,Z512⟩,⟨Z1440,(R (R Z4976 u12 12) u76 76),Z1440,Z1440⟩,⟨Z2229,(R Z5726 u103 103),Z2229,Z2229⟩,⟨Z2975,(R (R Z6628 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨Z923,Z4156,Z7735,Z923⟩,⟨(R u93 Z1591 93),(R (R Z5044 u12 12) u76 76),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2420 109),Z5996,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3072,Z6807,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3489,Z7082,(R u65 Z68 65)⟩,⟨(R u24 Z1109 24),Z4546,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z1849,Z5380,Z1849,Z1849⟩,⟨Z2646,Z6210,Z2646,Z2646⟩⟩,⟨⟨Z298,Z3763,(R (R Z7361 u64 64) u128 128),Z298⟩,⟨Z1347,(R (R Z4923 u12 12) u76 76),Z1347,Z1347⟩,⟨Z2070,Z5527,Z2070,Z2070⟩,⟨(R Z2834 u103 103),Z6520,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4071 u12 12) u76 76),Z7578,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1484 93),(R (R (R Z4994 u12 12) u76 76) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2247,Z5776,Z2247,Z2247⟩,⟨Z2994,(R (R Z6672 u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨Z962,Z4276,(R Z7760 u118 118),Z962⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5085,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2495 49),Z6030,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3102,Z6840,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3564,(R (R Z7151 u64 64) u128 128),(R u65 Z116 65)⟩,⟨Z1187,Z4608,Z1187,Z1187⟩,⟨Z1865,Z5401,Z1865,Z1865⟩,⟨Z2668,Z6268,Z2668,Z2668⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3814,Z7491,(R u80 (R u72 Z381 72) 80)⟩,⟨Z1382,(R (R Z4942 u12 12) u76 76),Z1382,Z1382⟩,⟨(R u46 Z2147 46),Z5580,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u24 Z2859 24),Z6556,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u80 Z760 80),(R (R (R Z4092 u12 12) u76 76) u103 103),(R (R (R Z7626 u64 64) u118 118) u128 128),(R u80 Z760 80)⟩,⟨(R u29 Z1501 29),(R (R Z5010 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2279,(R Z5830 u103 103),Z2279,Z2279⟩,⟨Z3026,(R Z6726 u118 118),Z3026,Z3026⟩⟩,⟨⟨Z991,Z4319,(R Z7788 u118 118),Z991⟩,⟨Z1757,Z5180,Z1757,Z1757⟩,⟨(R u113 Z2517 113),Z6072,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),Z6859,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3335,Z6946,(R u65 Z23 65)⟩,⟨Z1018,Z4388,(R (R Z7822 u64 64) u128 128),Z1018⟩,⟨Z1815,Z5320,Z1815,Z1815⟩,⟨(R u113 Z2558 113),Z6128,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u72 Z180 72),Z3635,Z7249,(R u72 Z180 72)⟩,⟨(R u24 (R Z1226 u8 8) 24),Z4692,(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5441,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2746,(R (R Z6400 u64 64) u128 128),Z2746,Z2746⟩⟩,⟨⟨Z491,Z3873,Z7527,Z491⟩,⟨Z1415,(R (R Z4963 u12 12) u76 76),Z1415,Z1415⟩,⟨Z2199,(R Z5683 u103 103),Z2199,Z2199⟩,⟨Z2956,(R (R Z6600 u64 64) u128 128),Z2956,Z2956⟩⟩,⟨⟨Z883,(R (R Z4118 u12 12) u76 76),Z7716,Z883⟩,⟨(R u29 Z1557 29),(R (R (R Z5031 u12 12) u76 76) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u46 (R u45 Z2331 45) 46),Z5964,(R u46 (R u45 Z2331 45) 46),(R u46 (R u45 Z2331 45) 46)⟩,⟨Z3050,Z6772,Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3413,(R Z7011 u118 118),(R u1 Z40 1)⟩,⟨(R u29 Z1044 29),Z4474,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1832,Z5353,Z1832,Z1832⟩,⟨(R u113 Z2605 113),(R (R Z6166 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3694,Z7314,(R u72 Z275 72)⟩,⟨Z1323,(R (R Z4911 u12 12) u76 76),Z1323,Z1323⟩,⟨Z2041,Z5480,Z2041,Z2041⟩,⟨Z2804,Z6440,Z2804,Z2804⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4055 u12 12) u76 76),(R (R Z7551 u64 64) u128 128),(R Z536 u12 12)⟩,⟨Z1446,(R (R Z4980 u12 12) u76 76),Z1446,Z1446⟩,⟨Z2234,Z5738,Z2234,Z2234⟩,⟨Z2982,Z6640,Z2982,Z2982⟩⟩,⟨⟨Z927,Z4180,Z7741,Z927⟩,⟨(R u93 Z1595 93),(R (R Z5048 u12 12) u76 76),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2435,Z6004,Z2435,Z2435⟩,⟨Z3081,Z6811,Z3081,Z3081⟩⟩⟩,⟨⟨⟨Z88,Z3496,Z7088,Z88⟩,⟨(R (R Z1143 u88 88) u118 118),Z4564,(R (R Z1143 u88 88) u118 118),(R (R Z1143 u88 88) u118 118)⟩,⟨Z1853,Z5384,Z1853,Z1853⟩,⟨Z2652,Z6220,Z2652,Z2652⟩⟩,⟨⟨(R Z321 u8 8),Z3773,(R Z7372 u118 118),(R Z321 u8 8)⟩,⟨Z1354,(R (R (R Z4929 u12 12) u76 76) u103 103),Z1354,Z1354⟩,⟨(R u72 Z2074 72),Z5537,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R Z2838 u103 103),(R (R Z6532 u64 64) u128 128),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z671,(R (R Z4076 u12 12) u76 76),Z7589,Z671⟩,⟨(R u93 Z1488 93),(R (R Z4998 u12 12) u76 76),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2254,Z5785,Z2254,Z2254⟩,⟨Z2998,(R Z6680 u118 118),Z2998,Z2998⟩⟩,⟨⟨Z970,Z4288,(R (R Z7768 u64 64) u128 128),Z970⟩,⟨Z1729,Z5111,Z1729,Z1729⟩,⟨(R u49 Z2505 49),Z6038,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6844,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3581,(R (R (R Z7166 u64 64) u118 118) u128 128),(R u65 Z126 65)⟩,⟨(R Z1196 u88 88),(R Z4624 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1869,Z5407,Z1869,Z1869⟩,⟨Z2672,Z6284,Z2672,Z2672⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z3821,(R Z7496 u118 118),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1386,(R (R Z4947 u12 12) u76 76),Z1386,Z1386⟩,⟨(R u46 Z2153 46),Z5592,(R u46 Z2153 46),(R u46 Z2153 46)⟩,⟨(R (R Z2889 u88 88) u118 118),Z6564,(R (R Z2889 u88 88) u118 118),(R (R Z2889 u88 88) u118 118)⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4098 u12 12) u76 76),Z7689,(R u80 Z806 80)⟩,⟨(R u29 Z1505 29),(R (R Z5014 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2290 u76 76),Z5840,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3031,Z6737,Z3031,Z3031⟩⟩,⟨⟨(R u24 Z995 24),Z4333,(R (R Z7796 u64 64) u128 128),(R u24 Z995 24)⟩,⟨Z1762,Z5189,Z1762,Z1762⟩,⟨Z2522,Z6080,Z2522,Z2522⟩,⟨(R Z3258 u128 128),(R Z6864 u118 118),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3317,(R Z6875 u118 118),(R u1 Z5 1)⟩,⟨(R u24 Z1000 24),Z4346,(R (R Z7807 u64 64) u128 128),(R u24 Z1000 24)⟩,⟨Z1787,(R Z5227 u103 103),Z1787,Z1787⟩,⟨(R u49 Z2527 49),Z6090,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z139,Z3595,Z7202,Z139⟩,⟨(R u24 Z1202 24),(R Z4644 u103 103),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1924,Z5413,Z1924,Z1924⟩,⟨Z2677,Z6358,Z2677,Z2677⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3847,Z7512,(R (R u72 Z402 72) u88 88)⟩,⟨Z1396,(R (R Z4952 u12 12) u76 76),Z1396,Z1396⟩,⟨Z2177,Z5614,Z2177,Z2177⟩,⟨(R u49 Z2895 49),Z6576,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4104 u12 12) u76 76),Z7698,(R u80 Z819 80)⟩,⟨(R u93 Z1530 93),(R (R Z5019 u12 12) u76 76),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2318 109),Z5852,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3037,Z6750,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3355,Z6953,(R u65 Z28 65)⟩,⟨Z1029,Z4416,(R (R Z7831 u64 64) u128 128),Z1029⟩,⟨Z1821,Z5326,Z1821,Z1821⟩,⟨(R u49 Z2578 49),Z6138,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3644,(R (R Z7271 u64 64) u128 128),(R u65 Z221 65)⟩,⟨(R u29 Z1266 29),Z4720,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1987,Z5454,Z1987,Z1987⟩,⟨Z2755,Z6416,Z2755,Z2755⟩⟩,⟨⟨Z505,Z3883,Z7533,Z505⟩,⟨Z1424,(R (R Z4968 u12 12) u76 76),Z1424,Z1424⟩,⟨(R Z2214 u47 47),Z5708,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z2965,(R Z6610 u118 118),Z2965,Z2965⟩⟩,⟨⟨Z905,Z4130,(R (R (R Z7726 u64 64) u118 118) u128 128),Z905⟩,⟨(R u29 Z1568 29),(R (R Z5037 u12 12) u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u46 (R u45 Z2336 45) 46),Z5978,(R u46 (R u45 Z2336 45) 46),(R u46 (R u45 Z2336 45) 46)⟩,⟨Z3056,Z6796,Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3460,(R (R Z7026 u64 64) u128 128),(R u1 Z45 1)⟩,⟨(R u93 Z1082 93),Z4513,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1837,Z5373,Z1837,Z1837⟩,⟨(R u113 Z2616 113),Z6192,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u72 Z286 72),Z3725,(R (R Z7331 u64 64) u128 128),(R u72 Z286 72)⟩,⟨Z1335,(R (R Z4916 u12 12) u76 76),Z1335,Z1335⟩,⟨(R Z2053 u8 8),Z5499,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2815,Z6496,Z2815,Z2815⟩⟩,⟨⟨Z558,(R (R Z4063 u12 12) u76 76),(R (R Z7556 u64 64) u128 128),Z558⟩,⟨Z1457,(R (R Z4985 u12 12) u76 76),Z1457,Z1457⟩,⟨Z2239,(R Z5753 u103 103),Z2239,Z2239⟩,⟨Z2987,(R Z6654 u118 118),Z2987,Z2987⟩⟩,⟨⟨Z934,Z4206,Z7746,Z934⟩,⟨(R u80 Z1644 80),(R (R Z5053 u12 12) u76 76),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u80 Z2470 80),Z6014,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3092,Z6829,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3505,Z7093,(R u1 Z99 1)⟩,⟨Z1148,Z4584,Z1148,Z1148⟩,⟨Z1858,Z5389,Z1858,Z1858⟩,⟨Z2661,Z6238,Z2661,Z2661⟩⟩,⟨⟨(R u72 Z328 72),Z3797,(R (R Z7387 u64 64) u128 128),(R u72 Z328 72)⟩,⟨Z1359,(R (R Z4934 u12 12) u76 76),Z1359,Z1359⟩,⟨(R u109 Z2115 109),Z5555,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u24 Z2844 24),Z6542,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z724,(R (R Z4083 u12 12) u76 76),Z7606,Z724⟩,⟨(R u93 Z1493 93),(R (R Z5003 u12 12) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2268 u12 12),Z5798,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3006,(R (R Z6698 u64 64) u128 128),Z3006,Z3006⟩⟩,⟨⟨Z983,Z4306,Z7773,Z983⟩,⟨Z1736,Z5156,Z1736,Z1736⟩,⟨(R u113 Z2510 113),Z6058,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R (R (R Z3205 u110 110) u118 118) u128 128),Z6850,(R (R (R Z3205 u110 110) u118 118) u128 128),(R (R (R Z3205 u110 110) u118 118) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3321,(R (R Z6882 u64 64) u128 128),(R u1 Z11 1)⟩,⟨Z1004,Z4358,Z7813,Z1004⟩,⟨Z1799,Z5300,Z1799,Z1799⟩,⟨(R u49 Z2531 49),(R (R Z6098 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z164 u8 8),Z3615,Z7209,(R Z164 u8 8)⟩,⟨(R u24 Z1208 24),Z4664,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z1943,Z5422,Z1943,Z1943⟩,⟨(R u49 Z2682 49),Z6368,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3854,(R Z7517 u118 118),(R u65 Z441 65)⟩,⟨Z1408,(R (R Z4956 u12 12) u76 76),Z1408,Z1408⟩,⟨(R Z2184 u110 110),Z5636,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u113 Z2934 113),(R Z6584 u118 118),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4108 u12 12) u76 76),Z7703,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1534 93),(R (R Z5024 u12 12) u76 76),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2322 109),Z5864,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3043,Z6756,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3373,(R (R Z6958 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R Z1036 u88 88),Z4436,Z7840,(R Z1036 u88 88)⟩,⟨Z1825,Z5336,Z1825,Z1825⟩,⟨(R u49 Z2588 49),Z6148,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z247,Z3651,(R Z7284 u118 118),Z247⟩,⟨(R u93 Z1292 93),(R (R Z4904 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2030,Z5469,Z2030,Z2030⟩,⟨Z2792,Z6426,Z2792,Z2792⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z3899 u12 12) u76 76),Z7537,(R Z509 u76 76)⟩,⟨Z1435,(R (R Z4973 u12 12) u76 76),Z1435,Z1435⟩,⟨Z2223,Z5715,Z2223,Z2223⟩,⟨Z2970,Z6620,Z2970,Z2970⟩⟩,⟨⟨Z920,Z4144,(R (R Z7732 u64 64) u128 128),Z920⟩,⟨(R u93 Z1582 93),(R (R Z5041 u12 12) u76 76),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2409 109),Z5990,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3066,Z6802,Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3465,Z7054,(R u65 Z65 65)⟩,⟨Z1095,(R Z4522 u103 103),Z1095,Z1095⟩,⟨Z1846,Z5377,Z1846,Z1846⟩,⟨Z2642,Z6200,Z2642,Z2642⟩⟩,⟨⟨Z291,Z3756,Z7351,Z291⟩,⟨Z1344,(R (R Z4920 u12 12) u76 76),Z1344,Z1344⟩,⟨Z2067,Z5522,Z2067,Z2067⟩,⟨Z2822,Z6512,Z2822,Z2822⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4068 u12 12) u76 76),(R (R Z7563 u64 64) u128 128),(R Z562 u76 76)⟩,⟨(R Z1465 u76 76),(R (R Z4989 u12 12) u76 76),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨Z2243,Z5768,Z2243,Z2243⟩,⟨Z2991,Z6664,Z2991,Z2991⟩⟩,⟨⟨Z958,Z4256,(R (R Z7753 u64 64) u128 128),Z958⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5067,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2491 49),Z6024,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3099 u128 128),(R Z6834 u118 118),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3546,(R (R Z7136 u64 64) u128 128),(R u1 Z103 1)⟩,⟨(R u24 Z1158 24),Z4596,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1862,(R Z5394 u103 103),Z1862,Z1862⟩,⟨Z2665,Z6256,Z2665,Z2665⟩⟩,⟨⟨(R u72 Z334 72),Z3810,(R (R Z7396 u64 64) u128 128),(R u72 Z334 72)⟩,⟨Z1370,(R (R Z4939 u12 12) u76 76),Z1370,Z1370⟩,⟨(R u109 Z2128 109),(R Z5563 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2852,(R Z6550 u118 118),Z2852,Z2852⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4088 u12 12) u76 76),(R (R Z7617 u64 64) u128 128),(R u80 Z755 80)⟩,⟨(R u93 Z1497 93),(R (R Z5007 u12 12) u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2273,Z5812,Z2273,Z2273⟩,⟨Z3017,(R (R Z6708 u64 64) u128 128),Z3017,Z3017⟩⟩,⟨⟨Z988,Z4314,(R (R Z7781 u64 64) u128 128),Z988⟩,⟨Z1751,(R Z5170 u103 103),Z1751,Z1751⟩,⟨(R u113 Z2514 113),Z6066,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3211,Z6856,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3326,Z6903,(R u65 Z20 65)⟩,⟨(R u24 Z1008 24),Z4378,(R Z7818 u118 118),(R u24 Z1008 24)⟩,⟨(R Z1812 u103 103),Z5317,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2552 113),Z6118,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u72 Z173 72),Z3620,Z7240,(R u72 Z173 72)⟩,⟨(R u24 Z1216 24),Z4680,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z1963,Z5434,Z1963,Z1963⟩,⟨(R Z2731 u118 118),Z6386,(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z459,Z3861,Z7524,Z459⟩,⟨Z1412,(R (R Z4960 u12 12) u76 76),Z1412,Z1412⟩,⟨Z2189,(R Z5664 u103 103),Z2189,Z2189⟩,⟨Z2949,Z6592,Z2949,Z2949⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4114 u12 12) u76 76),Z7712,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1554 29),(R (R Z5028 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2326 109),Z5956,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3047,Z6766,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3384,(R Z7004 u118 118),(R u1 Z37 1)⟩,⟨(R Z1040 u88 88),Z4458,(R (R (R Z7848 u64 64) u118 118) u128 128),(R Z1040 u88 88)⟩,⟨Z1829,Z5345,Z1829,Z1829⟩,⟨(R u113 Z2602 113),Z6156,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3689,Z7310,(R Z270 u8 8)⟩,⟨Z1307,(R (R Z4908 u12 12) u76 76),Z1307,Z1307⟩,⟨Z2035,Z5476,Z2035,Z2035⟩,⟨Z2801,Z6434,Z2801,Z2801⟩⟩,⟨⟨Z524,(R (R Z4051 u12 12) u76 76),(R Z7547 u118 118),Z524⟩,⟨Z1441,(R (R Z4977 u12 12) u76 76),Z1441,Z1441⟩,⟨Z2230,(R Z5727 u103 103),Z2230,Z2230⟩,⟨Z2976,Z6630,Z2976,Z2976⟩⟩,⟨⟨Z924,(R Z4160 u103 103),(R Z7736 u118 118),Z924⟩,⟨(R u93 Z1592 93),(R (R Z5045 u12 12) u76 76),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2421 109),Z5998,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3075 u64 64),Z6808,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3491,Z7084,(R u65 Z69 65)⟩,⟨(R u24 Z1111 24),Z4550,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1850,Z5381,Z1850,Z1850⟩,⟨Z2649,Z6212,Z2649,Z2649⟩⟩,⟨⟨Z300,Z3764,Z7363,Z300⟩,⟨Z1348,(R (R Z4924 u12 12) u76 76),Z1348,Z1348⟩,⟨(R u72 Z2071 72),Z5528,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2835,Z6524,Z2835,Z2835⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4072 u12 12) u76 76),Z7582,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1485 93),(R (R Z4995 u12 12) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2248,Z5778,Z2248,Z2248⟩,⟨Z2995,(R Z6674 u118 118),Z2995,Z2995⟩⟩,⟨⟨Z967,Z4277,(R (R (R Z7762 u64 64) u118 118) u128 128),Z967⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5093,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2496 49),Z6032,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3103 u128 128),Z6841,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3574,(R Z7153 u118 118),(R u65 Z117 65)⟩,⟨Z1192,Z4612,Z1192,Z1192⟩,⟨Z1866,Z5403,Z1866,Z1866⟩,⟨Z2669,Z6272,Z2669,Z2669⟩⟩,⟨⟨(R u72 Z383 72),Z3816,Z7492,(R u72 Z383 72)⟩,⟨Z1383,(R (R Z4943 u12 12) u76 76),Z1383,Z1383⟩,⟨Z2150,Z5581,Z2150,Z2150⟩,⟨Z2872,Z6558,Z2872,Z2872⟩⟩,⟨⟨Z768,(R (R Z4094 u12 12) u76 76),(R (R Z7629 u64 64) u128 128),Z768⟩,⟨(R u29 Z1502 29),(R (R Z5011 u12 12) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2280,(R Z5831 u103 103),Z2280,Z2280⟩,⟨Z3028,(R (R Z6730 u64 64) u128 128),Z3028,Z3028⟩⟩,⟨⟨Z992,Z4326,(R (R (R Z7790 u64 64) u118 118) u128 128),Z992⟩,⟨Z1759,Z5181,Z1759,Z1759⟩,⟨(R u113 Z2518 113),Z6074,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R (R Z3237 u47 47) u61 61),Z6860,(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3339,Z6948,(R u65 Z24 65)⟩,⟨Z1019,(R Z4392 u103 103),(R Z7824 u118 118),Z1019⟩,⟨(R Z1817 u103 103),Z5321,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2574 u118 118),Z6130,(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨(R u72 Z186 72),Z3637,(R (R Z7256 u64 64) u128 128),(R u72 Z186 72)⟩,⟨(R u24 (R Z1227 u8 8) 24),Z4702,(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5442,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2748,Z6406,Z2748,Z2748⟩⟩,⟨⟨Z492,Z3875,Z7528,Z492⟩,⟨Z1417,(R (R Z4964 u12 12) u76 76),Z1417,Z1417⟩,⟨Z2209,(R Z5684 u103 103),Z2209,Z2209⟩,⟨Z2958,Z6602,Z2958,Z2958⟩⟩,⟨⟨Z894,(R (R Z4119 u12 12) u76 76),(R (R Z7717 u64 64) u128 128),Z894⟩,⟨(R u29 Z1564 29),(R (R (R Z5032 u12 12) u76 76) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u46 (R u45 Z2332 45) 46),Z5966,(R u46 (R u45 Z2332 45) 46),(R u46 (R u45 Z2332 45) 46)⟩,⟨Z3051,(R Z6774 u118 118),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3417,(R (R Z7015 u64 64) u128 128),(R u1 Z41 1)⟩,⟨Z1065,Z4476,Z1065,Z1065⟩,⟨Z1833,Z5357,Z1833,Z1833⟩,⟨(R u113 Z2612 113),(R (R Z6168 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3696,(R (R Z7319 u64 64) u128 128),(R u72 Z276 72)⟩,⟨Z1327,(R (R Z4912 u12 12) u76 76),Z1327,Z1327⟩,⟨Z2042,(R Z5482 u103 103),Z2042,Z2042⟩,⟨Z2805,Z6444,Z2805,Z2805⟩⟩,⟨⟨Z551,(R (R Z4056 u12 12) u76 76),(R Z7552 u118 118),Z551⟩,⟨Z1448,(R (R Z4981 u12 12) u76 76),Z1448,Z1448⟩,⟨Z2235,Z5743,Z2235,Z2235⟩,⟨Z2983,Z6644,Z2983,Z2983⟩⟩,⟨⟨Z930,Z4184,Z7742,Z930⟩,⟨Z1604,(R (R Z5049 u12 12) u76 76),Z1604,Z1604⟩,⟨(R u46 Z2446 46),Z6006,(R u46 Z2446 46),(R u46 Z2446 46)⟩,⟨Z3082,Z6812,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3498,Z7089,(R u1 Z89 1)⟩,⟨(R (R Z1144 u88 88) u118 118),Z4566,(R (R Z1144 u88 88) u118 118),(R (R Z1144 u88 88) u118 118)⟩,⟨Z1854,Z5385,Z1854,Z1854⟩,⟨Z2653,Z6222,Z2653,Z2653⟩⟩,⟨⟨(R Z322 u8 8),Z3774,(R (R Z7376 u64 64) u128 128),(R Z322 u8 8)⟩,⟨Z1355,(R (R Z4930 u12 12) u76 76),Z1355,Z1355⟩,⟨(R u72 Z2075 72),(R Z5543 u103 103),(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨(R Z2839 u103 103),Z6534,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u46 Z689 46),(R (R Z4078 u12 12) u76 76),(R (R Z7596 u64 64) u128 128),(R u46 Z689 46)⟩,⟨(R u93 Z1489 93),(R (R Z4999 u12 12) u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2256,Z5787,Z2256,Z2256⟩,⟨Z2999,(R (R (R Z6686 u64 64) u118 118) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z972,Z4294,Z7769,Z972⟩,⟨Z1730,Z5121,Z1730,Z1730⟩,⟨(R u113 Z2506 113),Z6040,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6845,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3582,(R (R Z7169 u64 64) u128 128),(R u65 Z127 65)⟩,⟨(R Z1197 u88 88),(R Z4628 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1870,Z5408,Z1870,Z1870⟩,⟨Z2673,Z6288,Z2673,Z2673⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3823,Z7497,(R u80 (R u72 Z390 72) 80)⟩,⟨Z1388,(R (R Z4948 u12 12) u76 76),Z1388,Z1388⟩,⟨Z2156,Z5595,Z2156,Z2156⟩,⟨(R (R (R Z2890 u88 88) u118 118) u128 128),(R (R Z6566 u64 64) u128 128),(R (R (R Z2890 u88 88) u118 118) u128 128),(R (R (R Z2890 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z4099 u12 12) u76 76),Z7691,(R u80 (R u72 Z811 72) 80)⟩,⟨(R u29 Z1507 29),(R (R Z5015 u12 12) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2291 u76 76),Z5841,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3032,Z6741,Z3032,Z3032⟩⟩,⟨⟨(R u24 Z996 24),Z4334,Z7797,(R u24 Z996 24)⟩,⟨Z1763,Z5198,Z1763,Z1763⟩,⟨(R u49 Z2523 49),(R Z6082 u118 118),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3259 u128 128),(R (R Z6868 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3318,(R (R (R Z6877 u64 64) u118 118) u128 128),(R u1 Z6 1)⟩,⟨(R u24 Z1001 24),Z4350,(R Z7808 u118 118),(R u24 Z1001 24)⟩,⟨Z1788,Z5248,Z1788,Z1788⟩,⟨(R u49 Z2528 49),Z6092,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z141,Z3596,Z7204,Z141⟩,⟨(R u24 Z1203 24),(R Z4648 u103 103),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1936,Z5414,Z1936,Z1936⟩,⟨Z2678,Z6362,Z2678,Z2678⟩⟩,⟨⟨Z406,Z3848,Z7513,Z406⟩,⟨Z1402,(R (R Z4953 u12 12) u76 76),Z1402,Z1402⟩,⟨Z2178,Z5621,Z2178,Z2178⟩,⟨(R u113 Z2921 113),Z6578,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z4105 u12 12) u76 76),Z7699,(R u80 (R u72 Z823 72) 80)⟩,⟨(R u93 Z1531 93),(R (R Z5020 u12 12) u76 76),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2319 109),Z5856,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3038,Z6751,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3357,Z6955,(R u65 Z29 65)⟩,⟨Z1030,Z4422,(R (R Z7832 u64 64) u128 128),Z1030⟩,⟨Z1822,Z5328,Z1822,Z1822⟩,⟨(R u49 Z2579 49),Z6140,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3645,(R Z7273 u118 118),(R u65 Z227 65)⟩,⟨(R u93 Z1281 93),Z4724,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1996,Z5459,Z1996,Z1996⟩,⟨Z2757,Z6418,Z2757,Z2757⟩⟩,⟨⟨(R Z506 u76 76),Z3884,(R Z7534 u118 118),(R Z506 u76 76)⟩,⟨Z1426,(R (R Z4969 u12 12) u76 76),Z1426,Z1426⟩,⟨Z2217,(R Z5709 u103 103),Z2217,Z2217⟩,⟨Z2967,(R Z6612 u118 118),Z2967,Z2967⟩⟩,⟨⟨Z906,Z4132,(R (R Z7729 u64 64) u128 128),Z906⟩,⟨(R u29 Z1569 29),(R (R Z5038 u12 12) u76 76),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u46 (R u45 Z2337 45) 46),Z5980,(R u46 (R u45 Z2337 45) 46),(R u46 (R u45 Z2337 45) 46)⟩,⟨Z3060,Z6797,Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3462,(R Z7028 u118 118),(R u65 Z62 65)⟩,⟨(R u93 Z1083 93),Z4515,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1838,(R Z5374 u103 103),Z1838,Z1838⟩,⟨(R u113 Z2617 113),Z6194,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u72 Z287 72),Z3726,Z7344,(R u72 Z287 72)⟩,⟨Z1336,(R (R Z4917 u12 12) u76 76),Z1336,Z1336⟩,⟨(R Z2054 u8 8),Z5500,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z2817,Z6500,Z2817,Z2817⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4064 u12 12) u76 76),(R Z7558 u118 118),(R Z559 u76 76)⟩,⟨(R Z1462 u76 76),(R (R Z4986 u12 12) u76 76),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2240,Z5754,Z2240,Z2240⟩,⟨Z2988,(R Z6656 u118 118),Z2988,Z2988⟩⟩,⟨⟨Z936,Z4210,(R (R Z7747 u64 64) u128 128),Z936⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z5054 u12 12) u76 76),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u80 Z2479 80),Z6016,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3093,Z6830,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3506,(R (R Z7094 u64 64) u128 128),(R u1 Z100 1)⟩,⟨(R u24 Z1149 24),Z4586,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1859,(R Z5391 u103 103),Z1859,Z1859⟩,⟨Z2662,Z6244,Z2662,Z2662⟩⟩,⟨⟨(R u72 Z329 72),Z3799,(R Z7389 u118 118),(R u72 Z329 72)⟩,⟨Z1360,(R (R Z4935 u12 12) u76 76),Z1360,Z1360⟩,⟨(R u109 Z2116 109),(R Z5560 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2846,Z6544,Z2846,Z2846⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z4084 u12 12) u76 76),(R Z7607 u118 118),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1494 93),(R (R (R Z5004 u12 12) u76 76) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2269,Z5799,Z2269,Z2269⟩,⟨Z3009,(R (R Z6700 u64 64) u128 128),Z3009,Z3009⟩⟩,⟨⟨Z984,Z4308,(R (R Z7775 u64 64) u128 128),Z984⟩,⟨Z1737,Z5163,Z1737,Z1737⟩,⟨(R u113 Z2511 113),Z6060,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R (R Z3207 u110 110) u128 128),(R Z6851 u118 118),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3323,(R (R Z6883 u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z1005,Z4362,(R (R Z7814 u64 64) u128 128),Z1005⟩,⟨Z1800,Z5306,Z1800,Z1800⟩,⟨(R u49 Z2532 49),(R (R Z6100 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z165 u12 12),Z3616,(R Z7210 u118 118),(R Z165 u12 12)⟩,⟨(R u24 Z1210 24),Z4668,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z1951,Z5426,Z1951,Z1951⟩,⟨(R (R Z2705 u37 37) u61 61),Z6374,(R (R Z2705 u37 37) u61 61),(R (R Z2705 u37 37) u61 61)⟩⟩,⟨⟨(R u65 Z446 65),Z3855,Z7518,(R u65 Z446 65)⟩,⟨Z1409,(R (R Z4957 u12 12) u76 76),Z1409,Z1409⟩,⟨(R Z2185 u110 110),Z5637,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z2942,Z6586,Z2942,Z2942⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4110 u12 12) u76 76),(R (R Z7704 u64 64) u128 128),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1535 93),(R (R Z5025 u12 12) u76 76),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2323 109),Z5869,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3044,(R Z6759 u118 118),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3375,(R (R Z6970 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R Z1037 u88 88),Z4442,(R (R Z7842 u64 64) u128 128),(R Z1037 u88 88)⟩,⟨Z1826,Z5340,Z1826,Z1826⟩,⟨(R u49 Z2589 49),(R Z6150 u118 118),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z265,Z3660,(R (R Z7291 u64 64) u128 128),Z265⟩,⟨(R u93 Z1293 93),(R (R Z4905 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2031,(R Z5473 u103 103),Z2031,Z2031⟩,⟨Z2795,Z6428,Z2795,Z2795⟩⟩,⟨⟨Z510,(R Z3942 u103 103),(R (R Z7538 u64 64) u128 128),Z510⟩,⟨(R Z1437 u12 12),(R (R Z4974 u12 12) u76 76),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨Z2224,Z5716,Z2224,Z2224⟩,⟨Z2972,Z6624,Z2972,Z2972⟩⟩,⟨⟨Z921,Z4148,Z7733,Z921⟩,⟨(R u93 Z1583 93),(R (R Z5042 u12 12) u76 76),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2411 109),Z5992,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3067,Z6803,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3467,Z7057,(R u65 Z66 65)⟩,⟨(R u24 Z1107 24),Z4534,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1847,Z5378,Z1847,Z1847⟩,⟨Z2644,Z6204,Z2644,Z2644⟩⟩,⟨⟨Z292,Z3758,(R (R Z7352 u64 64) u128 128),Z292⟩,⟨Z1345,(R (R Z4921 u12 12) u76 76),Z1345,Z1345⟩,⟨Z2068,(R Z5524 u103 103),Z2068,Z2068⟩,⟨Z2828,(R Z6516 u118 118),Z2828,Z2828⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4069 u12 12) u76 76),(R (R Z7565 u64 64) u128 128),(R Z563 u76 76)⟩,⟨(R u29 Z1473 29),(R (R Z4991 u12 12) u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2244,Z5770,Z2244,Z2244⟩,⟨Z2992,Z6668,Z2992,Z2992⟩⟩,⟨⟨Z959,Z4266,(R Z7754 u118 118),Z959⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5071,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2492 49),(R (R Z6026 u64 64) u128 128),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3100 u128 128),(R (R Z6838 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3547,(R (R Z7144 u64 64) u128 128),(R u1 Z104 1)⟩,⟨Z1167,Z4602,Z1167,Z1167⟩,⟨Z1863,Z5399,Z1863,Z1863⟩,⟨Z2666,Z6260,Z2666,Z2666⟩⟩,⟨⟨(R Z352 u103 103),Z3811,(R (R Z7397 u64 64) u128 128),(R Z352 u103 103)⟩,⟨Z1380,(R (R Z4940 u12 12) u76 76),Z1380,Z1380⟩,⟨Z2133,Z5568,Z2133,Z2133⟩,⟨(R u24 Z2853 24),(R Z6552 u118 118),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u80 Z757 80),(R (R (R Z4090 u12 12) u76 76) u103 103),(R Z7618 u118 118),(R u80 Z757 80)⟩,⟨(R u93 Z1498 93),(R (R Z5008 u12 12) u76 76),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2274,(R Z5819 u103 103),Z2274,Z2274⟩,⟨Z3018,(R (R Z6712 u64 64) u128 128),Z3018,Z3018⟩⟩,⟨⟨Z989,Z4316,(R Z7782 u118 118),Z989⟩,⟨Z1755,Z5176,Z1755,Z1755⟩,⟨(R u113 Z2515 113),Z6068,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6857,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3328,Z6918,(R u65 Z21 65)⟩,⟨Z1009,Z4382,Z7820,Z1009⟩,⟨(R Z1813 u103 103),Z5318,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2556 113),Z6120,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u72 Z174 72),Z3632,(R Z7243 u118 118),(R u72 Z174 72)⟩,⟨(R u24 Z1219 24),Z4684,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5437,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2736,Z6394,Z2736,Z2736⟩⟩,⟨⟨Z478,Z3866,Z7525,Z478⟩,⟨Z1413,(R (R Z4961 u12 12) u76 76),Z1413,Z1413⟩,⟨Z2197,Z5666,Z2197,Z2197⟩,⟨Z2952,Z6596,Z2952,Z2952⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4115 u12 12) u76 76),(R Z7713 u118 118),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1555 29),(R (R (R Z5029 u12 12) u76 76) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R u109 Z2328 109) u110 110),Z5960,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3048,Z6770,Z3048,Z3048⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3385,(R (R Z7008 u64 64) u128 128),(R u1 Z38 1)⟩,⟨(R Z1041 u88 88),Z4460,(R (R Z7850 u64 64) u128 128),(R Z1041 u88 88)⟩,⟨Z1830,Z5349,Z1830,Z1830⟩,⟨(R u113 Z2603 113),Z6160,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z272,Z3690,Z7311,Z272⟩,⟨Z1321,(R (R Z4909 u12 12) u76 76),Z1321,Z1321⟩,⟨Z2036,Z5477,Z2036,Z2036⟩,⟨Z2802,Z6436,Z2802,Z2802⟩⟩,⟨⟨Z528,(R (R Z4052 u12 12) u76 76),Z7548,Z528⟩,⟨Z1443,(R (R Z4978 u12 12) u76 76),Z1443,Z1443⟩,⟨Z2232,(R Z5728 u103 103),Z2232,Z2232⟩,⟨Z2978,Z6632,Z2978,Z2978⟩⟩,⟨⟨Z925,Z4168,Z7738,Z925⟩,⟨(R u93 Z1593 93),(R (R Z5046 u12 12) u76 76),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2424 109),Z6000,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3078 u64 64),Z6809,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3493,Z7085,(R u65 Z70 65)⟩,⟨Z1114,Z4556,Z1114,Z1114⟩,⟨Z1851,(R Z5382 u103 103),Z1851,Z1851⟩,⟨Z2650,(R Z6214 u118 118),Z2650,Z2650⟩⟩,⟨⟨Z314,Z3765,(R (R Z7369 u64 64) u128 128),Z314⟩,⟨Z1349,(R (R Z4926 u12 12) u76 76),Z1349,Z1349⟩,⟨(R u72 Z2072 72),Z5529,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨(R Z2836 u103 103),Z6528,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4074 u12 12) u76 76),(R (R Z7587 u64 64) u128 128),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1486 93),(R (R Z4996 u12 12) u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2250,Z5779,Z2250,Z2250⟩,⟨Z2996,(R Z6676 u118 118),Z2996,Z2996⟩⟩,⟨⟨Z968,Z4280,(R (R Z7765 u64 64) u128 128),Z968⟩,⟨Z1712,Z5097,Z1712,Z1712⟩,⟨(R u49 Z2497 49),Z6034,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3104 u128 128),Z6842,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3575,(R (R Z7157 u64 64) u128 128),(R u65 Z118 65)⟩,⟨Z1193,Z4616,Z1193,Z1193⟩,⟨Z1867,Z5404,Z1867,Z1867⟩,⟨Z2670,(R Z6276 u118 118),Z2670,Z2670⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3817,Z7494,(R u80 (R u72 Z384 72) 80)⟩,⟨Z1384,(R (R Z4945 u12 12) u76 76),Z1384,Z1384⟩,⟨Z2151,Z5582,Z2151,Z2151⟩,⟨(R (R Z2887 u118 118) u128 128),Z6560,(R (R Z2887 u118 118) u128 128),(R (R Z2887 u118 118) u128 128)⟩⟩,⟨⟨Z776,(R (R Z4095 u12 12) u76 76),(R (R Z7631 u64 64) u128 128),Z776⟩,⟨(R u29 Z1503 29),(R (R Z5012 u12 12) u76 76),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2282,(R Z5834 u103 103),Z2282,Z2282⟩,⟨Z3029,Z6734,Z3029,Z3029⟩⟩,⟨⟨Z993,Z4330,(R (R Z7793 u64 64) u128 128),Z993⟩,⟨Z1760,Z5186,Z1760,Z1760⟩,⟨(R u113 Z2519 113),Z6076,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3254,(R (R Z6862 u64 64) u128 128),Z3254,Z3254⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3351,Z6949,(R u65 Z25 65)⟩,⟨Z1023,Z4402,(R (R (R Z7826 u64 64) u118 118) u128 128),Z1023⟩,⟨Z1818,Z5322,Z1818,Z1818⟩,⟨Z2575,Z6132,Z2575,Z2575⟩⟩,⟨⟨(R Z191 u76 76),Z3639,Z7257,(R Z191 u76 76)⟩,⟨Z1254,Z4709,Z1254,Z1254⟩,⟨(R (R Z1976 u110 110) u118 118),Z5444,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2749,Z6408,Z2749,Z2749⟩⟩,⟨⟨Z502,Z3880,Z7529,Z502⟩,⟨Z1418,(R (R Z4965 u12 12) u76 76),Z1418,Z1418⟩,⟨(R (R Z2210 u41 41) u47 47),Z5695,(R (R Z2210 u41 41) u47 47),(R (R Z2210 u41 41) u47 47)⟩,⟨Z2959,Z6604,Z2959,Z2959⟩⟩,⟨⟨Z900,(R (R Z4120 u12 12) u76 76),Z7720,Z900⟩,⟨(R u29 Z1565 29),(R (R (R Z5033 u12 12) u76 76) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u46 (R u45 Z2333 45) 46),Z5968,(R u46 (R u45 Z2333 45) 46),(R u46 (R u45 Z2333 45) 46)⟩,⟨Z3052,(R (R Z6778 u64 64) u128 128),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3422,(R Z7017 u118 118),(R u1 Z42 1)⟩,⟨(R u93 Z1070 93),Z4492,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1834,Z5360,Z1834,Z1834⟩,⟨(R u113 Z2613 113),Z6172,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u72 Z277 72),Z3719,Z7321,(R u72 Z277 72)⟩,⟨Z1328,(R (R (R Z4913 u12 12) u76 76) u103 103),Z1328,Z1328⟩,⟨Z2044,(R Z5484 u103 103),Z2044,Z2044⟩,⟨Z2807,(R (R Z6446 u64 64) u128 128),Z2807,Z2807⟩⟩,⟨⟨Z554,(R (R Z4058 u12 12) u76 76),Z7553,Z554⟩,⟨Z1450,(R (R Z4982 u12 12) u76 76),Z1450,Z1450⟩,⟨Z2236,Z5746,Z2236,Z2236⟩,⟨Z2984,Z6648,Z2984,Z2984⟩⟩,⟨⟨Z931,Z4188,(R Z7743 u118 118),Z931⟩,⟨Z1606,(R (R Z5050 u12 12) u76 76),Z1606,Z1606⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z6008,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3086,(R Z6813 u118 118),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3500,(R Z7090 u118 118),(R u1 Z90 1)⟩,⟨(R (R Z1145 u88 88) u118 118),Z4576,(R (R Z1145 u88 88) u118 118),(R (R Z1145 u88 88) u118 118)⟩,⟨Z1855,Z5386,Z1855,Z1855⟩,⟨Z2654,Z6224,Z2654,Z2654⟩⟩,⟨⟨(R Z323 u8 8),Z3793,(R Z7378 u118 118),(R Z323 u8 8)⟩,⟨Z1356,(R (R Z4931 u12 12) u76 76),Z1356,Z1356⟩,⟨(R u72 Z2076 72),Z5546,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2840,Z6536,Z2840,Z2840⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4079 u12 12) u76 76),Z7597,(R u80 Z708 80)⟩,⟨(R u93 Z1490 93),(R (R Z5000 u12 12) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2259,(R Z5791 u103 103),Z2259,Z2259⟩,⟨Z3000,(R (R (R Z6688 u64 64) u118 118) u128 128),Z3000,Z3000⟩⟩,⟨⟨Z979,Z4297,Z7770,Z979⟩,⟨Z1733,(R Z5140 u103 103),Z1733,Z1733⟩,⟨(R u113 Z2507 113),Z6046,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6847 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3585,(R (R Z7171 u64 64) u128 128),(R u65 Z128 65)⟩,⟨(R Z1198 u88 88),(R Z4633 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z1905 109),Z5409,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2674,(R (R Z6290 u64 64) u128 128),Z2674,Z2674⟩⟩,⟨⟨(R u72 Z392 72),Z3830,Z7498,(R u72 Z392 72)⟩,⟨Z1391,(R (R Z4949 u12 12) u76 76),Z1391,Z1391⟩,⟨Z2164,Z5598,Z2164,Z2164⟩,⟨(R (R Z2891 u88 88) u128 128),(R (R Z6568 u64 64) u128 128),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z4100 u12 12) u76 76),(R Z7692 u118 118),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u93 Z1527 93),(R (R Z5016 u12 12) u76 76),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2292 u76 76),Z5846,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3033,(R Z6743 u118 118),Z3033,Z3033⟩⟩,⟨⟨Z997,Z4336,(R Z7798 u118 118),Z997⟩,⟨Z1765,Z5202,Z1765,Z1765⟩,⟨(R u49 Z2524 49),(R Z6084 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3260 u128 128),(R Z6869 u118 118),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38998 ok38998)
