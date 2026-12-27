import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s17849 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14362001472) (lf 57349) (lf 57349)) (node (lf 117111747322053) (lf 891820483728162884) (lf 117111747322053) (lf 117111747322053)) (lf 1892455) (lf 3490125)) (node (node (lf 900799099506311300) (lf 123153624596524) (lf 900799099506311300) (lf 900799099506311300)) (lf 1663115) (lf 1957999) (lf 3539325)) (node (node (lf 122056462221454) (lf 972852292208951304) (lf 122056462221454) (lf 122056462221454)) (lf 65426915254295) (lf 140204310421719) (lf 17046986878)) (node (node (lf 64324987412517) (lf 129753378816036) (lf 64324987412517) (lf 64324987412517)) (lf 8523620447) (lf 3326217) (lf 10603724830))) (node (node (node (lf 1597575) (lf 123158993305676) (lf 1597575) (lf 1597575)) (node (lf 14430052551) (lf 1153051260267364422) (lf 14430052551) (lf 14430052551)) (lf 16577847527) (lf 3359067)) (node (node (lf 25840603750411) (lf 112158508154944) (lf 25840603750411) (lf 25840603750411)) (lf 14966907023) (lf 16040911023) (lf 918841536031588368)) (node (node (lf 125355399856260) (lf 891802890870751244) (lf 125355399856260) (lf 125355399856260)) (lf 135804116164759) (lf 66528440164409) (lf 112155286855732)) (node (node (lf 1107986675685179542) (lf 1153056755543883812) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 53332555800657) (lf 3408159) (lf 11275305000))) (node (node (node (lf 1006706695) (lf 15033368672) (lf 1006706695) (lf 1006706695)) (lf 48933703852101) (lf 108807751488355205353373736) (lf 3178857)) (node (node (lf 44531361898509) (lf 1008923972597448790) (lf 44531361898509) (lf 44531361898509)) (lf 62128917192721) (lf 140753663541480) (lf 12215148598)) (node (node (lf 57727112241189) (lf 101164599672846) (lf 57727112241189) (lf 57727112241189)) (lf 66526963769429) (lf 14093884496544365527102) (lf 139651063988348)) (node (node (lf 516139) (lf 17181376568) (lf 516139) (lf 516139)) (lf 942147) (lf 3506477) (lf 109962840309806))) (node (node (node (lf 13355835527) (lf 8265105202209998159902) (lf 13355835527) (lf 13355835527)) (lf 128106595147913) (lf 68727060930667) (lf 3211639)) (node (node (lf 47832447049751) (lf 108860778528776) (lf 47832447049751) (lf 47832447049751)) (lf 48933972254741) (lf 134706416615636) (lf 14362632278)) (node (node (lf 1044936279962452104) (lf 7969822184643240591382) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 761939) (lf 3219847) (lf 6198817656675055681552)) (node (node (lf 175926223028280) (lf 17181802604) (lf 175926223028280) (lf 175926223028280)) (lf 1876069) (lf 3195205) (lf 16107044916)))) (node (node (node (node (lf 548871) (lf 1015872) (lf 548871) (lf 548871)) (node (lf 117111747289221) (lf 972885277557784644) (lf 117111747289221) (lf 117111747289221)) (lf 7047274535) (lf 3244369)) (node (node (lf 1006739467) (lf 7527172397661583638574) (lf 1006739467) (lf 1006739467)) (lf 100344827939109294114947140) (lf 13503521126143666995246) (lf 3441023)) (node (node (lf 1843345) (lf 1153049057083326472) (lf 1843345) (lf 1843345)) (lf 103366625961301253300994070) (lf 140204310192311) (lf 819741998096760862)) (node (node (lf 31339772698647) (lf 17181212708) (lf 31339772698647) (lf 31339772698647)) (lf 8523603999) (lf 3162383) (lf 117658348077086))) (node (node (node (lf 7158066364012550996100) (lf 139651667968076) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486466154191170060422) (lf 140751984590928) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16577781927) (lf 3539291)) (node (node (lf 9731956875) (lf 117655797940288) (lf 9731956875) (lf 9731956875)) (lf 130855441318030) (lf 62129856946257) (lf 79172890812432)) (node (node (lf 88859811084653856798556166) (lf 1107975676205760524) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 8191327264458147414166) (lf 66527500640313) (lf 112163272884288)) (node (node (lf 66524279136309) (lf 127554489745446) (lf 66524279136309) (lf 66524279136309)) (lf 1585320401457348688) (lf 3522847) (lf 524332))) (node (node (node (lf 1543626759) (lf 16107143280) (lf 1543626759) (lf 1543626759)) (lf 48933166948361) (lf 132506789159081) (lf 3309929)) (node (node (lf 1225023080250834952) (lf 123153624793184) (lf 1225023080250834952) (lf 1225023080250834952)) (lf 12396716473473078722576) (lf 16577896691) (lf 1597504)) (node (node (lf 31338833158153) (lf 11140382740) (lf 31338833158153) (lf 31338833158153)) (lf 12691792317210438565960) (lf 1153061708850118878) (lf 9664102416)) (node (node (lf 11585104751532353863706) (lf 127556503011396) (lf 11585104751532353863706) (lf 11585104751532353863706)) (lf 1990885) (lf 3359031) (lf 123156980039726))) (node (node (node (lf 40134926016521) (lf 783718702192640040) (lf 40134926016521) (lf 40134926016521)) (lf 128107668906121) (lf 68727060930637) (lf 3342711)) (node (node (lf 118208171532423) (lf 130851011411976) (lf 118208171532423) (lf 118208171532423)) (lf 102762089264516544363790356) (lf 2023543) (lf 15033172035)) (node (node (lf 1351139264859242508) (lf 1153049058022850582) (lf 1351139264859242508) (lf 1351139264859242508)) (lf 1827027) (lf 3375365) (lf 7822176171160722800656)) (node (node (lf 581699) (lf 1153029269094957112) (lf 581699) (lf 581699)) (lf 7852630117) (lf 3342661) (lf 12214337590)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117661166649416) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412670170696942895236) (lf 1153040265016705092) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7986798663) (lf 3359063)) (node (node (lf 42334217707533) (lf 1008901982364893230) (lf 42334217707533) (lf 42334217707533)) (lf 130305886871749) (lf 16175194343) (lf 10939924496)) (node (node (lf 352291) (lf 738668406630367244) (lf 352291) (lf 352291)) (lf 119311441748119) (lf 1144050111280234678) (lf 918821190502998046)) (node (node (lf 93696104730989123407855654) (lf 9076680879959936892964) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1827031) (lf 3490065) (lf 10604216350))) (node (node (node (lf 1409392645) (lf 14228095060) (lf 1409392645) (lf 1409392645)) (node (lf 57729259987013) (lf 140753998102608) (lf 57729259987013) (lf 57729259987013)) (lf 66528037642343) (lf 3440993)) (node (node (lf 11745239183) (lf 1008918475039309900) (lf 11745239183) (lf 11745239183)) (lf 62127843418185) (lf 1657386792662138960) (lf 13087522846)) (node (node (lf 127005875364007) (lf 16375513100) (lf 127005875364007) (lf 127005875364007)) (lf 9076798001593970114710) (lf 1040507) (lf 1080976073842098252)) (node (node (lf 35737953542185) (lf 107764488110136) (lf 35737953542185) (lf 35737953542185)) (lf 17248821471) (lf 3162407) (lf 14362001452))) (node (node (node (lf 4764917767) (lf 17046683772) (lf 4764917767) (lf 4764917767)) (lf 57729796874249) (lf 1080992019110232232) (lf 3285391)) (node (node (lf 1543675923) (lf 140746615259144) (lf 1543675923) (lf 1543675923)) (lf 16309199059) (lf 68727329415221) (lf 13423370312)) (node (node (lf 101716168335497) (lf 90170020102166) (lf 101716168335497) (lf 101716168335497)) (lf 119311441764553) (lf 141304358904033) (lf 112159850332176)) (node (node (lf 8523358271) (lf 127556637229126) (lf 8523358271) (lf 8523358271)) (lf 1990887) (lf 3375425) (lf 139649654702126))) (node (node (node (lf 9740205152083120300038) (lf 7527172394363048755240) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1044953874296258696) (lf 68726792233005) (lf 3187075)) (node (node (lf 963870386419851410) (lf 882780299124572168) (lf 963870386419851410) (lf 963870386419851410)) (lf 1098997070630109380) (lf 69826975260759) (lf 16107044931)) (node (node (lf 11142328850567594852366) (lf 9076545771971115532324) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 6510321749) (lf 3514795) (lf 7527055287578597376016)) (node (node (lf 1630403) (lf 140749837041720) (lf 1630403) (lf 1630403)) (lf 15906709733) (lf 3260743) (lf 123157516910646)))) (node (node (node (node (lf 1335429) (lf 13422788680) (lf 1335429) (lf 1335429)) (node (lf 12027664485213765386246) (lf 140750776565830) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 16040927463) (lf 3178841)) (node (node (lf 1171471) (lf 1080987063388209204) (lf 1171471) (lf 1171471)) (lf 15839371460) (lf 16175194287) (lf 79169334018064)) (node (node (lf 29140078370853) (lf 747687700647411724) (lf 29140078370853) (lf 29140078370853)) (lf 119311441649815) (lf 66528440393817) (lf 1144021518340046878)) (node (node (lf 135801968320663) (lf 1153030367264423972) (lf 135801968320663) (lf 135801968320663)) (lf 1826975) (lf 3277079) (lf 11274813480))) (node (node (node (lf 78582687194285503361908741) (lf 14362280022) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 44535120453641) (lf 1153055659521900632) (lf 44535120453641) (lf 44535120453641)) (lf 108807751488355205487820840) (lf 3195235)) (node (node (lf 11745222791) (lf 1008922872817385556) (lf 11745222791) (lf 11745222791)) (lf 62127843418129) (lf 141303419363561) (lf 548908)) (node (node (lf 8486322024707295297670) (lf 90169483231246) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 53332287348809) (lf 2089087) (lf 1008923970718318659)) (node (node (lf 1515702) (lf 127555697705016) (lf 1515702) (lf 1515702)) (lf 942181) (lf 3326247) (lf 1015852))) (node (node (node (lf 11208302727) (lf 756691607138664478) (lf 11208302727) (lf 11208302727)) (lf 128106595147973) (lf 16040960235) (lf 3457393)) (node (node (lf 1237015) (lf 91268592222216) (lf 1237015) (lf 1237015)) (lf 16309182611) (lf 68727329300565) (lf 13691805772)) (node (node (lf 828755251310133384) (lf 101165136543766) (lf 828755251310133384) (lf 828755251310133384)) (lf 119311374647496) (lf 141304291786976) (lf 131951059927056)) (node (node (lf 4228243487) (lf 16375513168) (lf 4228243487) (lf 4228243487)) (lf 1925315) (lf 3506497) (lf 13690830900))) (node (node (node (lf 110510650499205) (lf 123151745187884) (lf 110510650499205) (lf 110510650499205)) (lf 1679563) (lf 131957302051044) (lf 3416479)) (node (node (lf 1302559) (lf 891787498379329544) (lf 1302559) (lf 1302559)) (lf 1761367) (lf 113039213253971786519593014) (lf 1597560)) (node (node (lf 15973343374) (lf 108862657576996) (lf 15973343374) (lf 15973343374)) (lf 8389369941) (lf 3211529) (lf 10603560990)) (node (node (lf 97926681115943860034904130) (lf 9003056044246666379320) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 15906676933) (lf 3244363) (lf 139650191573046))))) (node (node (node (node (node (lf 90117) (lf 15033172032) (lf 90117) (lf 90117)) (node (lf 125907840344261) (lf 7969885260326791331908) (lf 125907840344261) (lf 125907840344261)) (lf 7449944167) (lf 3539277)) (node (node (lf 900812293645844612) (lf 139646433427500) (lf 900812293645844612) (lf 900812293645844612)) (lf 1679437) (lf 69826572574827) (lf 3359103)) (node (node (lf 1302673) (lf 1044909887320621064) (lf 1302673) (lf 1302673)) (lf 65426781003799) (lf 140204310421687) (lf 17046683715)) (node (node (lf 64324987412501) (lf 130852890460196) (lf 64324987412501) (lf 64324987412501)) (lf 6510338079) (lf 3195149) (lf 109961766567966))) (node (node (node (lf 1204363) (lf 131955086458956) (lf 1204363) (lf 1204363)) (node (lf 15503794375) (lf 1153055658313941062) (lf 15503794375) (lf 15503794375)) (lf 16040911047) (lf 3391835)) (node (node (lf 9961376916589078724614) (lf 963886874261880896) (lf 9961376916589078724614) (lf 9961376916589078724614)) (lf 16040648847) (lf 17114718383) (lf 954842291477438480)) (node (node (lf 1368103) (lf 972867685371379724) (lf 1368103) (lf 1368103)) (lf 122609976533143) (lf 66528306077785) (lf 116553870237748)) (node (node (lf 135252212498582) (lf 101166210285606) (lf 135252212498582) (lf 135252212498582)) (lf 12986944728738600517712) (lf 3440927) (lf 11677319212))) (node (node (node (lf 1543577607) (lf 15033401440) (lf 1543577607) (lf 1543577607)) (lf 57729796874309) (lf 132506789404873) (lf 3211625)) (node (node (lf 44531361898505) (lf 1080981566367072342) (lf 44531361898505) (lf 44531361898505)) (lf 12396716473473078755400) (lf 140753663525096) (lf 12214362166)) (node (node (lf 31338833174537) (lf 17181032462) (lf 31338833174537) (lf 31338833174537)) (lf 66526426865737) (lf 115457101795695841518534718) (lf 86871082516496)) (node (node (lf 516123) (lf 108864805060676) (lf 516123) (lf 516123)) (lf 106994141370981130044981282) (lf 3522861) (lf 112161863598126))) (node (node (node (lf 11208417415) (lf 86869741076510) (lf 11208417415) (lf 11208417415)) (lf 128107668906181) (lf 68726792478797) (lf 3252619)) (node (node (lf 10256632915856606773254) (lf 9127460872) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 64327403610133) (lf 16443654372) (lf 14362001475)) (node (node (lf 3154485291) (lf 9076626829067826954262) (lf 3154485291) (lf 3154485291)) (lf 761931) (lf 3293443) (lf 756683906530738192)) (node (node (lf 21475369022) (lf 17181818990) (lf 21475369022) (lf 21475369022)) (lf 7315726437) (lf 3227973) (lf 983092)))) (node (node (node (node (lf 155659) (lf 17046683712) (lf 155659) (lf 155659)) (node (lf 8412670172896167502018) (lf 1044942872669454404) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7986864231) (lf 3293521)) (node (node (lf 5033287691) (lf 918829989817319470) (lf 5033287691) (lf 5033287691)) (lf 100344827885064449117683724) (lf 13503584176538450182190) (lf 3473791)) (node (node (lf 15033680016) (lf 1153051256106614792) (lf 15033680016) (lf 15033680016)) (lf 103367511432038939215151126) (lf 135805189939383) (lf 86865915412510)) (node (node (lf 65424767508519) (lf 7305793448880598712356) (lf 65424767508519) (lf 65424767508519)) (lf 15101321431) (lf 3211535) (lf 123155906297886))) (node (node (node (lf 1089541) (lf 123159530176596) (lf 1089541) (lf 1089541)) (node (lf 1646665) (lf 140753058463824) (lf 1646665) (lf 1646665)) (lf 15503777959) (lf 3318163)) (node (node (lf 9731956871) (lf 8265096220299510841420) (lf 9731956871) (lf 9731956871)) (lf 130856783528078) (lf 62129856913489) (lf 79173159247888)) (node (node (lf 88859811120682653817520134) (lf 655372) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 9076798002144061571222) (lf 13872496543863466033208) (lf 117653516083264)) (node (node (lf 35737953558569) (lf 135251071254566) (lf 35737953558569) (lf 35737953558569)) (lf 1585320401457315920) (lf 3178789) (lf 13422362668))) (node (node (node (lf 2617368583) (lf 139654083887216) (lf 2617368583) (lf 2617368583)) (lf 57729259970569) (lf 1080992019110461640) (lf 3244397)) (node (node (lf 9731956873) (lf 90162369617932) (lf 9731956873) (lf 9731956873)) (lf 101553901350691461164236816) (lf 16443662547) (lf 13422362659)) (node (node (lf 57728185999397) (lf 2097172) (lf 57728185999397) (lf 57728185999397)) (lf 12691900407449987498056) (lf 140754603131102) (lf 100065222246416)) (node (node (lf 4362592311) (lf 17181474884) (lf 4362592311) (lf 4362592311)) (lf 1876163) (lf 3359035) (lf 131953073193006))) (node (node (node (lf 9740061023700435124228) (lf 954855485616947240) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1044953874296258756) (lf 68727060930605) (lf 3424633)) (node (node (lf 118209782210711) (lf 134149546344456) (lf 118209782210711) (lf 118209782210711)) (lf 119311307530437) (lf 69827109511255) (lf 15033983072)) (node (node (lf 1433647) (lf 91270471270436) (lf 1433647) (lf 1433647)) (lf 1827019) (lf 3416479) (lf 756683910288834576)) (node (node (lf 614467) (lf 7969885253729721565240) (lf 614467) (lf 614467)) (lf 7315693637) (lf 3162439) (lf 109963377180726)))) (node (node (node (node (lf 1106053) (lf 123158724870216) (lf 1106053) (lf 1106053)) (node (lf 8412670172895966150788) (lf 1153049061109858372) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7986798631) (lf 3408215)) (node (node (lf 9887797105876965343236) (lf 1008906378532012084) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 129756131049668) (lf 132507192058031) (lf 9664225296)) (node (node (lf 417827) (lf 90162369560588) (lf 417827) (lf 417827)) (lf 122610110881991) (lf 1112522164304265398) (lf 954849988058832926)) (node (node (lf 101717107859607) (lf 1153029267752779812) (lf 101717107859607) (lf 101717107859607)) (lf 17114587351) (lf 3195157) (lf 139648580960286))) (node (node (node (lf 4630618117) (lf 139652204838996) (lf 4630618117) (lf 4630618117)) (node (lf 40136939708425) (lf 9003056061838852423768) (lf 40136939708425) (lf 40136939708425)) (lf 66528037642313) (lf 3490145)) (node (node (lf 10671480971) (lf 8855401042256591503444) (lf 10671480971) (lf 10671480971)) (lf 44535388905489) (lf 1657386792527921232) (lf 11275624488)) (node (node (lf 6715398561535624495238) (lf 2097164) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1777753) (lf 1711436586065756268) (lf 112163273277516)) (node (node (lf 66524816023605) (lf 108863999754296) (lf 66524816023605) (lf 66524816023605)) (lf 17248821465) (lf 3227943) (lf 15033172012))) (node (node (node (lf 4765048839) (lf 6420223629252828135454) (lf 4765048839) (lf 4765048839)) (lf 57730333745161) (lf 1080992018976014504) (lf 3342703)) (node (node (lf 5570224147) (lf 1153003977105915912) (lf 5570224147) (lf 5570224147)) (lf 14295916691) (lf 68727597867093) (lf 13690830883)) (node (node (lf 128105521160359) (lf 7231862349700968775702) (lf 128105521160359) (lf 128105521160359)) (lf 123709622509769) (lf 141304291786976) (lf 116557896908816)) (node (node (lf 4228309039) (lf 17181491270) (lf 4228309039) (lf 4228309039)) (lf 1892547) (lf 3408193) (lf 12214255668))) (node (node (node (lf 9740205152083120300036) (lf 9371900844932887904296) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 1044953874296242312) (lf 110016382146554406048989228) (lf 3219847)) (node (node (lf 963870385950048390) (lf 7969876220142187741192) (lf 963870385950048390) (lf 963870385950048390)) (lf 118761551708356) (lf 69826975260727) (lf 983075)) (node (node (lf 131403384938639) (lf 1153012775078117412) (lf 131403384938639) (lf 131403384938639)) (lf 6510321741) (lf 3547567) (lf 9371729694952907980816)) (node (node (lf 1663171) (lf 8560262128882793775160) (lf 1663171) (lf 1663171)) (lf 16443580645) (lf 3293511) (lf 131953610063926)))) (node (node (node (node (lf 1597573) (lf 139651399532616) (lf 1597573) (lf 1597573)) (node (lf 12027736542807803314182) (lf 8560262136579375169606) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16577798375) (lf 3211609)) (node (node (lf 17043571204107) (lf 123153356161076) (lf 17043571204107) (lf 17043571204107)) (lf 16040681671) (lf 17114718443) (lf 900799095143686160)) (node (node (lf 88255274414891845003001860) (lf 11006148620) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 135804250415255) (lf 66528440393785) (lf 918841538044854318)) (node (node (lf 101167352037526) (lf 8560262117887677497380) (lf 101167352037526) (lf 101167352037526)) (lf 17114587295) (lf 3293463) (lf 116559507521576))) (node (node (node (lf 11074084997) (lf 14362312790) (lf 11074084997) (lf 11074084997)) (node (lf 57730333745223) (lf 9076897090125446414440) (lf 57730333745223) (lf 57730333745223)) (lf 108807456308923179341512744) (lf 3228003)) (node (node (lf 11745353871) (lf 1008922873085821012) (lf 11745353871) (lf 11745353871)) (lf 62128917192777) (lf 141303419347177) (lf 11677491246)) (node (node (lf 1384489) (lf 7231862345302922264590) (lf 1384489) (lf 1384489)) (lf 66526963769431) (lf 14093884496544902529118) (lf 117655797940291)) (node (node (lf 12416630952) (lf 129754720993336) (lf 12416630952) (lf 12416630952)) (lf 942183) (lf 3375405) (lf 17046683692))) (node (node (node (lf 13355786375) (lf 86869472018462) (lf 13355786375) (lf 13355786375)) (lf 110514274869385) (lf 16040943819) (lf 3482023)) (node (node (lf 30238650327059) (lf 1153012773199069192) (lf 30238650327059) (lf 30238650327059)) (lf 8929188018558074372242) (lf 68727329300533) (lf 14227767363)) (node (node (lf 1044936279962468516) (lf 135249997512726) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 123159866687688) (lf 141304291786976) (lf 9664659472)) (node (node (lf 8523341871) (lf 2097232) (lf 8523341871) (lf 8523341871)) (lf 1990851) (lf 3522881) (lf 14227767348))) (node (node (node (lf 110512261111941) (lf 1008918473160097836) (lf 110512261111941) (lf 110512261111941)) (lf 15772262603) (lf 131957302051020) (lf 3441021)) (node (node (lf 10551960982613777399830) (lf 7969885227341442498568) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 48934106587159) (lf 113039213253971786519461942) (lf 1335420)) (node (node (lf 130853629116558) (lf 11006509092) (lf 130853629116558) (lf 130853629116558)) (lf 8389369933) (lf 3227913) (lf 95668115193886)) (node (node (lf 97926090784102505085681668) (lf 9076843020541638803512) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15906676901) (lf 3293515) (lf 13422362688))))) (node (node (node (node (node (lf 155653) (lf 16107044928) (lf 155653) (lf 155653)) (node (lf 112713432342661) (lf 8560181070686570725444) (lf 112713432342661) (lf 112713432342661)) (lf 7986815079) (lf 3178833)) (node (node (lf 900812294115631238) (lf 1008901980485484590) (lf 900812294115631238) (lf 900812294115631238)) (lf 59928820162629) (lf 69826572574823) (lf 3383707)) (node (node (lf 1843359) (lf 140746615816200) (lf 1843359) (lf 1843359)) (lf 65426780905495) (lf 140204310323415) (lf 17047249022)) (node (node (lf 31339638464533) (lf 134151425392676) (lf 31339638464533) (lf 31339638464533)) (lf 8523604055) (lf 3244301) (lf 112160789856286))) (node (node (node (lf 1597579) (lf 13691191372) (lf 1597579) (lf 1597579)) (node (lf 15503909063) (lf 1153056757825585222) (lf 15503909063) (lf 15503909063)) (lf 16040911015) (lf 3440987)) (node (node (lf 9961448974183116652550) (lf 116556286296128) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 130856783528134) (lf 9372026984762366017710) (lf 1080943082922860560)) (node (node (lf 30239724216359) (lf 1044925280483049484) (lf 30239724216359) (lf 30239724216359)) (lf 135804116066455) (lf 66528306077753) (lf 117653516083252)) (node (node (lf 1515577) (lf 107763280150566) (lf 1515577) (lf 1515577)) (lf 12986944728738600517712) (lf 3473695) (lf 426028))) (node (node (node (lf 2617319431) (lf 139653010145376) (lf 2617319431) (lf 2617319431)) (lf 44535120437257) (lf 132506789388489) (lf 3228009)) (node (node (lf 44531361882121) (lf 1080987063925211232) (lf 44531361882121) (lf 44531361882121)) (lf 12396644407632368042000) (lf 7986913395) (lf 1335360)) (node (node (lf 57728185999399) (lf 11006148628) (lf 57728185999399) (lf 57728185999399)) (lf 66526963769417) (lf 141304358953199) (lf 9664036880)) (node (node (lf 1007679) (lf 13153992772) (lf 1007679) (lf 1007679)) (lf 1892581) (lf 3359023) (lf 116559910174766))) (node (node (node (lf 13355901063) (lf 1144001175227400222) (lf 13355901063) (lf 13355901063)) (lf 119310502109321) (lf 68726792478765) (lf 3277175)) (node (node (lf 10256777044238822162438) (lf 118756383326216) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 64327135043605) (lf 16443654356) (lf 14362894422)) (node (node (lf 59926403915789) (lf 1153030366324899862) (lf 59926403915789) (lf 59926403915789)) (lf 778315) (lf 3326211) (lf 7379454313390888255504)) (node (node (lf 21475369016) (lf 17181868148) (lf 21475369016) (lf 21475369016)) (lf 7852597349) (lf 3260741) (lf 1015860)))) (node (node (node (node (lf 286739) (lf 112163608428616) (lf 286739) (lf 286739)) (node (lf 7822338331541218279556) (lf 140750642348100) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7449927751) (lf 3375445)) (node (node (lf 13624270987) (lf 9371864819434403758126) (lf 13624270987) (lf 13624270987)) (lf 100344827939109294114947084) (lf 16175194347) (lf 3506559)) (node (node (lf 303139) (lf 1153055654153191432) (lf 303139) (lf 303139)) (lf 119311441748167) (lf 1144050111280365782) (lf 107212987432990)) (node (node (lf 65424767508503) (lf 7969876235535350530084) (lf 65424767508503) (lf 65424767508503)) (lf 1843423) (lf 3244303) (lf 131951999451166))) (node (node (node (lf 1409359877) (lf 131955623329876) (lf 1409359877) (lf 1409359877)) (node (lf 44535120453701) (lf 140753326932048) (lf 44535120453701) (lf 44535120453701)) (lf 9076870068535266164902) (lf 3375457)) (node (node (lf 96217938927759) (lf 8855446073854818779212) (lf 96217938927759) (lf 96217938927759)) (lf 130856783495310) (lf 62129722695761) (lf 10940039198)) (node (node (lf 88859811120685952352403462) (lf 15570108428) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 9076770979996205891734) (lf 13872496543862660726840) (lf 139651063988288)) (node (node (lf 66524816023607) (lf 17181229094) (lf 66524816023607) (lf 66524816023607)) (lf 1585320401323098192) (lf 3309861) (lf 13690830892))) (node (node (node (lf 4764852231) (lf 1015928) (lf 4764852231) (lf 4764852231)) (lf 57730333810761) (lf 1080992019110461608) (lf 3211631)) (node (node (lf 9731948680) (lf 90168208162828) (lf 9731948680) (lf 9731948680)) (lf 1728595) (lf 16577880275) (lf 13423108168)) (node (node (lf 57727112224777) (lf 17180524564) (lf 57727112224777) (lf 57727112224777)) (lf 12691900407449987481672) (lf 140754603065566) (lf 9664200720)) (node (node (lf 4362592303) (lf 13288210502) (lf 4362592303) (lf 4362592303)) (lf 1876131) (lf 3391803) (lf 11677925422))) (node (node (node (lf 79791760605864921497911300) (lf 92367030321192) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 972888033719779464) (lf 62129722466349) (lf 3449251)) (node (node (lf 819742003734659206) (lf 17180983304) (lf 819742003734659206) (lf 819742003734659206)) (lf 134704470319301) (lf 69827109511223) (lf 16107044899)) (node (node (lf 25841409253391) (lf 7231871364596804927524) (lf 25841409253391) (lf 25841409253391)) (lf 1728715) (lf 3449251) (lf 756683910557270032)) (node (node (lf 680003) (lf 9076689898154307928120) (lf 680003) (lf 680003)) (lf 7852564549) (lf 3211591) (lf 112162400469046)))) (node (node (node (node (lf 1138821) (lf 131954818023496) (lf 1138821) (lf 1138821)) (node (lf 1630279) (lf 972886377069412422) (lf 1630279) (lf 1630279)) (lf 6912794663) (lf 3424599)) (node (node (lf 9887797121270329483274) (lf 1008922871206674484) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 13758972100) (lf 17114734831) (lf 878297594512916496)) (node (node (lf 1351843) (lf 738672804676943884) (lf 1351843) (lf 1351843)) (lf 122610110881943) (lf 1144050110474928310) (lf 1080950779504255006)) (node (node (lf 135802102669479) (lf 7969885242734605287460) (lf 135802102669479) (lf 135802102669479)) (lf 14967038111) (lf 3162391) (lf 11274715176))) (node (node (node (lf 4630683653) (lf 123159664394326) (lf 4630683653) (lf 4630683653)) (node (lf 48933703852103) (lf 9076843038133824847960) (lf 48933703852103) (lf 48933703852103)) (lf 66528037642281) (lf 3514795)) (node (node (lf 11745222795) (lf 963886876543598676) (lf 11745222795) (lf 11745222795)) (lf 62128917192781) (lf 132507192107241) (lf 360483)) (node (node (lf 8486285992611741450374) (lf 17180524556) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 53332287348821) (lf 1711436586065756252) (lf 1144026468625399884)) (node (node (lf 66524279119913) (lf 12348686392) (lf 66524279119913) (lf 66524279119913)) (lf 140752589668568) (lf 3260711) (lf 16107044908))) (node (node (node (lf 9597689991) (lf 756691603112132638) (lf 9597689991) (lf 9597689991)) (lf 99135754527527676485877828) (lf 7449976939) (lf 3375473)) (node (node (lf 14161207443) (lf 90169080578056) (lf 14161207443) (lf 14161207443)) (lf 16309215443) (lf 68727597867061) (lf 13691543628)) (node (node (lf 128104447402121) (lf 7305649325995941199894) (lf 128104447402121) (lf 128104447402121)) (lf 123709622493385) (lf 17249059056) (lf 117657408552976)) (node (node (lf 4228309023) (lf 14496235600) (lf 4228309023) (lf 4228309023)) (lf 1892515) (lf 3440961) (lf 524340))) (node (node (node (lf 110512261111943) (lf 1144006672785539112) (lf 110512261111943) (lf 110512261111943)) (lf 1663051) (lf 132507057873101) (lf 3375485)) (node (node (lf 963870386419851398) (lf 8560172030501967134728) (lf 963870386419851398) (lf 963870386419851398)) (lf 134154915848402) (lf 69826975162455) (lf 1335416)) (node (node (lf 11745411214) (lf 101166076067876) (lf 11745411214) (lf 11745411214)) (lf 8389402717) (lf 3383707) (lf 7527172381168909221904)) (node (node (lf 1728707) (lf 9002983986652628320312) (lf 1728707) (lf 1728707)) (lf 15638241477) (lf 3342663) (lf 12214796342)))) (node (node (node (node (lf 1204359) (lf 116561923440716) (lf 1204359) (lf 1204359)) (node (lf 98531217821732469624815622) (lf 1153040265150922822) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 15638257863) (lf 3277145)) (node (node (lf 17043571204103) (lf 123153624596532) (lf 17043571204103) (lf 17043571204103)) (lf 13624729743) (lf 16040943791) (lf 900827137522073616)) (node (node (lf 125355601207458) (lf 828752495148040204) (lf 125355601207458) (lf 125355601207458)) (lf 135804116164807) (lf 66528440295513) (lf 1144021519413788718)) (node (node (lf 135252279746726) (lf 9076770951952484466724) (lf 135252279746726) (lf 135252279746726)) (lf 1843297) (lf 3326231) (lf 123156577386536))) (node (node (node (lf 13221568645) (lf 139652339056726) (lf 13221568645) (lf 13221568645)) (node (lf 48933166964745) (lf 1153056760107286632) (lf 48933166964745) (lf 48933166964745)) (lf 108807751456828358694338600) (lf 3309923)) (node (node (lf 6420178585566483398790) (lf 1144030862041350228) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 53331750363153) (lf 132507124990184) (lf 1335348)) (node (node (lf 31338833174565) (lf 8560027918612425900046) (lf 31338833174565) (lf 31338833174565)) (lf 66526426882121) (lf 14093884496544902529086) (lf 1144031966183538774)) (node (node (lf 12416630952) (lf 130854232637496) (lf 12416630952) (lf 12416630952)) (lf 843843) (lf 3391789) (lf 11677368366))) (node (node (node (lf 10134610055) (lf 1008893184392462366) (lf 10134610055) (lf 10134610055)) (lf 128107668906183) (lf 130857723322570) (lf 3539313)) (node (node (lf 47830836371475) (lf 101164197019656) (lf 47830836371475) (lf 47830836371475)) (lf 1744981) (lf 68727329169461) (lf 14228676692)) (node (node (lf 1044928033423917192) (lf 17181098006) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 123159866671304) (lf 17248944352) (lf 9664692240)) (node (node (lf 8523341855) (lf 127557845188696) (lf 8523341855) (lf 8523341855)) (lf 1990819) (lf 3547567) (lf 14362001460))) (node (node (node (lf 110512261177481) (lf 117655797940268) (lf 110512261177481) (lf 110512261177481)) (lf 13758980235) (lf 130307833233612) (lf 3473789)) (node (node (lf 10551960982613777399822) (lf 8560181037701221892104) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 65426915254343) (lf 113038991888536552793096246) (lf 1015875)) (node (node (lf 130853629116558) (lf 118758262374436) (lf 130853629116558) (lf 130853629116558)) (lf 1826911) (lf 3260681) (lf 10603626526)) (node (node (lf 97926681079912863791333380) (lf 1153049060304551992) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16443547845) (lf 3342667) (lf 13690830912))))) (node (node (node (node (node (lf 548869) (lf 983104) (lf 548869) (lf 548869)) (node (lf 125908377247941) (lf 1153030369411907652) (lf 125908377247941) (lf 125908377247941)) (lf 7047274567) (lf 3211601)) (node (node (lf 900812294115631236) (lf 8264961095818015064110) (lf 900812294115631236) (lf 900812294115631236)) (lf 44535388872717) (lf 69826572574767) (lf 3408255)) (node (node (lf 15100797073) (lf 8560262102494514708488) (lf 15100797073) (lf 15100797073)) (lf 103367511432038939215151174) (lf 140204310323383) (lf 86865915314206)) (node (node (lf 1499191) (lf 135250937036836) (lf 1499191) (lf 1499191)) (lf 6376054815) (lf 3326221) (lf 116558836432926))) (node (node (node (lf 1335443) (lf 13691224140) (lf 1335443) (lf 1335443)) (node (lf 14430036103) (lf 1044953867785797712) (lf 14430036103) (lf 14430036103)) (lf 16577781959) (lf 3490139)) (node (node (lf 9961448981879765196806) (lf 1080981565829988416) (lf 9961448981879765196806) (lf 9961448981879765196806)) (lf 122059348295822) (lf 1974385) (lf 1080971122617221136)) (node (node (lf 56628003282983) (lf 1071946878649925644) (lf 56628003282983) (lf 56628003282983)) (lf 9076798002144061571270) (lf 66528305946681) (lf 109964249595968)) (node (node (lf 35737953558581) (lf 118758396592166) (lf 35737953558581) (lf 35737953558581)) (lf 1585320401457348696) (lf 3490079) (lf 12214255660))) (node (node (node (lf 4764803079) (lf 16107110512) (lf 4764803079) (lf 4764803079)) (lf 57730333745221) (lf 132506789388457) (lf 3260777)) (node (node (lf 1225023080250851340) (lf 1080987064193646688) (lf 1225023080250851340) (lf 1225023080250851340)) (lf 12396716465226405969936) (lf 7986896979) (lf 548928)) (node (node (lf 57727112241161) (lf 1107975676205760532) (lf 57727112241161) (lf 57727112241161)) (lf 103972048137830297584173128) (lf 141304358953183) (lf 95667175669776)) (node (node (lf 417835) (lf 118760409858116) (lf 417835) (lf 417835)) (lf 1925349) (lf 3457327) (lf 117659421818926))) (node (node (node (lf 13356032135) (lf 783718698434543656) (lf 13356032135) (lf 13356032135)) (lf 128106595131529) (lf 68727060930661) (lf 3309943)) (node (node (lf 118208171532435) (lf 127552476479496) (lf 118208171532435) (lf 118208171532435)) (lf 102762974726248130400632900) (lf 16443539668) (lf 15033720928)) (node (node (lf 1351139264859291660) (lf 140747555340310) (lf 1351139264859291660) (lf 1351139264859291660)) (lf 104576584825608356753915930) (lf 3350935) (lf 7527028265980833103888)) (node (node (lf 565315) (lf 17181884534) (lf 565315) (lf 565315)) (lf 7047258181) (lf 3293509) (lf 17046683700)))) (node (node (node (node (lf 548883) (lf 116561655005256) (lf 548883) (lf 548883)) (node (lf 8412634141899923931268) (lf 8560262135479863541828) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7449927719) (lf 3424597)) (node (node (lf 13557153931) (lf 1008901982096457774) (lf 13557153931) (lf 13557153931)) (lf 100344827939109294114897932) (lf 132507192090799) (lf 3539327)) (node (node (lf 319523) (lf 1153056753664835592) (lf 319523) (lf 319523)) (lf 135804250415315) (lf 1144050111280365750) (lf 900827138461597726)) (node (node (lf 65424633159703) (lf 8560172045895129923620) (lf 65424633159703) (lf 65424633159703)) (lf 17114603743) (lf 3457297) (lf 10604183582))) (node (node (node (lf 4630585349) (lf 14228062292) (lf 4630585349) (lf 4630585349)) (node (lf 48933166964805) (lf 140753863868496) (lf 48933166964805) (lf 48933166964805)) (lf 1908841) (lf 3408225)) (node (node (lf 10671497359) (lf 1008918474770874444) (lf 10671497359) (lf 10671497359)) (lf 53331750395977) (lf 1657386792662171728) (lf 10603749406)) (node (node (lf 100617059377319) (lf 15972810764) (lf 100617059377319) (lf 100617059377319)) (lf 9076798002144061472918) (lf 1024123) (lf 918844288233209928)) (node (node (lf 66524279136297) (lf 140748629082150) (lf 66524279136297) (lf 66524279136297)) (lf 15101321433) (lf 3326245) (lf 14227767340))) (node (node (node (lf 2617434119) (lf 17046683768) (lf 2617434119) (lf 2617434119)) (lf 48933703852041) (lf 1049465172316979368) (lf 3244399)) (node (node (lf 1204243) (lf 972878680487821339) (lf 1204243) (lf 1204243)) (lf 14430150867) (lf 2007157) (lf 13422362691)) (node (node (lf 57728185999369) (lf 6125057705276382412822) (lf 57728185999369) (lf 57728185999369)) (lf 123709622509781) (lf 140204243271902) (lf 109960827043856)) (node (node (lf 4362592287) (lf 118760544075846) (lf 4362592287) (lf 4362592287)) (lf 1925351) (lf 3350935) (lf 11677958190))) (node (node (node (lf 9740205152082650513412) (lf 92367298756648) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 1044945627757707400) (lf 68726792429645) (lf 3539321)) (node (node (lf 963857191810515078) (lf 1153022668803866632) (lf 963857191810515078) (lf 963857191810515078)) (lf 134704738771141) (lf 66528440148023) (lf 16107462768)) (node (node (lf 61026049777679) (lf 8560036937906308562980) (lf 61026049777679) (lf 61026049777679)) (lf 14899888330) (lf 3482023) (lf 783705503087034384)) (node (node (lf 1614019) (lf 1153030368606601272) (lf 1614019) (lf 1614019)) (lf 6778560549) (lf 3227975) (lf 117659958689846)))) (node (node (node (node (lf 1204357) (lf 13422755912) (lf 1204357) (lf 1204357)) (node (lf 12027736550504451858498) (lf 1044943972181082182) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 108203214782563847118569510) (lf 3490135)) (node (node (lf 9887797121270329483268) (lf 1008923970718318644) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 15839371466) (lf 140203907735727) (lf 79169333919760)) (node (node (lf 1368227) (lf 140747554865164) (lf 1368227) (lf 1368227)) (lf 135804250415303) (lf 66528440393833) (lf 86869472206878)) (node (node (lf 135802102669463) (lf 8560181053094384680996) (lf 135802102669463) (lf 135802102669463)) (lf 2089183) (lf 3211543) (lf 100066832859176))) (node (node (node (lf 4630814725) (lf 131955757547606) (lf 4630814725) (lf 4630814725)) (node (lf 57729796874311) (lf 9076897081329353392216) (lf 57729796874311) (lf 57729796874311)) (lf 108807751488355205487820872) (lf 3539297)) (node (node (lf 10671480967) (lf 8855446078252865290324) (lf 10671480967) (lf 10671480967)) (lf 53331750395921) (lf 141303419363565) (lf 1335340)) (node (node (lf 8486322021408760414342) (lf 6125057700878335901710) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 66526426882133) (lf 1711436586065690716) (lf 116556554731587)) (node (node (lf 66524816023593) (lf 118759604551736) (lf 66524816023593) (lf 66524816023593)) (lf 843877) (lf 3309863) (lf 983084))) (node (node (node (lf 10134560903) (lf 756691606870229022) (lf 10134560903) (lf 10134560903)) (lf 119310502125765) (lf 7449960491) (lf 3408241)) (node (node (lf 1243022085866012676) (lf 1153011673687425032) (lf 1243022085866012676) (lf 1243022085866012676)) (lf 14430134419) (lf 66528305913909) (lf 13690830915)) (node (node (lf 128105521160329) (lf 91269531746326) (lf 128105521160329) (lf 128105521160329)) (lf 123159866687700) (lf 17249059040) (lf 123154966773776)) (node (node (lf 8523341879) (lf 15570108496) (lf 8523341879) (lf 8523341879)) (lf 1990891) (lf 3473729) (lf 13422362676))) (node (node (node (lf 92918464454789) (lf 1144009971319816236) (lf 92918464454789) (lf 92918464454789)) (lf 12175328511995280900106) (lf 132507057823949) (lf 3391869)) (node (node (lf 253979) (lf 1153029265873731592) (lf 253979) (lf 253979)) (lf 134154714497220) (lf 69826975031351) (lf 983107)) (node (node (lf 15973343398) (lf 107763145932836) (lf 15973343398) (lf 15973343398)) (lf 6241820749) (lf 3178761) (lf 92369580261406)) (node (node (lf 1613893) (lf 9076770962947600744504) (lf 1613893) (lf 1613893)) (lf 16443613413) (lf 3457353) (lf 12214829110)))) (node (node (node (node (lf 1335431) (lf 117661435084876) (lf 1335431) (lf 1335431)) (node (lf 12027736550504384708614) (lf 1153049061244076102) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 15638257831) (lf 3342681)) (node (node (lf 25840603766799) (lf 1144037459110920244) (lf 25840603766799) (lf 25840603766799)) (lf 16040845511) (lf 17114718439) (lf 918813493921603600)) (node (node (lf 1026913085091496068) (lf 882795691481792524) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 118211661586583) (lf 66528440295481) (lf 100060054863924)) (node (node (lf 135252279746710) (lf 9076897052742051069988) (lf 135252279746710) (lf 135252279746710)) (lf 53332690018385) (lf 3359007) (lf 11275272232))) (node (node (node (lf 13221798021) (lf 131956428636256) (lf 13221798021) (lf 13221798021)) (lf 57729259986953) (lf 108807751488355205487591464) (lf 3424615)) (node (node (lf 1187857) (lf 8855446079352376918102) (lf 1187857) (lf 1187857)) (lf 62127843385361) (lf 140753663541484) (lf 548916)) (node (node (lf 22542605918217) (lf 8781388847497343172622) (lf 22542605918217) (lf 22542605918217)) (lf 53332287332425) (lf 14093884496544902398014) (lf 1144046259834699888)) (node (node (lf 1515688) (lf 135252279214136) (lf 1515688) (lf 1515688)) (lf 942187) (lf 3457325) (lf 11677466670))) (node (node (node (lf 11208351879) (lf 7896161313535881281566) (lf 11208351879) (lf 11208351879)) (lf 119310502125705) (lf 1941613) (lf 3228021)) (node (node (lf 47830836371463) (lf 107761266884616) (lf 47830836371463) (lf 47830836371463)) (lf 64327403610181) (lf 112434528969722038816768052) (lf 14362001443)) (node (node (lf 1044936279962468488) (lf 7305739397988488773654) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 778333) (lf 3195139) (lf 139647641436176)) (node (node (lf 175926223028280) (lf 17181769832) (lf 175926223028280) (lf 175926223028280)) (lf 8929278100447367282850) (lf 3178821) (lf 15033172020))) (node (node (node (lf 756683911430455428) (lf 1080987063388209196) (lf 756683911430455428) (lf 756683911430455428)) (lf 1925323) (lf 131957302001868) (lf 3506557)) (node (node (lf 10671546511) (lf 1153030365385375752) (lf 10671546511) (lf 10671546511)) (lf 48934106488855) (lf 113039213253971785714155574) (lf 1597564)) (node (node (lf 3691421747) (lf 127554355527716) (lf 3691421747) (lf 3691421747)) (lf 6510338135) (lf 3293449) (lf 100066161770526)) (node (node (lf 97926681115941660810297348) (lf 9076897063737167347768) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15369543845) (lf 3391821) (lf 14227767360))))))
set_option maxRecDepth 524288 in
private def p17849 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x45455c4a3780a628da09ac1170269048608a8120823b045408e411f822a047a099c117026508360f7820c842707bc109422983e208a216dc1f505b5083e0f7820e841707bc1054a7b80c629ea585c397161518e621386389513018c5444a6980ce29a22dcc1e9082a2b7c2dc85cf0bea28dc19e821e9663013402989368b1316242ef4b2f832e16ba596c49909792cae01e825b01052ca604480a4964f12642604ad1806a2b42592c25f03e20c5c5654b2380b2054427f4b218b9e16e258fc5450a212c7613c82968a1b10842864b1b88b228fa53dc117033229ea56acad508752c6613c82a489ff045c27f4ad183ce0f9c5684429885206542d74ae989960dbc06a82da83ff079c0ff412b821e04aa56ec10f15d205bc56e450d8a8a143209cc063022e066409c4b1787ee299a58ac40704352c4e1f2852315752c3e08b8b0e962302d4014492f822e06544974615860e0d9c30a866d0c492c3e0c9892e89ff10a427f4b0d84020d5a585c4a30a9d2b160328ac496130a841b7463983e20194192822888ab115424483c30c9a19cc31c4a8d87022a32338c33f105d0036205800c855b09e41b742a985520dac15645898ce21622327c6630c9d19a602380d10cd12b0613c831115da0dba334c18f060a2b0456f40ff81fe03ba330c0cb0101172e1cb8a568b3b1a142e581c8801b115427e86610cd219cc2e786390b3a0f0c00680e4960f0e341da4b0589921432581c3b704352c0608b892e95cb13f457285b895fb022457e421183de084257ecafd15b52bfe10d8afd814a2bee2c685ee95f3106c22645e186da0dac19340738bc219cc02980728b2b19c42ca4af784f20aaa57ac5e105c219cc30d834c88e711542394af381a20392562c41d03e209745624acd83d2063c5668adf15af2b5c2f94af181fe03c2577c39106dd2bb61d7835a950f07c420d825d150d2bae206848895d3103410d4ae7808e2b6a572c5cf0cd12b8e3398639078504de08b81369557107412c83f5089d01ce2f68a36800b0014072407180e2000403944ff832a04da27dcaab0bc10eee27f83bb09f52a760178a9c95c3043c209818f02552b7e087841502552a2620f8a8895bb17cc56b812895b707a420882fd04392b661d9835a95af18ac2db45eb8bd6177a557c4210a8a2abc18ac3d709490c4618a831106dd2b5654b8640953b079c1f682df03fd08660f48218865f07c412d8a9c865b0cb41b4832e95a713241fe83de95a30b840ff42ef87fa0bbc54f4acf805e01ba566c411060a08722bfc62b0afd2b2e213805b04512b261f9844e9587043c5614ac78b661636331858c958b0c641144ac38812013c0954ac181ca16d42ccc6510b312afe07b85310702077429f8a4701f5298e1c88221064d24be0338a6281eb0e5c24a854881e303d400e80f0925b06c4273492b839e0e0c18544e78fc606dc3ea44e584f20a9a23fc92d125612ac497447b89ce0f2427243c788fe0f1c23d4abd8a5e0dec048856108e2059c33e85bf8cb616fa2e1c5dd0b852aee203843c95730ffc0904ab78992138a2e3c1710a62171a55ac3f90ca917ae33885eb043514562648aae8a2314441e885149567045c09cc42902712ac627784eb0ff12abe21085450a1d2a960238aa4946f105410dc1e9043527fe4ff85250a4627da4ffc9ff0a5228da4f9c51b0a3227ca556c2eb153d2aae3398578955316c4320460b8c56182a553ca970c092a960f4821b00da17ac338857695470b9c33d860f8cda183a528c52f14a12a8625180bd054d2a7e0f78265153b00f41084a9b87be13341b74a9984c6112a33bc419089915ae33b856b0c5e0e9a335c67b0a5615b62b6866a83fb079c0fe421783d2085a54bc6710bd514ce2978532952b079c1f3824303f9132e265836e95270e6c2a6430b86160e9a548c20105292a3e1c985090a95168e0e681e28ac311c429b436387520c2e0f1828f8c6618d42ec428b85160d8c14740878616297c2d14085810e004c042455f802215842af4a8d87521504545ca450c592a161928a849513045c0c98153026d2a1e18b822885db0bb41b74a85833216ba541c0ff017a008c0774a81859e0dba2c9c6730b25179e31585e694e703fc0768023017916be26485128acf159c2d7461d8ca218722cfca730b3d29fe24081788aeb167c2ba862d075129f609c84250852153a53dc429026d29e608b813894ef04143c04a75817605e2539c6850c5929c61eb84e294df09e414a4a6d94c20ea2535c39709461532534c117085604e22c2c6630b09192e331864a94cf13242704a658ce61782531c42b026d184631686850c2116f633c85bc94c3293c31746178c6a185a52fc56d0c2929762f086730c351a0e2f086730c85196626a85348cab116423c44af8caa12ba229c41b0895114622883c508a5195634186850ca915be2b7865894b7291433a4a598ade163c063459194a6077a2b8c5710b21295e0f981f506dd195e32b84b294ab14bc0d984d503be14cc529ca4f0ba51a2e1f9844a8b6319c42d845db8d1e077c2b9c5730bb5171e2a0868b0cb6171a2e2c6850b89294625785370caf195c527c6790ced293607b81cf03c603f4525c5d114931a142cf4a478d1a169e31a85a6948b1a143414a4383c6290634186850ba10eb607b8383039e03ea1d5c3ad06be0eaa51fc27f0549) (ReplayFast.packedGroup 6 0xae015827d00620164331897b12a204ec0a889790092204417f897f12ea25f4203821b123617b454b8a650c8204b44bb82ef130a0f94292843c825b00cc4b84031927209f401585af00621b2c4a740318b5e00ac13e80310b2e021405f8a370bda17d459089510b66204420a810f009a07a418280dd01c204b4050891b130e157c48c803307ea25da2d7c5af0061165e09d81570b5e25442cb86cb90220bfc4be8ad912e5165e2cb89748b5f10044bc4031927209f4015893d0b5e254404280bf12f225ac40886cb03d201243ba8a370b6617b42fa80e101ba2c8409680a11236157c01889448b5f24f413e802b12a2012409d897f12f225ac328898f146e18ac4c18187152e261c32084210b5e261431a8a9912f924f613e802b159625444088a99127725f41808986926f0e640804927807a24961fa820e92431264154427d953209f23bac409082a265a13ec97b0eea09f248cc41b089d1dd602d865b1335165e0c4898e8b27164c2cb46798972112a339c41b160917ae4f98974888300cc4b884070bd510fe30485e2876f11041db843e8ccb245417f89228b170fe458e440180b6196a13ec979046a25f2051c39b0201012e13e808e805725ec02b8665002e00ac01e804b080203bc07c8679010a02fc3ba8939009a16cc0518a7b083e04d40b580a70b16163453285ef04360edc208899112520a1c0fe40a3809a24644b686730112028c444c58b0b1a29942f78b0303f91dd602b804b0cb625e233cc04b02aa199403b813b00ae005c079818701de100432d803d12f625e44c78937018219cc3ba839909c9100602b804b0cb6199401e897b0cf22b644bd8999045a264a025c9390096021405f80570cca005c07780f9080225ec01e8ac700560aa44448425026a05ac4bc804d12fe029c203858d0bde086a444c979009a16cc48c896d12de02244b88589014516ce0268921146d10064bd8665002e00f456380570cc62b4c0778399055605ec13c893912d6260c4bb891b02de0a1c444404b9272012c4bd80570cca00f409d801701de03e407981870b6601dc20089250183030448d49258276015c0c385b3009a25fc203821b124317bc2c680a31223022448d467392320a1c4b64401924203043a7404b92f6015c332803d0276005c07780f901e6061c2d98077005608a43318ad30802012c49e8911127e24ec25589710d062b5a025c0570276061c2d986730182249448c8927123e012c09584ab15522b5a339c0570276061c3a785b395a2265406080890b6619cc4cb8243131516ce114866308022b34025812b0b6616340514995924a090c48f466580ae020c4ca866502ae25d24cac66500ae02040418a7d132a2b040a88974958304ec4bc8945166207a449c896b1236043c51b898f011200c42fa81870aca033c0794995827602fc114866315a610044ca4aad949203ea4cac93912d6260c48d804b132929f64bd8a7d12f6015c114899b078a2b1c5568ac1041d2b5e1f3843a95a7108c11444398a2e10e253eca7d12f12b4649e824312752b364b7824312d92b1e4bf824312ed266e4be824d12fd263e51b8ad715bd25c61438a948ce708dc116898e8ccb015c04180570cca266c0aa8081158e02fc32d82a908322a0c09d897b12f20d6c598839d075e041c15384e501e203bc0f9827f030e009c1ac8673094e111c164820f07be181417b85b1152e132456f821b082225c2563c65b150625f4408881706760cdc409880f071a0bd417984e507e6083a4cdc99b15332b644c44a738062157a4cdc665034a29cc0ad82a912f2266c0cc8139094614424cdc99b102129ce0d280570cc6056a332c05714e6196c54182a9083225ec3328979045a0d6c1d983af09ca19cc223820f13252a0e1b4836d054d29ce4bd8a7314fb08dc4bf4a7380ae06940ad866312f119960d2805712f6199432d82a90cf210641fa820f04f20a5c25a844a8ccb056c3318664933729cc4be4995811205bc0528ac7025119963328995046e266a539c2fd130d27ce4bf814512d51a1621281348cf319e44ca822d131919e61208235131519ce22583590c4e0fcc17b466d871a1392332c24d046a265a331c42b0451196e20e82288cb3295c57445b980a616e2328c40d15b918fe02e8a728c7b0174541463b822e29f231ac23b162518ce0f78ad28c57014c56646298a2e27ca2b0c52f0ac1189e1fa8a9881fb03dc07e411b821a046a0fcc1e703f107ee0f381fa81f703dc07d412d821e04b210ec1e9043904a608781288a7b14c429e45438a62150a29fc5310a7d14ee298853a8c4b14bc32c45358a5e14d210fc1e9043d14de29785368a8314c42a045dd848e2b422d4c5dd0b5117e631a85f88c0318d431945cf8c6a18022b2c5cf0ac9161e2e785868b03173c2c045638c56158a008c62b002117ce31585f28b3718ac2cd45f78cb617da2c7c65b0b1d105e33684168b9b19e42e641c98cf207222ffc6790bfd17ee34285fa8b931a142e446238ca219922b4c6630ad1182633186088b0719cc2c144178c7e105a1e1c63d0785188631d83c286cf18a41b345fd8c4a0d9a2fdc62106cd17e631383668b9b188c1b342778bfa09da2b4c5f904ed158e2fd8276839317340e440398ad200e2008c563002115962b2801087af0f5c23c4adf80a62b7a565c1f115952b9e11e8ae69573)) (q (ReplayFast.packedGroup 6 0x3ea552c3a715172a2c29f4a998736152a548c49515252a2602f8ab294fb0e7408545758aea03f2539c29106dd29c61ff839104c20fd41978927059e0ab2536c27901490e7e029839e946f299451b4a3980b6020251bc3e703f927ce536853693370fc44cd49a1871203f221fc43f03f9267e52581e0819f019c067499d83e20a924cdc4bb089916161c48584933329c423c4997881a2a9223ec3cf08f9087e2db85f3043d2656131844e80d7010c0354993845601c24c8c38312e1263e0218af2931b073c0f0498b88ea11dc1ef492187f20fdc17841df86ea077a22dc22101762482074c45b06dd039e07380e9005125ce1968331059e0d72179c2cf06a20bca034c06901910dae1b6836b065525c607e859f8b3e0e9a4b7c2cf072208841a88a63065213a406c8abe92a709141218908928f283447b8251142524a6097817a92470f141e7847d0979247e1d082a6923b154424b854c922b11ec4f2452b836614aa489ca410a7d24461ba8624919b058c55e413380be04ca465c1dd07121502047c281011d0c561e8831491130dec29b4811899a0b6a365c09914fd04761fd811c8c7318e4154468582c6059a2b0c37b0ac1004600883c28d0711ec51c45af870a16ba33cc1d10a7d19be26e85348ccb121c2a0465187f20842320c5910a6918d61c4844083bf077c315ca530a6d186e1b68296851310041444617948a15022e7c13f135116ce2b9866e8b5f13ac29f459d886a12ca2cbc45f0a6d14ae26b852a8b1b08941ef43a38cfe18041d144af895e15022c4c33b075516160ee853f148e03f22c1c37909a614d22b3ca5b0a69157e30782e6898f13dc29f444183ae13b429f417f82fe1672212c6170d1910062e7867e833f0364274819e82eb04bc0ba43ff84c21002087c3f3021d00ae02f802a821f10640874073857201ca005c05f001501ce03981fc87770ffc1dd411f87fe00fc08f413780c6064c09b43bf8632095c33143bb807e08421d0c313061a0dba1cfc4030abd04961fa812484fb0a7458441ff87de07f20c2c233043504d620e825d089d049612c820e819f10ac09a40c180b2020a052c2cf15dd022e01b83ef011606142f485670235022e17081fe81130bfc11a821c809b106433c403b8076020201ac39115ed00ce02a8080805705cc2128a78801705cc3424005927225ec0608005019e055402c841f026a05ac015826704c209a4115897b12de013401a808b0016248c04482870066165a005c05902aa107c09a816b0116013409b8187024a199448a82190bde17c42c68599014a002c0724125809a022401980a50b5e163417f85ef0431022e026827d073e2bec10c403592de01344bd8005019e055402c841f026e061c09a816b0056099c134822b151229ec1d0803512462674044841115fd00d61df804d0776232c466891d122624a4092808b00690eee0268089006602941dd858d05c217bc56d8946877f013448f8afd13210e8601580cf04c20aa213ec98d05fe254a067c27d12f600ac11580cf04ca0e821ddc089050e16221dcc3a70b9a18ba1d0c04d0881033e4bd80c112fe09f410a802b04d6013400280590456101c10d85ef0b1a25f41d08425019e01f409a816b12220292067c00512f609f4026802b0456101c10d8a970c8200f402c807f019e04ec1db86350d960bf43aa43a1842a0aa21b4c4ab130509f6015827d04be25e213ec97912fa00ac12d827d017e25fc1b4897a873f254c48f804916510da64bb891b011204b401982870b0909f6015825b005625ec060897b12ee251448d82e1050e09f43a9434786d20db415541258a4e14844cf89a107e6043e25c844c814f147c4c3408b873e0e84026841115b60bf42f685ef0be229942c6864f0c46029c05284fd0776000c04583bf0772131c0ee81fd0b9a0ad43438aeb0a81033e294851d12ea2c8c4c340938d0610da002c93912d625ec060896f12f600ac115800504d225f41338977146e17b45328093123600cc143861b068207ea049c96f12f600ac11580cf12a20014134897d05fe20e2002c97b018200ac115896f12f60134002897d04ca1102002c02b045625bc4bd897f042a033c4a8833304d6001428e8523130e26143288988800b00f417f822b146e013454b86410be2187420a8215102218ac4c083f9012626241158a970c8220444c085ef0b1a246c04480a502de04944c184b7000a230a049c61b068e0a0c44440058be216642f68583056a001404940cf946e17b4087804d03d2015c06085b3123603e404480ef128a033c539496f805625ec4bc826104b603044bb891b050e0224019897f025a16162f18585012525b620c83f1096a11324aac3f108990b1e21f82c68c3728dc55382c4806b00d4170834d0c3618645328a97160607fa4a7c3f315f124fe13c8292927b18742f8477595b60bf43ba491980ae01fa444c2dd042520461f184ad086d1dd62f8861d0695177657a85dc8ca31434154462b92d601244bc862b0ca2263c4c38983030e2c7c4c446cb8956260c4c389850a1a26222afc21b09562b52286c4c90a1909f63a8803184f22a42015c93904fa00c402c802b02aa157a2c4c0a50b1207ea2d7c95512a624540268089050e165e44480a4805700c402c827d0056157e041803d0abd11064bf89770882246a2afc97b14de20344bb82871235) (ReplayFast.packedGroup 6 0x5600a80130179231e1fc84bc918b0cd449548c1822e056245fca15144e08fc48048a987f2082a2cfc3830b3e03ea3cbc37f074d1d9e3cb879f035a1e62270c2bd055e1d9a0a3c3fd09c105160a289a31352053c46c4145828e239c0a288dc828f051c0a189b8911f223c4548341114522de11483d105b509f618e827c914b0dd429a48a186ea0dcc450489d94a6079244cc78f06821e1a44acacd0a6916462c885828323072c0c84891933e03f2438c2b710e1223e19d8335114922163ff8341100d21fe1c181cf12e121ee30083aa90f31d6c0d6874a8cab0af415b880c8c770dfc183411d823e047414c45c594b614da2acc3f10ca9074e2ac81d31139156626a855887ef0154523808082430fec0904171817e042c0b881bf0c7627020b8c171153203e41fb89c1037206540c38197135a24cc43c89df02ae171243cc95d12960344027813b158616d42cc80e28047008c00e80bc90bb295c54d4685828e26b22e2c89911d917060ed85c08ab3134c44a4171908a05c41fbc5c50fbd0c560dc89c082e3200c05f81e50ba2174c5228559116e05c40dc887b021505c60e883f7110a0c5442e887902c605c21fbc3f70d0a27821fbc3f710fe279444789e309aa121c448468588be2c7434248b783ca174c52785d1148a074446388c5162622dc2d788be910311ac52a487b83a2293c43d8a7f0f6521ee46485af11811a1643d8685110129fe23580bb0a6e0d7c53f854091832304575c0eb157122b616a836e80b30f141fd805890bb21745b6888490ff195422c8b5a90f721fc234887a90ff22b443f48bb872e2bac24d854e89af0b4428941d389ae22ea0bfc1d302fd2bae1cb83df15d6127c2a745db83a2176a44fc8ed1266226606289da8d97292452286ca9127045408b815a862b226c44f889309da221444c848706292d6e1e284a4911f223c462848713c50c564f1831513cd2d160e889998366078244bc5d1148a16ba2e2c999100505c62438a450b8a2d140b88b5b112d068e09781a296f3168c5268b118ba60d7c5884b77893224a24ccc1b310810fde1fb899896eb05344dc4b7383960782365c1dd0d952dc61e284e296df005c00e807e96db227c2a1889883eb07d40f782f096d70e240ee80fa9597077456549a183ba26825b4c84110560d0c4094401851610042b04afd89462bf25b3c49915ed22b623888ac96cb0e6c05d8b6384f2128c1554b3f87222cfa5b0c481013205ea2acc5591381176e2ed854082ef045c0bb449d928205e223cc49d09420f7a1e7c3cf08f12d7e1cd8b5d8a9e028c19282a896b7026449b4ac194da0d7253ccaf307362b0245fca6d117d1636212830684ff0aac154827f0b19067e1c481dd149229140cf405982b6058402c8a7896b307440f14b5780aa01fa5aac39502012d4e14281fe96a3052c4d44087870e021a2e7cb5112fe173c4734b5196a2051c0a6896a8c7718ec4014b5191aa050446c4b4f8902232a5a6c27916912cde0ee8389166e232a196c2a306592d2e25c82a8969308841c882a496070e445814b4780aa01fc523c015017924661c381dd098e038459b454383b2291a287c1db0b5d0c5621083150a1d03ce274854280af015c48c801701e510f6115843c948f121c2e08a47119501ce1f7803700e52b365668680968b0e1433248b7918a160c45b4b43817e042a5a0c3910a122bea59fca830651017e1cd805e967714242a74afb892a153a31dc63b108129d624c8a749163120459d468588da22c2159c6850b7a2bea034c2b300d12c0e581832880c70884136405f80be018c5794b3d872e2bda59dc09915ed2ce611082a8966f291c07d419f93fe067c07d4a598732126452c4afb8ba6078a52cc0bb15ed1b2e46586cb134100d62408099006917061c48afa8b4b29642d24571818e15c42e040b3816e02ca560caf704f202dc5604b3583b203f2588ca4f0a6d250605c8b108267250409989a29667027c0ec8adc95fb0e5c13c8afd05492cc652581e28c7706dc3ce40b3816600a202fc1390c76017c0514063805618ec031810096530e5c2a54b1f86f214da43dc46b10f52c4e4568adb10fd2c3613f845c9613080454e82f0960b292407e4aeb8a0e2baa581c36d05492bfe1378b0d04e12bf62a7836f084e133418e851295f7027c07e499d83e6267257ac20105252bce1cd854e95df0de4235853695d7140c1ef4a8d88e22a32574c1cb0b212b761c380fc95b7158455e868103822b362b981e2958f080449f465788d20ae432b8888953b0db4149488988d22222546c09102cd1236246849107bd124e1c882aa891f123c24983de80e70afc03949958a622a321cfc237073d177612385dc8ccb076c332458b84f2162a0c2c047030901ae016806a81ff0fd44ca408980a2022202ec05d01fd15a60f5856884ef07ac13b456383d6158a4ffc3891599131e0eb84c693eb0e3457b41ff806e07fa337c3790cdd0efe1248a9c80cb01941df451f93fe145c28f851d13e92ae61cc8ac6924f099c493466380ce198a01fc03f15712b660ee8a49148a0e2456680fb09d203641954ad786e60ad41d44ad58d022b462b985a2959b077429f44c7870a131a565c3891492291407d818d0a7d2b1e05d810095830a941b78abf884e0c741144ab387020e9a2c5c58b05292aa62ae8a6a926f03ac49b4087810e))) (q (q (ReplayFast.packedGroup 6 0x1c9e2a084a907511c764988165130904fe4ba88dd027e268a38dc1b50de91c6622f862a833706940cd470f822e066a386c5d106be2ab2382c6f50d7a135437d46ff8a122c2a37cc4970a9d108e1ef8423083209aa375c39104421392372c99f01f51b760e78b31148d1b6607c8b428da30ce415e83aa8d930dcc15b8b5a8d630dcc0e784710c551a9e59f82a901b2120459b46a187e6299a282c37f0d1d1406282850107bd1a761c18a468ad70e041b8856b0cdd127e11083288937127c24d83de831306340c489aa8317256c0c589568d2b08dc1618aa71629108e22c842307bd1a3e1b883a68bd70e242e245cb840a0a522e2c1dd149229144d08541013212044fa401b803622ea24ec01b093911e600d847884ff006c13f448d8036123229dc01b128102ce00d80b2891f006c24740e78036039a21cc01b13150f7e00d83de8053006c01443db807a016c12d8229065e29b410743cb880a0f9421c41f386ea0e040f943c7808e08f43ba40ed820603b21d7c279071a128c2a78afd13ea0a942838509017208a20fac49514f107c62d18a4b0b8106c6160836282830f1c1fc829482271e643cf81b30f2904364478802804b06c40f24011821a0fbc01b80108037050400d8333004a07d436e801a804b0f2c1ed84e280371b240128705073a044c00d40258df22acc37f401b803600920f7c1d107020dd41854113875e1bac5be85cb03de0ccc08941ef8e4e07c45c2809901621ccc1d3862d149214ec3584113822607bc3684549871e1522049c3e70125006e00d8b730aba2a4a29dc9a101fa076438e43a383b62db20f8c01b03e20aa209ec381139100862f58021027a2d421bec62506760e8a0f7c01b03e20aa40f78b8083e715ac29b401b803605061d786ea8043268c0a089b880371b2400d85c5170a120429d86d88037006c5be86b10b8a0e045c2848103e207cc46581dd0d1a169c07e8099054e0e4437287330c2d006e24085c50d1e0df45c286a109321a540ed83730c2e1a740f88021003607bc1998b7a8d1f17141c08b8506fa120415b84990e36076c2a0868f0ae6078c394469d8d3a0adc15e872e8b8b0df45b987048a770dcc43843d983ae26521e9c5c511950df62e5837c875f0e3452b437d970a1c3c1d786eb07a60f6425287310e1e0ccc24081f103e61cf435380b1054e0df41c885530dd61ccc1d3870d0c5a13a4522853b0e5a1d0455087188e7b154c4ed473592a6251a386c1f1074e18b45248a450e1a1cfc39a873d056a2862386c61711961c3239ec73f0e5a1cd438c873d075a0ad41828a308e1b0744386472787020e0c38c470f8e1e0e6452b470f8902044c4ce870f0e4e073c58985d103c61c9a4cec99d07a60f2c0f881ef04da09ac226807d02152c4e5228a49133a1bac0f881f3070603f44658099170e0a9a398c1f103e60e6405d82a68d4f2c4c35382b70e612c4e15a8b1297170dd45ad4aa186ea24aa012c39703e200840f9802515420a925c4c1b309aa13a4335428f851e0782399c37506e61cca5b9c1f103e60e5c5b94b87872e1c125c2c1f303de0a525c1ca531319225e0e8889716892c4e16086a094b7076c30b4a1183a223624f1c62f139f293c33749c9856e0ea24cec9cf13920e344ce84b90769273e1c683b513c615524e4c1f103de09ac08986d091e7296c2c141139626272411583d30796273c2258b13045623cc50889c90226273a589c9c9045e09045894a1183e207bc50849cf83e207bc4e78a05049a28024e7c23b046a282a4e4c1ef1392273a5a5c38b076927264ea822d138d23ce4e481f103de2d2c47988fb045a24025a5c1f103de2d2c11c824514052d2e0f881ef141208cc50a499d871a2672589c1f1139927264e481f103de2c4a4e7c1f1139d044e0f8811301962d2a4e4c2491391044e010801b01010446088811303910ebe1d78a5696f709b45bd826a9703032c1364b7f876628325bec1f103e60e6405782a68dcb1be419d86e48dbb1b741a086f896f7112403f4b73892a0a924f1c38f14ad27260f881ef049e08f450044fb84a20f9c01781fd09f62722049c12d0486024a0bcc45902f1272602080c304a201b2330c9c913c510fe17c8af087d7092c567405580aa1982165c28507d610fc16549f3856a11a44f94abb87ce08c455d4ab383a20dd45594b6d890e26525adc1cf07060d8a59ac46b13e528a60d68b7294232cd45088215046a28a259aca07143a0904514ca0d045e2862508ca11045a28a2489c1d1070a244c5ac4b1391be08bc47049c187022702559cab311b218bc31b8a4f0ae62b3629a851b03c119ae3358534958711ac315c62b03c513860d984e090f721ec2ec44e189c21622552c1dd0b5d2a6e1bf833b074d27264e4824b047e270a047c0b5011d247e1c8891e93e70dd44f94a998ff60cfc3ff4a8b95aa158230bc3810c2e0e9a53fc8f30486241a338c3450ce1084e1fe8212948f027c59a432987220ca24e8c84f068a206a4e4c9c9046627424f1c8e711be08c447049e1878a08a24e0ca8b0751185e30b862c8c230e9c3088308935b0e0433c49a9870207441b144e1851e07920a2c14509c121c60e889948ecb092c504469d8d420abc34e44e189c221c43b2497183a222524a5c37506e220c246cc3811549230608a88c090cf0764433447d878a11f205ec1cf03c5) (ReplayFast.packedGroup 6 0x73c0f183430ba1079e13c838d076a079c2d4c36f07ef0bac53741e784aa16a405f80f90c1a0e341da8279060e079c0f483a106de247c2118a0705aa126408b83f707ea1a3c47f460d860e0e341ac83b48bef29ac366801506ef29bc2c5821084ab095437843438bd61c0a12ac0070dae16a437b8433039e079c0f482bf03c6175c2fb825506860ddc53686da86cf0d9c2c9c30113fd001e34d86f10b26001c0ff4593820a1c0c37e859307121aba2c9c37b0d5e14c40f681eb0a9b03dc37343778dc60cf437b420b89aa07343204007800e1c0c10582e9871e154424a854c841b1aa435187010d55082e34d86f081af0834105801313c1001e382838901ee0744298833303ce07b40f5871d06ee17ec32d83670ba2183434389ff0db60ba4199800f0012001c38786f705f22d1427680d70b2603921bbc37706f61cda38ec333069e1c3e38786f68e3700f451c469b8d361bf4144c1e703d60a2234dc30702120ac415c869a85130dec144470f83a21b8c2c6c1ed03d20e14275858d0b5d1c360f381eb05720a26234828911110c1e08283068e0b041435746fb835a1642183c3070d5d16a6084869286cf03dc0f681eb06ce16a407d46f5884a184e04c80fd0b0a169c274868d169e08842e2c5e116910bce1ea82f507fa0bca183c6fd0d8e1c3436d8307070e1b8c37d8728860f1bf418386c7039e171459886c7039e03f404c86f70e0a0dec36b81090d261b7430986ba8b8b1bf438186c701ee1bd45ac837b0ba2171436b470d8a5e03dc0f681eb06f21c342fd86750b061bda386c1cf07120e1c38186e30dee160c2c88681035a15cc36186ff0b461aea382c52f01ee07b40f585fb0ba219d44c685270a69157e04c8a4c860f0c1c2af81e90dc61c141108a1c8e0b0c1c37186fd0dee1c0437d86da8e03079c0f684d306f22a8c2c146fb8d8e073c37e838b0abe0b3c37d87030aa21bc40f185d3149e222453686d68df71b1c56c85d116b11bd629781ed03d61b9e37a8366884b0884353411b82362d62183c3070ded021e27781d501c2021a183c38703d21bf4183837b0dae042436386930dba1aec2128703149a18ce04c8613894627d2212c633084a2a92183c0f7070e14bc0f681e903d617342fc85d30c2619fc18386c70bfb073c566455f81ee0ccc1a983550dc61bdc36d83870dfa0de40f381ed03d614bc269855f0bf91af61cb8afa8d6724b4089413d86f604f232dc1eb03da1732319c36106be13ac18341a9835a06a43ea45718fc6069c403456780c2196a0e9c1d3113622e426e88c88a770744559837503c214842938567135914061b9813c893702440b185711519123e18082fd12bd12362ec86010ba229140e8838106ea1c9c35b4479815a05ea21cc4690dcd108e1c68b1887bf257c4b182fd12c1006600c849a87ab006428043cd8032108a163c01910b9006e00c801a84ff006423c413f803209fa08bc0190919045600c853a8167006405940e78032123a03fc01901cd013e00c8438806f0064319402980320f7a013c0190051007e0278ae080330064013813b037d006601380190e361af200cc019003e009c09d813f00fe02fc08b811500420f541e6844f04ce08ac01b844d097212ec4ba89bb136a26f416389b0804f009c35945c783b6171a37ac57316b11bbe4a387351456092c48246e786f618aa370c3830d811b561aa83b48d9b125459e46c589aa2252360c2c116691ade1ba862a86570b3c1a7832a827f045c08a813e8953130422c84c2858f0a145a984a9058d030601e826501811ab617c898e8cbf29b4331464b8c96197a348c2d10559100623884008d1f1a3c11f823914551a3e50f825114310346068818d01c919ae44e85368c9b073c0f1870d1585179e0d9828e8ab312d42ac449d87e62ada0bbc177093909fe1c8827e85670734159405987e20162034c09100d1127e1678351093d16e61c88b66851f0a3c1d345b3839e219a040c433010116b61968af283ff0e3c0ff45ab8aa22a42299c38f123914b6326848889c7069c1f7cae90a690f761bc84d3066e19aa192c375063706cc5c1862483ff15441da419d94c22a6a0c5c9a116c2232a08dc5eb0ba1041e1a0868e81df0d3c5a540ed86ea0e9a045c26d02ae09aa039c3751129009e3628027034a1adc0f285d3149e0f341ee84e3022a1c1438e85330df500de1e683dd09c61c144f240278d8a009c46088930276045c08a86f50d9a01f4224826904ce098434886ef00e604540d681b3011603b401b897d0b7225e2076c9c70b72270a01bc3ef006e046c2d585ad0b62179c56f81ff05722732045c117022a25ac4d289a701162522039c9b1136625d44d180731369020604081e0804f23041158893085e1b1437a80ef06361b9c1a28027020e13a438786c1035a28a4040c5b30a59009e4608019003e08ac04080cb004e03ac0ce818b0d59009e00f802701d9067608b819c8637230400c801f021202020c5c31b064a14243538700820f045c0d0818a81df1bd400c801f045602041ea802707ba1b8436a810701de1ab438786c10a2606b427780e112c51b5637a86e1067a0ffc00c801f0456020406583d5079a112c1ad86e713aa0abc36a82a90e5f12d458e418b83161b02396c38313e5062e3968189031625620c4c18f0312268a396c9bf0312256a394c355160d)) (q (ReplayFast.packedGroup 6 0xfec0998021137226cc4da839f1379051601d8221073a157415484950aad00ee1ce810b0c0600ec25c8227028a0e741c885570d7a127413e8b03147e0c3c1ae83d507ea0bda01dc227016e05141c8839d02be00ec5448972844f05145aa415f94d2089c01d41458c7e0e74301860d0aad00ee0dc815f007602140a2460d872212545ae4603873a15720afc1a9037226d201dc15b0076057a2fec4811671173628f8a328a17121c52d44a587ea19da007c221001e1292196c2d514e503a61c88b3b0a120cb2007c39105520a9c5418331001e142c07444a587220aa45418aaf066103a607484a48b8f0dd41b9888a8b8b094c12388f08b8709ac01e82708b5b0e4407a8495062e2c622d2c49516990e4e269889485130e4c144458b93b6250c06188ec88df0ccc110889908de0e0c0e786130d4d15d65248a45134222c446540e384f2038c1524571839e26622b2c8790e9915361c18574801f0e4c007454b85820adc41141a98a9606a42a6454f8c8e0f2a2a6c7f503661f4a2a5c7e9035306a42b8453f86ea0dcc41344898ff2069c3f3432995060ca4198833309d22842237c84f068220ca006c5fd148a27fc52483ad114a14dc4c684c507d22b2c006446389aa137441743f78cea0ccc0808a98811f023c013436585820dcc048846d08c62b5c1b2828d0c0615cc2e183f688c718bc31b85bd0ae60fde1eb81c103c50f5e048846d02cd0f2626680d505b50f061e483d68757292c5ac436b86ea0ea4530856086bf20ec3aa83ab10020fdc40f835f107a041408d878886bf1d541fb881f06be0dac3c481cf03c6174c52783c10f610dae1fb8b65103d0d7e3aa83f7103e1f1c0e681050f121b741af836b0f622b0c41b43f7820a1e240e786df07ee1f1c21c88370a6620f41dec389039e10e41bd862b112a078c23784630ba2291433c88cb081613141de43f7820a1e240e7837b03e218ac41e846905d220da1e0c533071e09e425182ab06de0ebc04c85cb07720f04461858311650f0623583f70a6e160c1af8a4d10bd0ef6244864f09bd0dae1de83c080230dac1084007800e004227cc0070ac90036003800c89bf001c31043c3800e0f0a246c00715c511ce04f8b7888ab0bac156444182c62a321fbc87d15de22d21f7c5a513410f0613c838d06de07fc2a883f70bed0ef613c838d03fe154407a86cd06de0d54266802305b50ee61a382d302290eae41a810b0eaa20ec40083ab106e0ef43e38a5907710ef60e6837510721b143ee43ab860e20f41d587c716ca0ee63d88adb103d0eae1ba81cd15861ec21cac4730c96137a1c2c0990d990dae00b82da86cf07445218664820f160c5308106868707341b1430b8ba218b433a81e101da149c4524309888229045144073800e0e240ee81e30ba229142a0853f081601cc35b848d09a2136c22a4307891a2d6216bc50903d50a6e19981c48513142437c420d8a3214d20f6c1cf0b2105c62ae817083d70e5c1834101948a070a059c39504f21bac1b785cb05ae02ca004c39500fe0402003c00700121ba20f4c5ad014507161b58492838708842a0853f090213a42e2413d84f22d24071c58b0031002600486fc806b11ac3354009806a002407187030d5e040c3638693027a0cec37b413d827a1b6c1a086f6827b1b8c1ba8a6d0dae1c343788b410dee1afc0e186c309aa0fba071c3750a5e07b40f580f7070617ec2e880bd0d8d00d601a8009027a1b8c08183350672038c34986c70db61b3c15b81d10dae080413c829308be1ada09ec009027a071407b86ae838b0e041ba852f03da07ac2e686870d5e07741b3413d8dc600d61c083750a5e07b40f580e3006a1a4c08186af0a9a1b1a01ac381006a0adc16082bd0dae1bc4367827914b22d2437586b90d76120404c81630b8d038e1c08375075218dc2b98b590d8d00d61c083750a5e07b40f586af01ee17ec2e6862d0d0e168409e88cb134200d436b4009801207a437e838101c61b1a007c509038a2cea004c009001e1bf20e2c29b0661070e0d986be801f003c39d872b000e1ce41448724801f1c0c0f4800f03d20dd4184830b02061aa434c820d14da1a7c0e286a503861af2185c3750e2e1c2c185871516821c240d683ef09aa1c1a185c7170e021c4c0e28a6d0e210c2636386f703d20a2438083090bb218041d582b70e4629b43904309872628a418485090e3d0c2600383078a96153c24a855c85130dd40d9889d0c4907a600386e8838b0ad4144400f8706003a0e1cb890d2d038e1ba852f03da07ac1dc81c30615003e07b81eb03da14bc1ba85cd0c5e03b2004c0070dd200241ba86fc8013001c37481e903da002431d8a5f0c621e5a004c6fd00121b0c00386e906fe07b40f48343061206340e286c680130c1c29780070dd20dfc0f681eb030e0e1430680070dd20f040078009077a03e4071859b074e1b1c333862f038a13e4527851b0a690d0e00383430dd10e1600383850dd10c1e18386f68c1b1abc07b83b8838b0dd40e2419d86ea0674312458d8b1a0ab20e2c1ed03d60a3c0e181c50771163616980b2870b07a40f6837f0c210d0e52f8631074d0cbe01e86508657016c4f0832e860f0c1c0e1858c860f14c40f681e903d60e142758614800f001c363425584f600a2003c3070d9e041400386ae83cf0e2c1954007800e1b5c12a81e70aa2) (q (ReplayFast.packedGroup 6 0xc0c06980e483af04143a1417782ee04244014177821601fc08488208217208c41f81090eb2042c082878c8217212440286ed03e20ef207ec4eb122501fe234837b03a218aa03cc83f1112210a007c49902ed003629f800d0ffa01e43a880fd001e042c41182c116b601fa085c00d0ffa03f40078289104a1fb441381cb0d8a1f6203cc53f01fa042c03c800d0ffa040c5ad8784821703f400687fd09360eb207ec00d105200343fe853f104e209407dc1d107022acc29d830b0ba62914527820d1359020654782890ab901fe03f878480f30034007849f00f10036006800f010203ec15782b70042116c3a740fb801a003c03f800f001a2bac04080fd021603ec0eb884b06ca202a0ebc00d001e042c0408aeb01fa03ec04880bb06e626a428088050fd218bc2ff846d04ea0f6207dc3730ebe0e041d486370ae603ec3a6410b801a003c57583730f4e1eec0eb89c109da1eda07ec00f001a2bac1b9845b01fa26a43fc81cb03c6274443d40fd86e6202c3f481d704f903ee259874a8103040c006407f894602ec5af400d801a1e0403f87430ef22b6c3c8407f80fe03ec006878d0f02003c3c783450dfe2c2c251846f0efe13a43c181cb035a020207dc07f001a003c3c7878105121dfc0d681cb0f22077c238877880ff003400787930f220e0403f89f30f1901fe3c08059055e0f543c1400d94fa003403f80fb06e60e0c1d486370ae602f41f040fb801e0abc15a849f102901fe007800d07060a2403f810b01fa0adc3ae875b064a1d2203fc00d001e0a241c1837302160abc2e3807f08e2158433f8601074e03ec0e781a903bd03ee3fd80fb1109042e1b983a907c218dc2b9810b06d6213451487f682171edc51487a6801b0e74085800d07060dcc146884b15ae18bc527822710a10a36006828d0c5a1b2c007428d87060dcc00783a915ae0e9c1578333102a02c4212400d801a29f203fc3d50f5500361c1800f001a0fec428862f149e15843dd400d801e0dcc006828d07060ea4365862c801b0dcc00682af0f5201fc3d5400d83ba0e0c17c83a9132a27042a6862d0c5e18dc5248a4f0ae62dac02483e1001a1ee2146c2af051a171e1ea8818868b127c1a2450983a22192282c6750ac112ce0e581e2893f128c237449381622dda237c0b116710fee1b983a713a20f56058849916710a360ee838106e615842388675149e07cc522829b0666070c1a2427589020a3413a8492868b1e3c1a28782879b15843d0407780ee03321a8c7b50ac22122179c4b3020311a423687b8807719c440b8341101d008615a82b70eb1003e01d82f3001e00844138829104a20341a28ab28077003c1798021007614fc414807f0f0900ee179800f00420d4401d8103104e20a4412875107022acc185833302021952010c2f3001e00841d6c785104e209419287d88043003c3e1853f104e0bcc1fd8021104503ee16784950722088451f80fa831313a40c4400f8506003a1b6c3350a090cae12d832a8653096c38d40c182a20302184c45907990a060e786e4815f08e44cb4079901a0aec411400f80760abc179800f0f8220640af87aa801f00ec17982af056a0dcc03c800f015e0a040e8838100fe1e443c78ab306160ccc080428190a21e4c4278383039e0c2c0838a4910660a041d640af84420e445a0849516722d2451f809906da03ec057887f066617841ea8445118e09aa057c7910f1e1dec3bf8787039a1bea03fc1d100fd003e42387cb0f1a20540e68383015e003c3f981ad10921644372882d0503036424f40af8f1a212c03fc5fd12de11ba007c8470a122a3c00783330682298c167882c80f30dcc01d82b7055e0bcc2e380210c060e0403f80af00f224dc40b83090fd501fe3ae874502be1d1a03cc221072202bc1538329050201fc03c80cc8c07040c3af45c780760ad415b81030eb10e7e1ba828e86a307340e8888c85370e0c34385a10c5e27fc4658b6b13420e9c274848101b2026414d42f38ffa00ec17982af0ff50c9e2b087a885e722842e386030b8e08841c888a100761efc1cf878103b2125459c8b49147e02641b6899101f6221207ec7fd056e1d32079c1dd01e503ee110839106a20bcc1934021873a0b5c24d8021152103ce11083911492291407e80fb0132036459c8a83090203cc19846038f7e1e0440581db12de22142fec9910c2e02642fe45c78ffa00ec15b81030e99003e2cf899101b20264007439f8ffa0ad4402422788d214da01dc03b044e0e0c3e187cf06d61e8a113c03b044e0e7c5c58826873f0dcc113803b07060d0a01dc03b0f0a00ec3bd822700761e443bc815f839a057a18acad10c6d089e113838307c1089e3c0803b873e040c01d85c70f9e0c5411389a9111a2b6c43b42278ede1dc411387728077040c1cf803b062a180c2d180590ba61eec41485bd0881180e02c875e862b0e7416b83148077040c1cf853f0eba1ee4413803b13520d944288b411091126e057860c87f7073456186b708d21eb21cfc39f0f7d0f863fe880906d61ea21cfc103007624dc04c87fd10121d3424d87a8862b040c01d427d828a2702113c38106d5057e23886b6828b1fa42768806826706a418a405f95b6214202cc375135100ee4ed8021873a042c0dc81a900760e740a280990c06155c1108391092a017c5798a3f07aa0f8422284bd00b2) (ReplayFast.packedGroup 6 0x10963ec8425103d0d8e18a892a83e707cc41487d11016214454587ba86070cfc41641f388160d8c3fe83d510121ea40f9830286c70e4c205800d06c61f0c1b0881e86c700341b1843910762a2c3d844398726102c1b08363881600343e387cf06c61e8a21ac36d109d10c63fe83d503830dcc0e08806884b225c4124401801a20dc20083c28817040c3be800d0f121e440ce878e880327cc41d43fb8f621eec44b87b687df20240ce880687d31f1c3e7819d0f990f863e387bf0fa2225c3e643d981da1df21a2c92b068a2d62185cb050615044e1c181cf02250f5e4cc8a531221075e1b881d687ab0034400439987321632010c021000d0f0e006881e83230ccc0c843bd80762da21c9c53f000d038e2a885f6812f0e5c071409586f20e4a001c097000602521d6c3150ce90e560ee8991060216121bdcb010b9d0c9e1c0832686db0dfc19d85e686d7174405e436383e615821b0c5a312560d1618a85d0867f278c1b640f5902203d219ac4dd12e10c9e0e8828e85031a1c2d0862f05020e9a0f9c4710cea07cc18aca49148a0a062c98b6a834f069c14042d38c5a18bc5228a4f098e0aca0eac2d30515021e19d808681c30bac539408783aa038404383610b3d0a06070828081b720e406d883c86070c9c3fe42f3903e20ec2b087b0856b12645a642af855e0dfc29f88490f22202441381cf056a0d8a159c7ed0f4e15843fb42af801a1e2440f88370e5a20ea156c8ff060a243a14cc7bb10520dac428428d8472286a025ca3d143e0c144b44009815a012c00440f3956203cc42740218042152c3a841778b862d5a055c03d052902a613c80ab015205dc013428b872e0ab2144c477098509f61c88b19044a013c58e427586e2142a064c46b0191075e19f81d684ab0dd4462422788be2c72106c3d116e103b607687d483830cec0e041e789022bda0efc1c71631075e15e83a4839709e40e38af515ee2c642b384bc838f124413c8691022e013c103829282670c542c440ed82061ef43f185a30bb218041ce81c701da0d7c16b81cb026503b61bf833b01da1f920e5c00d0b4a07d20e3c7e50fce07161ba80fa838313ac46c405983a20dd40f78059066a0adc1bf81e3112a1adc2e88a4507d2244c2a084f1072904ce2ae81328347141c281804f034506b64ef868511d906ae13c8297156a29ba0d1c299052e081c12a417d82fa06460c885c501350646120824d049e23d20c5c903117e08ec47c417d94fe24020baca49134202640ba417784120a520b4caf70d2200620b3c39701622d8a0a2c1d31229044e0d9889081e713dc3fa40e583a223cc2d740db89da1fba064c48707a5031e2b382aa81231f3427587c680d32134275883a80bf06ac3fa400781e6001c089805f104a1ff4299882903a2078c2e88a450b5e207c1c585d3149e209c2c1881d069e0b3c56c80e480bf017c3d481090e9a0244299880b101211c42b086750cfa163c2df8167148a2924403874d038216bc1af80c90f3201a43fd80c708b61e02064ca750f02062c4ff812f0289017e299805f0f761ee40b586b5077a036a02fc1090a66017c064884d15b61d6a064c1d10212290c2d7835f03a2290c0f185d10ba6292452785610eba0244082879112662dac4d088cb13fe036404c80c880bf017c3af411381e6001c08982e902d21ff43e188290ea207c4072416982d21efc3d1874715b61f3a0b4c2e902d21ea4405874d101211042dd8a49020a17043c0416985d205a454587bb0e8a07c406d4169820a0ba43ae885103e21e42091c5d10b45044e08480f2821704643cc40f390062084079875710862b6c3d9410189d214aa079c8411006210c1bd81030f160c6c3ef40c9890213a41d981c4818f0e2452280f30b5e0d7a04dca0b144e0924481407982261acc27381b5100d001e00380791012210c064809b109204243ae8827057221343dc8101012202f415985d70f9e163c2b784a3018e167404c89290f41034e1c3855e8193212440481090eba209c15c87f703961ee4080809103c60acc2e885d30bae1f3c2e485bd0b1e128c58583d7018e13a442681c7013206b40be8123032101e600380c901a6208403c86810ae6168c55487c881a7032408480d3104a208c3d680e5039e22043ec40d381a61d6456d87b481a7034c0eb8adb01b704143bc40d3839e10e2064c0071006042440287a90ffa1d3415c846906f614e40488561119a100455e865714a219f44038457086210d4219848b0b1e194c06380c90b0201045674007800e211440588291096214421c81cf013b04143c9407f82121d7a003c10b00fe209c40488430212001c04d875d057207442a187cf0f72040404881e30ba2174c2eb8a49148a16f42c7856f16d627fc0b480c905e60364274814d03461e82003c809000e026e0828790800f1d7441382b90fee07441c487b90202024405e84af07de17442e984850906027404d8a49148a16f42ff8b6b13fe05a414580db09e6001a03fc10b02ee01fc40187fd14ee1d342a187bf0f521584365867480ff05dc085807f1042034c3f680e516b2174452286351049034e06980e5820a1e12069c1870ea22d642e88a4514921b4c07b8389149a2dac4ff88cb013a026c06c84e90816120c069881d03ce207c552882481a70de44b884d916b217442988971098a0f0c2cd85630bf6))))) (q (q (q (ReplayFast.packedGroup 6 0x3744038307109903760ce8897101102b60048851109e202c19281030f2500ee004875f0eb61d7419383810eaa041c05687528007000c01d80ed001203743e280ad07c103761b8803b000600243e880ed0f7e0cd43e740a1900229b43ff403b814202fc01d81db0702000c07680df02020dd406e835f14da04342d183430ba207bc4b882bd148a0ccc26e81c3101d04361c087ff0cde0fdc2b540dd814200ec0808375000603b406f8381033a043440385a30686174c15e8a4f01b9043600180ed0202067419f882e8203037c05080bf0076076c1c0810106be29b440485a30ba2176452286010a8212045a6883103ae2062080c003007603b440488971099037e00180a1007603b405f800d06be076c1c08101112e037c1b98824820307043fe40df904a201c15b83428143000c05083750076040c3a680fb0eb5028600181030eb900ee0018101014200ec07b8103039a0dd4004875f0b461764315860108be29b4563835f02fe206a050c00301da040400488330cde1a042b985a3101500ee0048025001a0d7c1bf88290ebe0dcc15b83431015000e001877b14fa000c01d879103b6068c3c0403b8142000e53e80030076037c3df83070f9601cc3e3802506ea1ef4536829b139e1f1206fc0030f9d00ee01d8003824e044c53e800300e600941ba8b1d08be14dc5278ad505362002001c383021a000c06f802514da044440040df86ea009406f8a4f034d043609987d48007000c0128375163a117c29b8a4f15aa0a6c0864003804a0a0c05f80030605049e0898a7d06ea07640128009163a1c64405412394da20ea089c10114fa044c4048073004a20ec1c885750245044e404838306ce2122088c367106d04361ce88a71146043413a41018012214207bc0091015037e1c1828081bb213440b83750b2e2b1a064c00903e502b6536800c814709e41c888ad04f90286004879280ef02941af407194da0d7a01cc3750689000e1ba833f0a6207641c180f70cca121c06483a30a161a1c344868d148a2cdc1e982bb06020bfc17d8a4f0222037c06e839508ce118425685f90a6a028413b856909a216042c384f90bc6137c00181f9082e05b409381c900e2060c0c0803880771f44004c1010076059c1cd80ed0df2125c089802500e602b423c80a314f61f7403b8008822700ec0b380ed16ca058c089803b0fb21d2456d87a482cf29f4012816700761ef41ec811314fa058c1c181cd004a040401d87e3070a0c2a0b1c03b0fc9040601d87e102020d8408981010076058c5b2835082c71e943a483650fb10406080803b0f7a044c099c025039a0aca089c03b0fa9040601d80ed14f9021e36087a88103021c3fe403b80760dd408080250102059c40382270f990206080803b06ea0e740ce84d502260c6c27181030f12082c040877e822700ec4888675033a0404012852f0f5220040b3839d0226040c3c0411381ee0b5c0b14101807629f408088070eb61edc56d882502262d943e64113900e2b6c4128375039a2b0c44a862b108e118c22f8ac703e9040601d89110d0215cc08081b303c9040601d8911033a0d7c006867514fa14bc1ce87a916ca29b405982d702c622141ae81b90352233a01dc1130206044c404884d036607942e985d9149e180401d87cf16ca00341c98a9b05e500ee404884d036607942e98a4f0226073401d800d07260db4179403b901221340d981e50baa15b41ce813306be29b405981eb106200ec0804133901221340d9875d03ca17643008a9b02661b444a582c1103209e442485cb07321b32089c791109a202408980990ae2174452483630eba0094169839703562bda1b1c809073a1b2434e88270f9e29ac366855c82c71efc0b187e886c3059c01243518fca1e943a487e10dc21df219dc6ff15f90abe157884886730dfc424837d108d0c9e3a4875d033a1d6a0bfc37f057a0ce41d2416382c605fa144c44705110c560658004816302c42dc4073804a01cc3ea83150fce040c3f2877d070a0dd443f833b0fc50c5603987d5004a0744159cb1d08be1adc3f2422795aa069e113853683470dd401282270c5501ce1f78025020601cc1bf839d05a60cfc0ce882f0f1e069c15981a303d50b4e012884d0f220e14089407387de0b4c0b5810302be225c379884d00e61e3a169c3ef05f20f84081815f112e21343c7837506c10ace3fa819d0fed082e3bd878f0f0206cc10542af833a211a0f9c7e702bf21440ce884e810f27cc4044025804a1f541f783d4804b102c00681f30fba00943e980870fc50096012815f03e61f943ec840b070627cc3f08497001a1f741c981cf055e0cec4c8839f013224a435941f38726102c0e781f306da0acc41241f3801a07ca159c3930816073c1b682af8816213435887b682bf102c006815f0fba07ce41d83251071057e1c9840b039e057c3ec836d1049057e0af87bd0fca2a2c3d2415f8726102c0e7800d06da1edc426815f07d10096012880b0816003441e87e710520dcc0e78434804b102c0ee8431001a1094012839308160e0c07c8401055e0c1c1a883630ce900961c9840b001a00943ee87e512321f4c18a85050f4900960f9816b0816003401286df00e620ea012c39303e6102c1c18919004a0b4c15983ad074d00962058393001a124c1fd83150ba219d401283cc862b0c540cf81a5064d) (ReplayFast.packedGroup 6 0x2b020b7c15502af070c49c415584ba0184105410d9306261c4a880990386055c0aa8189034225ac0bd816f0219070e04c897b11aa058e06180cd010d04ae12e831706b501ae25c898880932b144a88049027604ac2db857f02ae2354061806b128903ce1ef80f313d60c144fb40f385fe070a037c0b101ee02fc076806f02c5036e07980da827f005409f41198232058a07ac0230b5a03d4145428188be295213bc5f3043500de21080368457182404d406d845601b213ac22b086d09ce115843a828b08ac0a241278456049a091c22b0245044e115811283f308ac0fc41fb845607ea0fec22b03f904461158110843b08ac10e421b8456086a10bc22b042d08661158218849308ac1db409b8456026a051c2490145092e12580a2848f091c051426f857e028a122c2450145090e12180a2849f093c0514255867a028a11fc23f014508f611e80a2847708ec05142398472028a11bc237014508d611a80a2846708cc05142318462028a117c22f014508b611680a284a7094c051425184a2028a126c24d0145090621980a2800308dc00040eb8a8a03aa0e2c0c3038905c6017817081f703ec1af418386420f22081c3f50305038e2d580e281f7040c08480fa824304840ae416b8482028a094c129025605ac0c3838d155e0ed2113c31f064629ca10fc8e311ce12ac474420b883a01c6038822883eb014c10f405980b209cc05141f38562028a0f7c6ef014507961fc8a9e8003026c0bf8607000228da0edc8ad009d06be196804e80bf1d9c0d7805f100d06be0db81af0fd1062e138818b0145076613786610145074e1758a9c8147028c3fd40bb84f20e342518b0b08460aac05c8abe8147028c08480a3020a02ec0e9874f10321e0c239846b0f55074e05181d903ca001c40a8551020a075205dc7c10176001c19d81e48177028c0e981db103602ec3c141e583b6206a05dcab90176128c31c8b0a83b707940ed878283cb028c0e881e30ba217ac00341db820a028a0ecc10901450756583838f01c6115453741d38212073c1af8387000e1d3c526800903c602643e085d1071a17ac57b84a3103506e60c981b88393055c228418b8316074c0e481d511f506d61b4897e81d712e42a940e981da02840da80ac804309e401040b3883a248a001c00714da02cc00181b903220d741de89b6800724dc0758a6d06ba0ef4074855700061a0a0ebc103010d06ce0e681b283ab074c11b890683a7062c0e4824d046a23f20e4c251049e0a320c5c18b117e094c11e8a16838b08e40a241c3891e27b20e0c3a1116d06ce0e78852836316cc04a41a9821202fa0d3c283000d068e0e78b3115b902061a98080833b0f141e7419181ee02b40d980ec8153075405486cc8307099c01e8210830314a40b64171848a05c2001c00303a505fe001869482fb000c1e3417180060b2a0b6c0030bb9059e001878a82c7000c3d9415f80061f220a2c003058904ce00188ae824f000c1a4412380060d2a089c00305910446001834c821b000c4434107800622aa080c003105503ee001886081ef000c40140ed80061f7a06fc0031069037600187f08193000c42240bf800620fa058c003108502b600188408147000c40940a180061e7204dc0030585021e001875681030e2437a40078006001a039c05b045101c614e83a080df073c440406980d2173428f89f90a4228ea034c4cf0c52147c51a852713f501660be819100b2026c1228a0e80b309443b2403b8006051201ac00302e100961bc8ac280430e341b7400d845601ba004c3870db9000e0018025017e002401080350fca0dd43ea81d1001a26a44b886b703de0af4267845f06661f5c5848a5904f212645a487db0efa09541af400d801200d43f283750faa03ec01084a7004a02fc00687d906be2b6c02c40398932028a01ac0210012009405f8003006a01a41ba80fb13520adc15e803906be00ec1e14039804a002401a806906ea03ec4d482b70042129c0018071007229643c74039801200d401c806880e30dd40e88381000605ac36987ad03c625c435b89130ba2136c268846509ea2914246852d0a8101a600481d10702009405f81e30ba2176452286010cf215042808481104e01c415e881904f22d24034835e80e300940048501104e0e0405f83a9129601c4034c00905f201a201dc2b5102d00d601280bf07de0d7c0068021000600d415e82b50ff500d6404837500120e041d4862f149e244440340218012008401a803b10920dd407d8846807700240e881e30bb218041c08025017e06c4183894b14da0d7c3688031103100d60048381004a202404388048043002401280bf072600844d4839300120e0401280bf00420ea43178a4f001a0d7c01a8081067100d63f287e111121f62004c003001200ec3c98073006a2964425403581ee0024428837500761e4c01280bf000603241af87bb006a2bac24440738012202c0048829004a02fc00682b70fce0d7c270884e807700941c1803b00121f9c42880bf02be213c1af810714da20ca01dc3830012009441482b705310096004803b004a1f943f387e3038a1f52012c0ad00e6009400180a1100e20e442683070162211a050c0ad00e6009406e80a103a20f5c09140a185ba028401240dd8702252c06e81d1036603ec14783411061037640488850ad61ffa039c073055e)) (q (ReplayFast.packedGroup 6 0x15c0458979081e01b203ec01b01d22544061805d12ea0be4002825b12f201f4578408b80360be4002897b018625dc48d805712f20984151809312fd015e02e89750186000410a808b00ad03a6061800112fa0bfc4bc826112fe096c4bb83e700ba25d449d8b2312d6102417c897b000a0a8c0da82750c8a18240d3809a80bb030c000897d00ba25e4130825b12fe25dc0c0894480bb030c000897d05fa0bfc4c3895100ba04ec0748199006e25ac2db8053082a09da074c00112fa0bfc4a882f915e2001202ec00112fa0bfc4a882f9000a2dbc02e4057800225f417c82ff00ae01f6000897d05fa0bfc03e898680af015c4a840c3800225f40618979046a25ea06ec41503e9030e4bd800112fa05ac126897714e225fa049c1b50125006e17c800112fa095400d897f131203a428e85230a52261c4c28975085225ac2868007050625ec061897900a6007a061c25b14dd028e4bd81b50135006e000897d04aa0cdc17c80a300360984133897905fa0bfc4c389510836040406e89750a4e26144c484c90ce60fcc28680290a8e28fa051c00112fa095417c80070146261c49d82fd0a3225444bc898504b20fcc1c6893f04f20084265830901aa01741a340a3800225f412a800705060cdc20d80c312a20bfc4bc826104b223544bb8043005e07ec2f48581001a04ec49f80a312a9030e20d800112fa095400382f9018626142938975032e144c26680208187106c17c8001099219cc1f98b2f0a2600a41c781ff033209ec4a786a115ea05641308b1a803703a4000897d04aa0cdc17c8101000e080400d841b0186254406e819112e9030e000897d000e0a0c12a8337020208044bb88d5005e07ec2f485810086003409d80c281bb2cbc0cb84d705e1006e000897d000e0cdc0808255130e13bc275851901ba03244c283f3158e006c35e83c081d32354000897d04aa0cdc17c897f0a3a148c2948987130a25d4214896b02ba173c02280070f3601241008976818324bc2e740a3800225f40518445094e25ec017809b0c0e29941df80c103f502be2038523015d00de0c38199006d030616e8a67130902be091893d0439029e0918619152e0862041c2df077e2974088407d832e2542032c17d130d012601783e707d6001c2bc8283015d00de56f896a8057116401b400181d2000200fc36902fd00060158977003e00044bc825f11aa00bc024897f12f601943218a65034e2a52036c2a3130501960368065000225e4024897f005625dc1f3897b003e0a8c1b48983080609ca036c939003e01244bf802b12ee00044bc825f11aa01944bd81a709f5019600f800112f2097c46a897b009225fc09d85cf029e25d40418b01032a25ec0058369017e13040f58556800300ac4bb897b009208540ec8065000a246c036804912fe0a1c03e800b06d2000203ec04912fe04b42ef8a97080e007c4b58053043501b6024897f003e04ec03e80870182029c0368642814f04ec024897f080e0f9c00f8abb04e606d410d805100a625444b5815102e625d409c80a68183101c1f385ed0be62994324827305720d5c16e81f880db2994096891a80cb00ac4bb897b003e0be4024897f080e246c09685df152e085a015c01f009225fc13288d5005625d40b0814f014100ae00f826511aa095c4bc8047009225fc203806505f208742f885f50b322c840368157018205740158187032625444c7894481830124005896b0b9e2b7c0c381ba8107058c49c406d803e099446a825712f2011c024897f080e0be410e85ef0c1225ec1b4811300d7031448d4065803e099412b804915fe001a00fc04912fe007c46a825112f5007e0328975009225fc4bd8243046e25dc4bc82ef007a0304592805b130a020c4b589870a2e131409d801f0452001419583c505421154107401f809225fc20482f90632254400f818f15c90196024897f034a25ec121823712ee25e4177803d164a016c4c28083130e1494262813b02b61014331842b00ca0be41ed895107f206344c084fd095a188c2a74049809225e403588d504d201b44bd822d12ee040c01e834f00aa0012036c06b11aa09a4024897912f608b44bb8103124e29b41ad406b92f626241d9804912f208e4035826312ee00bc02380bf00da0ae4075821b0bda29940fe81fb07da0b7423d898481d72624208840d130e260c2a2855a815f29940fe406d931201244bc8239020e04ec1318977005e011c03680af0aee260c54b80eb130e104410d410d954e0512083c0c301d30ecc4c440c381d206fc4ba406b809225e411c826312ee129c224806b1272030c0c285ef0c12026c142898109762622061c40d082a260c005896a80d7129c11c8047018605c408989810c0a12d454b8983081a086a024c25d021a23544bd824500922aac4bb404982762b144a8825d00d60434083815312d604ac2238125130e007c2da8599031e104c46a80491272159c3568944824b043446a806b04ba2a1c009838d12f609144bb821108aa0492095c10d11aa107412e862712ee09144bd410782b2041c331410d80d60ffc083c30d0042001a035c41d158a09744bd812b02aa24e40b783ff14e20c344bb817b026601ac0868ac9089e261417b83f1128a26041728285020d04ce0bd816f0256261c4bd841d04ba1a2c05f81c9130a07cc4ba851b026505ee0b783ff04ba) (ReplayFast.packedGroup 6 0x29b40034035806a08b411c88f6806b23fc1228a06805f272c4e9823311d900b6016839b000e09e45b2802f00560ba424a86cd0d7a064407b80ad0006057c58c80b709d2109c06f81cd07ba08a408080ed05022bd2017c4a7020a00d40eb402d820a02c200cc019005a1e443c0877b039a1e3c0038095005d00b600c87810f1e0d7c0038791161613a40168777036e0f74017c0310f0d00b60b380070f221e3c58584e9094627d413c8afd0b9600840978115077203543c3819b07b9006600c802b02ce0e3c3c7835f04aa09040168167075e001a016c74304de059c003877b005a12044fa8423002a159c58e8a6f06ee0384513402d8f0212c4568865c8033059c00385330aa207fc00c86cc805700ac05f8007100a041408d878c8057007c016802b0f1900b642481a9100a073c42380bf000e1d6405e80950ba220b4524827900ee2ccc0d186330f9500ae08280be8033001c00a8279006e00bc02a81d5051600ac016854901de0e8416a865100320fc40ec402f800e09e41c7835506a603d40174037963a001a017c36f005b001c082801500561524016802305b60f0458e402d85460e3c1aa845503a601542ac81d8805709e4011838f099a0c3c2d482da803f032404e87bb10a2202c0e7801f109600ac01288328057202c00f800714da20f41c380c9071a09e4526809903560aaa00fc01f000e29b441e8387101600ac3e880c90dba01fa015c02d005620f2016c039000d00ae40580c9000e0e340698b66803f214440581cf10660254427401b85da051a006c04f03950016435886d09a621ba000c00112fa001446a8053001a001446a8043008a25444b5801b037225d200dc00511aa01144b5804712f210ac0218951003e00044be85270a4226145428986801b007c00d800511aa00044be802b12fe00b44c38519131226140068007005e25dc12c897915ce037c2fa8581006e04ec0878b4c805f003400f801b01be07dc000800500c500360208979000e001446a802b12fe09644bb802f083a00044be8283009204ec006806d0af101264c4899b127d0106000897d003e00b44c38519130a2624015897f000a235410a8ae7000e17d42c080370276043c2114037800a2354028800c805b00ac4bf802d08920102016c007005625fc01b8201005a1a844c2402d805a25e4003802b12fe00dc1fa820100ae007c00d804908361134000897d0a4e25d40a9821912d617d420a8b210252108a02bc01f14ce04044c284d3016100de002802d006d012609d8041805a25e40038283005625fc00f801b00820fd457c897b094e086411585ee8083001401bc00104d900b6015897f003e006c00288d5000225f412c8977005a26141df82df0bca1874093402d805612744bf402b803e0014000897d085e14a428e8975130e00ac02e801f000225f428e89870a46261400288d5000e01244bb83fd0402299a015c001085e00140c5401f800a23540158975003e25fc0b0814f0f3d007e0158975000a235400f8951008600044be8037130e24ec01681230c3216540688944806f00b40038283000225f400288d5006e09644bb802f0106015c4c282dd162e24fa01bc00112fa001446a801f12a2010c4bc82ff014d00b600288d50002014c4be402b800a2354000897d00a6007c4a88945000a2354016803712f2010c000897d0056107412c897712f60b8408880570c3e0a142c08981001a04ec4cd89888057001446a8945005a00dc4bc801f12a2010c000897d12fe05b44bb897b008224ec02e800d0afa15fc30e86490222092417184ad036a261401589808083001446a8945005a00dc4bc801f12a2010c000897d0246186430f85950b02263c020800c80bb04ec0604041830e04ec1bd4037800a235400f8951008600044be823d05fe05f409189870c322a5c10e8407082a25fc4b5819502a606f200fc07d000a2354000897d00a6007c00288d500d625ea00fc00511aa007c4bf825912f225ec020800112fa001c0be89930506261c2bb857b0afa16c4304861d006e0714091843f1271010600288d5000225f40208053849e25ea020c13b003e25fc00288d504b225e4020896b028625d40298987032e06f2029c00511aa00040be897c8083007c4bf825912f2001446a800112fa29ec032401f800a2354000897d085e007c09d85cf029e29ec4ba8987161e05f44bc401f803e19240298040803f007c02e800511aa00044be8253000e0804217843d04920f941f18985130209c4113829112f6196414f81b480bb00142178409080a25ac4c381b902c229ea029c00511aa014601689448083182c2bf80070506001446a800112fa094c217800d008224e4028804712f1014615180a2803f10bc002800100b10016061807d04b625e4133897f080e0014000897d003e25d4294805c803f01444a880c300fa096c4bc826712fe101c002897b000225f40dc800712d60a0c029801f043a02bc4c485f1130a1874091851d130e065c28a4051818601f412d897904ce25fc203803d000a25ec000897d00a2022405785f1130a187409181270a3a0b744c38b170426260414184ad02fd01f6537800680db299403681fa80bb01f402e85f080fb001410b80c280db0b844a2405d8c3a048a002c2f9062a001202bc11114ba07ea002c07d00ba25d400d80e912a206e44b582f9000a))) (q (q (ReplayFast.packedGroup 6 0x30c43940678f0e216442b885503660252002c00104f2005c0558005052e03a4265804e8083001c00080ab0146010402b8017113d015e04487610ed61db43b181b10ed1005e044801700a30ca403e401781122d1c0374013802e004c10488b6809b202423587a8807b01ec03a802680770774040403585b20082005c087001500ce064800b801601f2017c04d000e0144041400b8112001c005803d0652040a005c0bf001610bc075802f000e241412188f7085e01b2017c24b04a22834003802f01e60d62017c05708a9002e0178909017e001c005807111fd002e0178909017e2574003800b0076241410a8033006a02dc06681af07ea01dc1dd808d11ae23440b28a670f6e1ee43d784d31219002e20f841d0836000446d88ff020e063c182800a805f02fc4ae8067145600bc4a6800700e228640358a3100ee107c0008669135d01de0388627006602dc0d7861b066101ae003807114320fd420d806b006602dc06681af077628b449a897b02ca299c3db87b90f5e134c5174071883a01e402b807115ed00be01780be80cf02fc03b8067005f00bc02b811b000e107449f8279096a024c0634067817e0fd400380670107037c01080a10226045a033c00700ae046c03380798e5e046a03bc007048a040405f806d80da03c41ac406d81e603aa033c4bf01160a445398017002608240e0404784ca234c4b38047018a245a023c00704ae0994131828311a625940238969080e020c4b3405b8142037a01fc089007e021c075803d0206001a01fc0e3002100ce003803f0112085405584e5006600f4537403f842a00fc00380ab0e5e2c6201fc21503160d640ec82eb00f1002e06e8ade800304ec0058a6f1556000401f809c809301dc036403f80b62caa005ca6f0016021c06a813b007e032c01e8b56807f037c005813b031612e4252400b827602fc020800104f2002c06f803f06b22c744b68a6f03ca044201fcb1d017e002c06f8001027625b453782650359002e00580be801f29bc12b8376801704ec02080ab14de095c07d4001811229bc09d800b019e10ac13c802101de080c102800101ce0b6400740018276002c077822106be033c01f842b023e01240338a6f165604141028203026e2ae4010803f0016033c2158067011e0b64014827f161a05e404c8001021600ac0d1821f08fe03143a140ef81de04ec0058067023e033c27f8b0b02460472077c13b001629bc067827904ae0e8408e404981de04d407f8048823f04ec005811f155629ba08fc13b007e002c033811f165629ba01fc03f14dd047e08f80010292052c473411f823e0002005c0d50016037a091c0ab014600e42aa411f96ea237206bc05901ae062a03bc07711ca09444ea401d957e0074408411d8cc603540b980de820b04144bd411b883a00ea08cc08906bd044e16a82d106b1044605b85cf15020eea085c7d502161ea2073c04f01cd043e0e78508821b2c7406f84b7017d042605581de820f28945188239121d03ee58e8a730ca203ec00b801303810416471814d13ad040e01980d4820323dc1288a1281eb09e405580c701bd015602d8ad300aa0302071c0f5010e038a07dc291115103de020835881eb021c07a822d0486287a071c0e301ee28aa03cc021000d01060438089015e06fc03c8085008103ae08080eb01f608e448441019456286411f890481f708dc07540f581c6281c11b8a1280a703d402940f78462286207ac0f5045a091447040f591be08e44e140f3861a0082078c2eb004103be20e80bf04f2266c555829281d7287c12888fe8143106401d407180c201c2008c0eb0021013605f80a1009a2c62076c4eb003d039e01480e708b903ae076824d01d503b6076823502d62812076ca0b045e285a075c0110476091c50040e99262276406288ea802300445048a03046e283a008c011142a08c45134011845a090c50d40038022000a016c02d0005008601080028103020400140e585d2000a071cb7f00050386071800281bf108c00140d58cda000a069c6d5000503462998002819b03bc00140c98e52000a061c5eb000503064fa8002817f2c1c00140bb94ee000a05bc38b000502c61a78002815f0d5400140ad86a6000a055c38d000502a62a88002814f041400140a3876a000a050c3b10005022e070865080ab09e405580548113042400140878766000a037c0030cda001a031c35f01e214440794037894210b2001c0370006059c03780ac80770144225403781ee022c04380370192018c0548006806f14e40588557006e1304261848108be06440e881e11622176a01bc03701160744043819103c217445248a4501122684465809909020aa41ff80cc806f14e42ab80370075027608f85ce812709e41c881da811b242c51682391441022e36c80898006059a041c10d043501fe046829480232c74145827914de0ddc1e0814101762ad409f801080ef094c12688e280db239c4eb824f13b901ae0288452805b0d4c5834003805a007c07b80f9015a03b444b800301f501963c8878f0f0e03943c04063816200b40c880f7020202b40f68166809b0144026405d800e041408e800101420464076405380a6271202bc31315d9014e47182331399014600383f500930fc449f4045927e001a020c04111de27c411c825113de2aac4fe404191de27a412289f0806f) (ReplayFast.packedGroup 5 0x22400a800e8037022405580ad04f2021c535828b0b96006c4088023001e0a9a00dc0871651005e0c18b28801b02243a6400181120034072801f00020d7c07e80890eb6005c053878e802f0224072801f001a2d642e8800106be244c06d81f1006e0242006c80701120034000835f01ca007c3a6850f0d1a169c59980ba801b1efc00380ab0036005c596849916ce09e458c847708ea088c01480350b960452000c001010e006c11080448003003404480ab003600b41af80010c7a029c06c80d301ca001c00f806503ce2cda000c001000d0036013801a80030224055805300a20854023835f00020a24141801b002e12a426080bf094e1394027803d04ca00344ae804b00860c14024403d8036005c00081d900fe00f2029c0010512006c00b84c1006a045a028c051003602fc12b8a6e80a3006c00b8001051212a4260804f144a02ac00d8017143e286400082890506130409d84a704f2045c04d84cb0c16288c32483ca809f02ac2108279058d01260bf8a30808f00b400d4045821a001a020c08703dd00de0ba8000802708140094027802e2c9a00ec31d0039004613580108037022400d80a7004e007c01b87430ea61d6c3a6875d03ba16442c181a50aca067c33a4037804e007c00d80a7006e01045ac87808083006c013801f006e077402085a1149e078c40388090b061ffa020c0ab03ba001c4d085c101322d9c3df87cd00731f3c04a87c4806f001c05385d10ba6293c06187870f22160c3c740278112001c070801b815602240038109038e09e4536865f01ea0a5458e820906520484000401788920002006c2ad008d00165ac85d10186001a000c00501561264000800716ce2c6413c80b5017200e407b85cb04ae088c013893f006a013a000c00d002e02ac00280d1000e2d9c000809910ae21b443a83ab1341005e00b80ab000a00dc00d804100b2001c5b38279016a02e401c8229040a080c013803501cd0106044803700a2006e04480050932006a01bc0ab000a126401b80bf09762aac0224017800a12640558017083a00de58c8006802f02240028499002e109c00dc18b055205dc04240178112003400284990156034400b8037054a04c42f081bd00be018a00bc08907a202ac0028499044608940428059002e0a7400d81bf00d1005e0558af7068e035c10682f4801b29d4002c05d0112005c0028491001a11f405984bd0552110c00a892500a50036002849107a2005c0558b1904fa107411180f7009100160038041015202ac0028a6d0d220032002c00100ce0014035805710d207c443a400581120004002876280d7000403385b30f42000405e80950ba2)) (q (ReplayFast.packedGroup 4 0x324003800514d60a2c00b895d001603544e98023060a20444f3400b817e032412f800f004d0016003801f018619d400280108003002400982410016001c4eb8001005d00260538008801b00ec00f4009801a002400d884d100e043c0038013017a174406188830c9a009406c80331179003640380090036043c003801310c602fc42d80250f0e032401440098f1e001c0018119070e001c4038a4d0012026406084a30f99000e0068a6d002a000a000c001023500660448018801709bc00540098012002a013c58b0015008e0448022803b027c005401b80021552009c00100550046404804d163e1ffa006c28b05aa04f2005c00701121d140008089001600343ac80a7004e073c3a980250eb9000e58e8003065e29ba001c0010006037c050818a80070224000811b00b219441458013063e00740f4800280172c74005803100360f14490820707e20b3c02c80730021006e055801b02d202ac000801b006209e40528691012e01840ce82288037007c053802700360032013c0890e85002e044800b004e02240058753005302ac01484550002046c0588055008100a6000805b007d009e0578752802b0d6413c828b07420b5404b400b84f2005416e83590622002a00ac0a7002a02240068743003e006e061836a802b029c16e801a801f) (q (ReplayFast.packedGroup 2 0x3f43c4400b801600340f1400b801600360e8801e80171744522853d003d00160008007000a0464001800c800b00241c3801300020014003801b0016073c0188a4d0132007406084a30071002e0038001006200240098809000e008416687ff00220cdc1bc84d30cf6183c17381f714dd001607c802d0232) (ReplayFast.packedGroup 1 0xa7000a000400380030031000600080090232006c0164009801203b40028781000a00240058481000e007c13c80011692))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17849 : (runProg 6 (evenMask 217) (s17849,get4 s17849 0) p17849).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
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
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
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
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [12] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6505 := (m.poolC false [27, 43] [12] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h64 h76 h78 h80 h88 h94 h103 h104 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u74 := (R u94 (R u80 (R u78 Z709 78) 80) 94)
  have u70 := (R u94 (R u80 (R u78 Z711 78) 80) 94)
  have u110 := (R u94 (R u80 (R u78 Z713 78) 80) 94)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u94 (R u93 Z1484 93) 94)
  have u89 := (R u94 (R u93 Z1485 93) 94)
  have u85 := (R u94 (R u93 Z1486 93) 94)
  have u77 := (R u94 (R u93 Z1487 93) 94)
  have u125 := (R u94 (R u93 Z1488 93) 94)
  have u30 := (R u94 Z1500 94)
  have u96 := (R u94 (R u93 (R u78 Z1529 78) 93) 94)
  have u90 := (R u94 (R u93 (R u78 Z1532 78) 93) 94)
  have u86 := (R u94 (R u93 (R u78 Z1534 78) 93) 94)
  have u126 := (R u94 (R u93 (R u78 Z1536 78) 93) 94)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s17849 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z5006 u12 12) u76 76) u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1749,(R Z7733 u104 104),Z1749,Z1749⟩,Z2575,Z3677⟩,⟨⟨(R Z189 u76 76),(R (R Z5501 u86 86) u126 126),(R Z189 u76 76),(R Z189 u76 76)⟩,(R u109 (R u103 Z1912 103) 109),Z2787,Z3879⟩,⟨⟨(R (R Z776 u77 77) u95 95),(R Z6856 u104 104),(R (R Z776 u77 77) u95 95),(R (R Z776 u77 77) u95 95)⟩,Z2199,Z3037,(R (R Z4118 u12 12) u76 76)⟩,⟨⟨Z1316,(R (R Z7507 u24 24) u88 88),Z1316,Z1316⟩,(R u45 Z2385 45),Z3359,(R (R (R Z4926 u12 12) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5024 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u103 Z1796 103),(R Z7790 u64 64),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u113 Z2612 113),Z3733⟩,⟨⟨Z314,(R (R Z5723 u96 96) u126 126),Z314,Z314⟩,(R u103 Z2021 103),(R u103 Z2832 103),Z4016⟩,⟨⟨(R (R Z934 u86 86) u90 90),(R Z6950 u70 70),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,Z2231,Z3062,(R Z4435 u90 90)⟩,⟨⟨(R Z1410 u89 89),(R Z7566 u64 64),(R Z1410 u89 89),(R Z1410 u89 89)⟩,Z2446,Z3462,(R (R (R Z4950 u12 12) u76 76) u126 126)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z5048 u12 12) u76 76) u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1829,Z2654,Z3793⟩,⟨⟨Z357,(R Z5855 u126 126),Z357,Z357⟩,Z2050,(R (R Z2891 u88 88) u104 104),(R (R Z4074 u12 12) u76 76)⟩,⟨⟨Z993,(R (R Z7107 u24 24) u88 88),Z993,Z993⟩,Z2254,(R Z3235 u64 64),(R Z4732 u126 126)⟩,⟨⟨(R u29 Z1474 29),(R (R (R Z7642 u24 24) u64 64) u88 88),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u49 Z2502 49),Z3533,(R (R Z4969 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5298,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1854,Z2736,Z3852⟩,⟨⟨Z531,(R (R Z6820 u24 24) u88 88),Z531,Z531⟩,Z2151,(R (R Z2993 u124 124) u126 126),(R (R Z4098 u12 12) u76 76)⟩,⟨⟨(R Z1041 u88 88),Z7346,(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R u45 Z2298 45),Z3320,Z4768⟩,⟨⟨(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z7681 u24 24) u64 64) u88 88),(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z1629 u16 16) u30 30) u64 64)⟩,Z2522,Z3633,(R (R (R Z4987 u12 12) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R (R Z5010 u12 12) u76 76) u96 96) u126 126),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1756,(R Z7741 u104 104),Z1756,Z1756⟩,(R u49 Z2579 49),Z3691⟩,⟨⟨(R u1 Z195 1),Z5542,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1945,(R Z2810 u39 39),Z3883⟩,⟨⟨(R u80 (R u78 Z818 78) 80),(R Z6873 u64 64),(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,Z2211,Z3044,Z4207⟩,⟨⟨Z1368,(R (R (R Z7511 u24 24) u64 64) u88 88),Z1368,Z1368⟩,(R u45 Z2398 45),Z3382,(R (R Z4931 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5028 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1815,(R (R Z7802 u64 64) u104 104),Z1815,Z1815⟩,(R u113 Z2616 113),Z3741⟩,⟨⟨(R u103 Z330 103),(R (R Z5740 u96 96) u124 124),(R u103 Z330 103),(R u103 Z330 103)⟩,(R (R u103 Z2026 103) u104 104),Z2843,(R Z4039 u124 124)⟩,⟨⟨Z959,(R Z6957 u70 70),Z959,Z959⟩,Z2237,Z3072,(R Z4520 u96 96)⟩,⟨⟨Z1417,(R (R Z7572 u24 24) u88 88),Z1417,Z1417⟩,(R (R Z2459 u16 16) u64 64),Z3467,(R (R (R (R Z4955 u12 12) u76 76) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z5052 u12 12) u76 76) u126 126),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1833,Z2673,Z3799⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z5866 u124 124) u126 126),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,(R Z2055 u39 39),(R u113 Z2921 113),(R (R (R Z4080 u12 12) u76 76) u96 96)⟩,⟨⟨Z1003,(R (R (R Z7215 u24 24) u74 74) u88 88),Z1003,Z1003⟩,(R Z2264 u12 12),(R Z3258 u125 125),(R (R (R Z4738 u12 12) u76 76) u90 90)⟩,⟨⟨(R (R u29 Z1483 29) u30 30),(R (R Z7646 u24 24) u88 88),(R (R u29 Z1483 29) u30 30),(R (R u29 Z1483 29) u30 30)⟩,(R u113 Z2508 113),Z3572,(R (R Z4974 u12 12) u76 76)⟩⟩,⟨⟨⟨Z160,(R Z5337 u124 124),Z160,Z160⟩,Z1864,Z2748,Z3857⟩,⟨⟨Z556,(R (R Z6825 u24 24) u88 88),Z556,Z556⟩,Z2158,Z2999,(R (R Z4103 u12 12) u76 76)⟩,⟨⟨(R (R Z1121 u24 24) u30 30),(R Z7387 u64 64),(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,(R u109 Z2318 109),Z3329,Z4792⟩,⟨⟨(R u49 (R u1 Z1675 1) 49),(R Z7696 u64 64),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2527 49),Z3641,(R (R (R Z4991 u12 12) u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5015 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1762,(R Z7753 u64 64),Z1762,Z1762⟩,(R u49 Z2589 49),Z3716⟩,⟨⟨Z263,(R Z5579 u126 126),Z263,Z263⟩,Z1956,(R u103 Z2819 103),(R (R Z3974 u12 12) u76 76)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z6887 u70 70),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2219,(R Z3048 u124 124),Z4219⟩,⟨⟨Z1382,Z7529,Z1382,Z1382⟩,(R u109 (R u103 Z2419 103) 109),Z3397,(R (R (R Z4935 u12 12) u76 76) u126 126)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5040 u12 12) u76 76) u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1821,(R (R Z7817 u64 64) u104 104),Z1821,Z1821⟩,Z2633,Z3760⟩,⟨⟨(R u103 Z336 103),(R Z5809 u126 126),(R u103 Z336 103),(R u103 Z336 103)⟩,Z2042,(R (R Z2865 u24 24) u64 64),(R (R Z4056 u12 12) u76 76)⟩,⟨⟨Z980,(R (R (R Z6979 u24 24) u70 70) u88 88),Z980,Z980⟩,Z2241,(R u45 (R u29 Z3121 29) 45),Z4608⟩,⟨⟨Z1424,(R (R Z7633 u24 24) u88 88),Z1424,Z1424⟩,(R u80 Z2471 80),Z3498,(R (R (R Z4960 u12 12) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z5056 u12 12) u76 76) u126 126),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1837,(R Z2679 u124 124),Z3823⟩,⟨⟨(R u1 Z408 1),(R (R Z6730 u64 64) u70 70),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u109 Z2115 109),Z2953,(R (R Z4084 u12 12) u76 76)⟩,⟨⟨Z1023,(R (R Z7308 u24 24) u88 88),Z1023,Z1023⟩,Z2270,Z3298,(R (R Z4742 u12 12) u76 76)⟩,⟨⟨(R u29 Z1557 29),(R (R Z7654 u24 24) u88 88),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2512 113),Z3614,(R (R Z4978 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z5373,(R Z166 u12 12),(R Z166 u12 12)⟩,(R Z1869 u104 104),Z2754,Z3866⟩,⟨⟨(R Z561 u76 76),(R Z6840 u104 104),(R Z561 u76 76),(R Z561 u76 76)⟩,(R Z2183 u110 110),Z3011,(R (R Z4107 u12 12) u76 76)⟩,⟨⟨(R Z1172 u24 24),Z7499,(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R u45 Z2330 45),Z3337,Z4817⟩,⟨⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7711 u64 64) u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2549 113),Z3647,(R (R Z4997 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5019 u12 12) u76 76) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1787 u39 39),(R (R Z7775 u64 64) u104 104),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u113 Z2602 113),Z3725⟩,⟨⟨Z300,(R Z5643 u90 90),Z300,Z300⟩,(R (R (R Z1976 u70 70) u104 104) u110 110),(R u103 Z2823 103),(R Z4007 u96 96)⟩,⟨⟨Z894,(R Z6946 u70 70),Z894,Z894⟩,Z2224,Z3055,Z4252⟩,⟨⟨Z1406,(R Z7538 u64 64),Z1406,Z1406⟩,(R u109 (R u103 Z2423 103) 109),Z3427,(R (R (R Z4941 u12 12) u76 76) u96 96)⟩⟩,⟨⟨⟨Z61,(R (R (R Z5044 u12 12) u76 76) u124 124),Z61,Z61⟩,⟨Z1825,(R Z7831 u64 64),Z1825,Z1825⟩,Z2650,Z3767⟩,⟨⟨(R u103 Z345 103),(R Z5844 u124 124),(R u103 Z345 103),(R u103 Z345 103)⟩,Z2046,Z2871,(R (R (R Z4063 u12 12) u76 76) u86 86)⟩,⟨⟨Z988,(R (R Z7083 u24 24) u88 88),Z988,Z988⟩,Z2247,Z3211,Z4675⟩,⟨⟨(R (R (R (R Z1462 u76 76) u90 90) u96 96) u124 124),(R (R Z7637 u24 24) u88 88),(R (R (R (R Z1462 u76 76) u90 90) u96 96) u124 124),(R (R (R (R Z1462 u76 76) u90 90) u96 96) u124 124)⟩,(R u49 Z2492 49),Z3506,(R (R (R (R Z4964 u12 12) u76 76) u86 86) u126 126)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5206 u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1847,(R u113 Z2708 113),Z3829⟩,⟨⟨Z512,(R (R Z6806 u24 24) u88 88),Z512,Z512⟩,(R u109 Z2128 109),Z2963,(R (R Z4088 u12 12) u76 76)⟩,⟨⟨(R Z1036 u88 88),(R (R Z7332 u24 24) u88 88),(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R (R Z2292 u76 76) u124 124),(R (R Z3314 u96 96) u126 126),(R (R Z4747 u12 12) u76 76)⟩,⟨⟨(R u29 Z1567 29),(R (R (R Z7664 u24 24) u88 88) u104 104),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2516 113),Z3618,(R (R (R Z4982 u12 12) u76 76) u90 90)⟩⟩,⟨⟨⟨Z180,(R (R Z5438 u86 86) u90 90),Z180,Z180⟩,(R u109 (R u103 Z1899 103) 109),(R (R Z2782 u86 86) u126 126),Z3875⟩,⟨⟨Z724,(R Z6848 u104 104),Z724,Z724⟩,Z2189,Z3021,(R (R (R Z4112 u12 12) u76 76) u124 124)⟩,⟨⟨(R (R (R Z1198 u85 85) u88 88) u95 95),(R (R Z7503 u24 24) u88 88),(R (R (R Z1198 u85 85) u88 88) u95 95),(R (R (R Z1198 u85 85) u88 88) u95 95)⟩,(R u45 Z2335 45),Z3352,(R (R (R Z4922 u12 12) u76 76) u86 86)⟩,⟨⟨Z1733,Z7720,Z1733,Z1733⟩,(R u113 Z2554 113),Z3665,(R (R Z5001 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5007 u12 12) u76 76) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1750,Z7734,Z1750,Z1750⟩,(R u49 Z2576 49),Z3679⟩,⟨⟨(R Z191 u76 76),(R (R Z5507 u86 86) u124 124),(R Z191 u76 76),(R Z191 u76 76)⟩,Z1924,Z2789,Z3880⟩,⟨⟨(R u80 (R u78 Z805 78) 80),(R Z6857 u104 104),(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,Z2205,Z3038,(R (R Z4119 u12 12) u76 76)⟩,⟨⟨Z1317,(R (R Z7508 u24 24) u88 88),Z1317,Z1317⟩,(R u45 Z2386 45),Z3373,(R (R Z4927 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5025 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u103 Z1797 103),(R Z7795 u64 64),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u113 Z2613 113),Z3735⟩,⟨⟨(R Z322 u39 39),(R Z5732 u96 96),(R Z322 u39 39),(R Z322 u39 39)⟩,(R u103 Z2022 103),(R u103 Z2833 103),Z4023⟩,⟨⟨Z936,(R Z6952 u70 70),Z936,Z936⟩,Z2233,Z3066,(R Z4443 u90 90)⟩,⟨⟨(R (R Z1412 u89 89) u95 95),(R (R Z7567 u24 24) u88 88),(R (R Z1412 u89 89) u95 95),(R (R Z1412 u89 89) u95 95)⟩,(R Z2456 u64 64),Z3463,(R (R (R Z4952 u12 12) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z5049 u12 12) u76 76) u126 126),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1830,Z2660,Z3794⟩,⟨⟨Z360,(R Z5857 u124 124),Z360,Z360⟩,(R Z2051 u39 39),(R (R Z2892 u88 88) u104 104),(R (R Z4075 u12 12) u76 76)⟩,⟨⟨Z997,(R (R (R Z7117 u24 24) u64 64) u88 88),Z997,Z997⟩,Z2256,Z3237,(R (R Z4734 u12 12) u76 76)⟩,⟨⟨(R u29 Z1475 29),(R (R Z7643 u24 24) u88 88),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u49 Z2505 49),Z3534,(R (R Z4970 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5310 u124 124) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1858,Z2742,Z3854⟩,⟨⟨(R Z533 u12 12),(R (R (R Z6821 u24 24) u88 88) u104 104),(R Z533 u12 12),(R Z533 u12 12)⟩,Z2152,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R Z4099 u12 12) u76 76)⟩,⟨⟨(R u29 Z1044 29),Z7351,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u45 Z2299 45),Z3325,(R Z4788 u96 96)⟩,⟨⟨(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),(R (R (R Z7684 u24 24) u64 64) u88 88),(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64)⟩,(R u49 Z2523 49),Z3635,(R (R (R (R Z4988 u12 12) u76 76) u90 90) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5011 u12 12) u76 76) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1759,(R Z7742 u104 104),Z1759,Z1759⟩,(R u49 Z2586 49),Z3694⟩,⟨⟨(R u1 Z207 1),(R Z5557 u126 126),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1947,(R Z2813 u39 39),Z3884⟩,⟨⟨(R (R u80 (R Z828 u76 76) 80) u96 96),(R Z6877 u64 64),(R (R u80 (R Z828 u76 76) 80) u96 96),(R (R u80 (R Z828 u76 76) 80) u96 96)⟩,Z2212,Z3045,(R Z4211 u96 96)⟩,⟨⟨Z1369,Z7522,Z1369,Z1369⟩,(R u109 Z2409 109),Z3384,(R (R Z4932 u12 12) u76 76)⟩⟩,⟨⟨⟨Z35,(R (R Z5037 u12 12) u76 76),Z35,Z35⟩,⟨Z1818,(R (R Z7807 u64 64) u104 104),Z1818,Z1818⟩,(R u113 Z2617 113),Z3756⟩,⟨⟨(R u103 Z333 103),Z5797,(R u103 Z333 103),(R u103 Z333 103)⟩,(R (R u103 Z2027 103) u104 104),Z2846,(R Z4043 u126 126)⟩,⟨⟨Z960,(R (R (R (R Z6974 u24 24) u70 70) u88 88) u104 104),Z960,Z960⟩,Z2238,(R Z3075 u64 64),(R Z4531 u96 96)⟩,⟨⟨Z1418,(R (R Z7576 u24 24) u88 88),Z1418,Z1418⟩,(R (R Z2460 u16 16) u64 64),Z3488,(R (R (R Z4956 u12 12) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5053 u12 12) u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1834,(R Z2675 u124 124),Z3813⟩,⟨⟨(R u80 Z384 80),(R Z6045 u70 70),(R u80 Z384 80),(R u80 Z384 80)⟩,Z2056,(R u113 Z2927 113),(R (R Z4081 u12 12) u76 76)⟩,⟨⟨Z1004,(R (R (R (R Z7237 u24 24) u64 64) u74 74) u88 88),Z1004,Z1004⟩,(R Z2267 u12 12),(R (R Z3260 u95 95) u125 125),(R (R Z4739 u12 12) u76 76)⟩,⟨⟨(R u29 Z1554 29),(R (R (R Z7651 u24 24) u64 64) u88 88),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2509 113),Z3589,(R (R Z4975 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5366 u96 96),(R Z162 u12 12),(R Z162 u12 12)⟩,(R Z1865 u104 104),Z2749,Z3860⟩,⟨⟨Z557,(R (R Z6826 u24 24) u88 88),Z557,Z557⟩,Z2164,Z3005,(R (R Z4104 u12 12) u76 76)⟩,⟨⟨Z1148,(R (R Z7489 u24 24) u88 88),Z1148,Z1148⟩,(R u109 Z2319 109),Z3331,(R Z4796 u124 124)⟩,⟨⟨(R u49 (R u1 Z1678 1) 49),Z7698,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2528 49),Z3642,(R (R Z4992 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5016 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1763,(R Z7758 u64 64),Z1763,Z1763⟩,(R u49 Z2590 49),Z3718⟩,⟨⟨(R Z269 u14 14),(R Z5593 u90 90),(R Z269 u14 14),(R Z269 u14 14)⟩,(R (R Z1971 u104 104) u110 110),Z2820,(R (R Z3975 u12 12) u76 76)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z6903 u70 70) u74 74),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2220,(R Z3049 u124 124),Z4227⟩,⟨⟨Z1394,(R Z7530 u64 64),Z1394,Z1394⟩,(R u109 Z2420 109),Z3413,(R (R Z4936 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5041 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1822,Z7820,Z1822,Z1822⟩,Z2645,Z3762⟩,⟨⟨(R u103 Z341 103),Z5839,(R u103 Z341 103),(R u103 Z341 103)⟩,Z2043,(R (R Z2866 u24 24) u64 64),(R (R Z4058 u12 12) u76 76)⟩,⟨⟨Z983,(R (R (R (R Z6981 u24 24) u64 64) u70 70) u88 88),Z983,Z983⟩,Z2242,(R (R Z3180 u30 30) u64 64),(R Z4616 u126 126)⟩,⟨⟨Z1426,(R (R Z7634 u24 24) u88 88),Z1426,Z1426⟩,(R u80 Z2480 80),Z3501,(R (R (R Z4961 u12 12) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5194,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1838,(R Z2680 u124 124),Z3825⟩,⟨⟨(R u1 Z421 1),(R Z6778 u64 64),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u109 Z2116 109),Z2958,(R (R Z4085 u12 12) u76 76)⟩,⟨⟨Z1024,Z7310,Z1024,Z1024⟩,Z2273,(R (R Z3311 u124 124) u126 126),(R (R Z4744 u12 12) u76 76)⟩,⟨⟨(R u29 Z1564 29),(R (R (R Z7659 u24 24) u64 64) u88 88),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2513 113),Z3615,(R (R (R Z4979 u12 12) u76 76) u90 90)⟩⟩,⟨⟨⟨(R Z167 u12 12),Z5402,(R Z167 u12 12),(R Z167 u12 12)⟩,(R Z1870 u104 104),Z2757,Z3868⟩,⟨⟨(R Z562 u76 76),Z6841,(R Z562 u76 76),(R Z562 u76 76)⟩,(R (R Z2184 u74 74) u110 110),Z3012,(R (R (R Z4109 u12 12) u76 76) u124 124)⟩,⟨⟨Z1193,(R Z7500 u64 64),Z1193,Z1193⟩,(R u45 Z2331 45),Z3339,Z4825⟩,⟨⟨(R u113 (R u65 Z1704 65) 113),Z7712,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2550 113),Z3649,(R (R Z4998 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5020 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1788 u39 39),Z7776,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u113 Z2603 113),Z3726⟩,⟨⟨Z302,(R (R Z5644 u90 90) u124 124),Z302,Z302⟩,(R u103 Z2015 103),(R u103 Z2827 103),Z4011⟩,⟨⟨Z907,(R (R (R Z6947 u24 24) u70 70) u88 88),Z907,Z907⟩,Z2225,Z3056,Z4388⟩,⟨⟨(R (R Z1407 u89 89) u95 95),Z7546,(R (R Z1407 u89 89) u95 95),(R (R Z1407 u89 89) u95 95)⟩,(R u109 Z2424 109),Z3428,(R (R Z4945 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5045 u12 12) u76 76) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1826,Z7840,Z1826,Z1826⟩,Z2651,Z3769⟩,⟨⟨(R u103 Z346 103),(R Z5845 u126 126),(R u103 Z346 103),(R u103 Z346 103)⟩,Z2047,Z2877,(R (R Z4067 u12 12) u76 76)⟩,⟨⟨Z989,Z7085,Z989,Z989⟩,Z2248,(R Z3232 u64 64),(R Z4683 u124 124)⟩,⟨⟨(R (R (R Z1463 u76 76) u90 90) u124 124),(R (R Z7638 u24 24) u88 88),(R (R (R Z1463 u76 76) u90 90) u124 124),(R (R (R Z1463 u76 76) u90 90) u124 124)⟩,(R u49 Z2496 49),Z3527,(R (R (R Z4965 u12 12) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5219 u86 86) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1848,(R u113 Z2719 113),Z3830⟩,⟨⟨Z524,(R Z6817 u64 64),Z524,Z524⟩,Z2133,Z2964,(R (R Z4095 u12 12) u76 76)⟩,⟨⟨(R Z1037 u88 88),(R (R Z7341 u24 24) u88 88),(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R (R Z2293 u76 76) u124 124),(R (R Z3315 u96 96) u124 124),(R (R (R Z4748 u12 12) u76 76) u124 124)⟩,⟨⟨(R u29 Z1568 29),(R (R (R (R Z7666 u24 24) u64 64) u88 88) u104 104),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2518 113),Z3619,(R (R (R Z4984 u12 12) u76 76) u90 90)⟩⟩,⟨⟨⟨Z183,(R Z5476 u86 86),Z183,Z183⟩,(R u109 Z1905 109),(R (R Z2784 u86 86) u126 126),Z3876⟩,⟨⟨(R Z747 u16 16),Z6849,(R Z747 u16 16),(R Z747 u16 16)⟩,Z2193,Z3022,(R (R (R Z4114 u12 12) u76 76) u126 126)⟩,⟨⟨(R (R Z1199 u88 88) u95 95),(R (R (R Z7504 u24 24) u88 88) u104 104),(R (R Z1199 u88 88) u95 95),(R (R Z1199 u88 88) u95 95)⟩,(R u45 Z2337 45),Z3353,(R (R Z4923 u12 12) u76 76)⟩,⟨⟨Z1734,Z7721,Z1734,Z1734⟩,(R u113 Z2555 113),Z3668,(R (R (R Z5002 u12 12) u76 76) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5008 u12 12) u76 76) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1751,Z7735,Z1751,Z1751⟩,(R u49 Z2577 49),Z3689⟩,⟨⟨(R Z192 u76 76),(R Z5516 u90 90),(R Z192 u76 76),(R Z192 u76 76)⟩,Z1936,Z2792,Z3881⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R (R Z6862 u64 64) u104 104),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,Z2209,Z3042,(R (R Z4120 u12 12) u76 76)⟩,⟨⟨Z1321,(R (R Z7509 u24 24) u88 88),Z1321,Z1321⟩,(R u45 Z2394 45),Z3375,(R (R Z4928 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z5026 u12 12) u76 76) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u103 Z1808 103),(R Z7796 u64 64),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u113 Z2614 113),Z3737⟩,⟨⟨(R Z323 u39 39),(R (R Z5735 u96 96) u124 124),(R Z323 u39 39),(R Z323 u39 39)⟩,(R (R u103 Z2024 103) u104 104),Z2835,Z4035⟩,⟨⟨Z941,(R Z6953 u70 70),Z941,Z941⟩,Z2235,Z3067,(R Z4447 u90 90)⟩,⟨⟨Z1413,(R (R Z7568 u24 24) u88 88),Z1413,Z1413⟩,(R Z2457 u16 16),Z3464,(R (R (R (R Z4953 u12 12) u76 76) u86 86) u90 90)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5050 u12 12) u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1831,Z2666,Z3795⟩,⟨⟨Z366,(R Z5863 u124 124),Z366,Z366⟩,(R Z2052 u39 39),(R u49 Z2895 49),(R (R (R Z4078 u12 12) u76 76) u96 96)⟩,⟨⟨Z998,(R (R (R Z7203 u24 24) u74 74) u88 88),Z998,Z998⟩,Z2259,Z3242,(R (R (R Z4736 u12 12) u76 76) u86 86)⟩,⟨⟨(R u29 Z1476 29),(R (R (R Z7644 u24 24) u88 88) u104 104),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u113 Z2506 113),Z3536,(R (R Z4972 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5311 u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1859,Z2743,Z3855⟩,⟨⟨(R Z536 u12 12),(R (R Z6822 u24 24) u88 88),(R Z536 u12 12),(R Z536 u12 12)⟩,Z2156,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R Z4100 u12 12) u76 76)⟩,⟨⟨Z1114,(R Z7369 u64 64),Z1114,Z1114⟩,(R u45 Z2303 45),Z3327,Z4789⟩,⟨⟨(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),(R (R (R Z7686 u24 24) u64 64) u88 88),(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64)⟩,(R u49 Z2524 49),Z3637,(R (R (R (R Z4989 u12 12) u76 76) u90 90) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5012 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1760,(R (R Z7747 u64 64) u104 104),Z1760,Z1760⟩,(R u49 Z2587 49),Z3707⟩,⟨⟨(R u65 Z233 65),Z5558,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1948,(R u103 Z2816 103),Z3885⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6882 u64 64),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2217,(R Z3046 u124 124),(R Z4212 u96 96)⟩,⟨⟨Z1370,Z7524,Z1370,Z1370⟩,(R u109 (R u103 Z2410 103) 109),Z3385,(R (R Z4933 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5038 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1819,(R (R Z7811 u64 64) u104 104),Z1819,Z1819⟩,Z2626,Z3758⟩,⟨⟨Z334,Z5807,Z334,Z334⟩,(R (R u103 Z2028 103) u104 104),Z2852,(R (R Z4054 u12 12) u76 76)⟩,⟨⟨Z962,(R (R (R Z6976 u24 24) u70 70) u88 88),Z962,Z962⟩,Z2239,(R Z3077 u64 64),(R Z4552 u96 96)⟩,⟨⟨Z1420,(R (R (R Z7577 u24 24) u64 64) u88 88),Z1420,Z1420⟩,(R (R Z2461 u16 16) u64 64),Z3495,(R (R (R Z4957 u12 12) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R (R Z5054 u12 12) u76 76) u124 124) u126 126),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1835,(R Z2676 u124 124),Z3820⟩,⟨⟨(R (R (R Z402 u70 70) u88 88) u104 104),(R Z6047 u70 70),(R (R (R Z402 u70 70) u88 88) u104 104),(R (R (R Z402 u70 70) u88 88) u104 104)⟩,Z2083,(R u113 Z2933 113),(R (R Z4082 u12 12) u76 76)⟩,⟨⟨Z1005,(R (R (R Z7271 u64 64) u74 74) u104 104),Z1005,Z1005⟩,(R Z2268 u12 12),(R (R Z3261 u95 95) u125 125),(R (R (R Z4740 u12 12) u76 76) u96 96)⟩,⟨⟨(R u29 Z1555 29),(R (R (R Z7652 u24 24) u88 88) u104 104),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2510 113),Z3591,(R (R (R Z4976 u12 12) u76 76) u124 124)⟩⟩,⟨⟨⟨Z164,(R (R Z5370 u96 96) u124 124),Z164,Z164⟩,(R Z1866 u104 104),Z2750,Z3861⟩,⟨⟨(R Z559 u76 76),(R (R (R Z6828 u24 24) u64 64) u88 88),(R Z559 u76 76),(R Z559 u76 76)⟩,Z2170,Z3006,(R (R Z4105 u12 12) u76 76)⟩,⟨⟨Z1160,Z7491,Z1160,Z1160⟩,(R u109 Z2322 109),Z3333,(R Z4797 u126 126)⟩,⟨⟨(R u49 (R u1 Z1679 1) 49),Z7703,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2530 49),Z3644,(R (R Z4993 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5017 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1765,(R Z7769 u104 104),Z1765,Z1765⟩,(R u49 Z2591 49),Z3719⟩,⟨⟨(R Z271 u14 14),(R Z5633 u90 90),(R Z271 u14 14),(R Z271 u14 14)⟩,(R (R (R Z1972 u70 70) u104 104) u110 110),(R u103 Z2821 103),Z3996⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6918 u70 70),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2222,(R Z3050 u124 124),Z4239⟩,⟨⟨Z1395,Z7532,Z1395,Z1395⟩,(R u109 Z2421 109),Z3422,(R (R (R Z4939 u12 12) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5042 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1823,Z7821,Z1823,Z1823⟩,Z2646,Z3763⟩,⟨⟨(R u103 Z342 103),(R Z5840 u124 124),(R u103 Z342 103),(R u103 Z342 103)⟩,Z2044,Z2867,(R (R (R Z4061 u12 12) u76 76) u86 86)⟩,⟨⟨Z985,(R (R (R Z7015 u64 64) u70 70) u104 104),Z985,Z985⟩,Z2243,(R (R Z3181 u30 30) u64 64),Z4620⟩,⟨⟨Z1428,(R (R (R Z7635 u24 24) u88 88) u104 104),Z1428,Z1428⟩,(R (R Z2482 u104 104) u110 110),Z3503,(R (R (R Z4962 u12 12) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5197 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1839,(R u49 Z2682 49),Z3826⟩,⟨⟨(R u65 Z447 65),(R (R Z6794 u24 24) u88 88),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u109 Z2121 109),Z2959,(R (R Z4086 u12 12) u76 76)⟩,⟨⟨Z1025,Z7311,Z1025,Z1025⟩,Z2279,(R (R (R Z3312 u96 96) u124 124) u126 126),(R (R Z4745 u12 12) u76 76)⟩,⟨⟨(R u29 Z1565 29),(R (R (R Z7660 u24 24) u88 88) u104 104),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2514 113),Z3616,(R (R (R (R Z4980 u12 12) u76 76) u90 90) u96 96)⟩⟩,⟨⟨⟨Z177,(R Z5416 u124 124),Z177,Z177⟩,Z1871,Z2763,Z3873⟩,⟨⟨(R Z563 u76 76),Z6842,(R Z563 u76 76),(R Z563 u76 76)⟩,(R (R Z2185 u74 74) u110 110),Z3016,(R (R (R Z4110 u12 12) u76 76) u124 124)⟩,⟨⟨(R (R (R Z1195 u85 85) u88 88) u95 95),(R (R Z7501 u24 24) u88 88),(R (R (R Z1195 u85 85) u88 88) u95 95),(R (R (R Z1195 u85 85) u88 88) u95 95)⟩,(R u45 Z2332 45),Z3341,Z4859⟩,⟨⟨(R u113 (R u65 Z1705 65) 113),Z7715,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2551 113),Z3651,(R (R (R Z4999 u12 12) u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5022 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1789,(R Z7781 u64 64),Z1789,Z1789⟩,(R u113 Z2604 113),Z3729⟩,⟨⟨Z305,(R (R Z5645 u90 90) u126 126),Z305,Z305⟩,(R u103 Z2016 103),(R u103 Z2829 103),Z4012⟩,⟨⟨(R (R Z931 u86 86) u90 90),(R Z6948 u70 70),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,Z2229,Z3060,Z4420⟩,⟨⟨(R (R Z1408 u89 89) u95 95),Z7550,(R (R Z1408 u89 89) u95 95),(R (R Z1408 u89 89) u95 95)⟩,Z2435,Z3430,(R (R Z4947 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5046 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1827,(R Z7842 u64 64),Z1827,Z1827⟩,Z2652,Z3773⟩,⟨⟨Z347,(R Z5851 u124 124),Z347,Z347⟩,Z2048,(R (R Z2889 u88 88) u104 104),(R (R (R Z4070 u12 12) u76 76) u90 90)⟩,⟨⟨Z991,Z7089,Z991,Z991⟩,Z2250,(R Z3233 u64 64),Z4692⟩,⟨⟨(R (R (R Z1464 u76 76) u96 96) u124 124),(R (R Z7639 u24 24) u88 88),(R (R (R Z1464 u76 76) u96 96) u124 124),(R (R (R Z1464 u76 76) u96 96) u124 124)⟩,(R u49 Z2497 49),Z3528,(R (R (R Z4966 u12 12) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5242 u90 90),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1852,(R (R Z2731 u85 85) u125 125),Z3832⟩,⟨⟨Z525,(R (R Z6818 u24 24) u88 88),Z525,Z525⟩,Z2136,Z2965,(R (R Z4096 u12 12) u76 76)⟩,⟨⟨(R Z1038 u88 88),(R (R (R Z7342 u24 24) u64 64) u88 88),(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R (R Z2294 u76 76) u124 124),(R (R (R Z3316 u96 96) u124 124) u126 126),(R (R (R Z4749 u12 12) u76 76) u126 126)⟩,⟨⟨(R u29 Z1569 29),(R (R Z7667 u24 24) u88 88),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2519 113),Z3620,(R (R (R Z4985 u12 12) u76 76) u90 90)⟩⟩,⟨⟨⟨Z186,(R (R Z5496 u86 86) u124 124),Z186,Z186⟩,(R u109 Z1906 109),(R (R Z2785 u86 86) u126 126),Z3877⟩,⟨⟨(R Z748 u16 16),Z6850,(R Z748 u16 16),(R Z748 u16 16)⟩,Z2197,Z3023,(R (R (R Z4115 u12 12) u76 76) u126 126)⟩,⟨⟨(R (R Z1200 u85 85) u95 95),(R (R Z7505 u24 24) u88 88),(R (R Z1200 u85 85) u95 95),(R (R Z1200 u85 85) u95 95)⟩,Z2382,Z3355,(R (R (R Z4924 u12 12) u76 76) u90 90)⟩,⟨⟨Z1735,(R Z7722 u64 64),Z1735,Z1735⟩,(R u113 Z2556 113),Z3670,(R (R (R Z5003 u12 12) u76 76) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R (R Z5009 u12 12) u76 76) u96 96) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1755,(R Z7740 u64 64),Z1755,Z1755⟩,(R u49 Z2578 49),Z3690⟩,⟨⟨(R Z193 u76 76),Z5527,(R Z193 u76 76),(R Z193 u76 76)⟩,Z1937,Z2796,Z3882⟩,⟨⟨(R u80 Z812 80),Z6863,(R u80 Z812 80),(R u80 Z812 80)⟩,Z2210,Z3043,(R Z4203 u90 90)⟩,⟨⟨Z1360,(R (R Z7510 u24 24) u88 88),Z1360,Z1360⟩,(R u45 Z2395 45),Z3380,(R (R Z4930 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5027 u12 12) u76 76) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u103 Z1809 103),(R Z7797 u104 104),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u113 Z2615 113),Z3739⟩,⟨⟨(R Z325 u39 39),(R Z5739 u96 96),(R Z325 u39 39),(R Z325 u39 39)⟩,(R (R u103 Z2025 103) u104 104),Z2840,Z4036⟩,⟨⟨Z943,(R Z6955 u70 70),Z943,Z943⟩,Z2236,Z3068,(R Z4516 u96 96)⟩,⟨⟨Z1414,(R (R Z7571 u24 24) u88 88),Z1414,Z1414⟩,(R (R Z2458 u16 16) u64 64),Z3465,(R (R (R Z4954 u12 12) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z5051 u12 12) u76 76) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1832,Z2667,Z3797⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z5864 u126 126),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,(R Z2053 u39 39),(R u49 Z2907 49),(R (R (R Z4079 u12 12) u76 76) u96 96)⟩,⟨⟨Z999,(R Z7213 u74 74),Z999,Z999⟩,Z2263,Z3243,(R (R Z4737 u12 12) u76 76)⟩,⟨⟨(R u29 Z1477 29),(R (R Z7645 u24 24) u88 88),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2507 113),Z3540,(R (R Z4973 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5329 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1860,Z2745,Z3856⟩,⟨⟨Z551,(R (R Z6823 u24 24) u88 88),Z551,Z551⟩,Z2157,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R Z4102 u12 12) u76 76)⟩,⟨⟨(R (R Z1119 u24 24) u30 30),(R (R Z7376 u64 64) u104 104),(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,(R u45 Z2312 45),Z3328,Z4790⟩,⟨⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z7687 u24 24) u64 64) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2525 49),Z3639,(R (R (R Z4990 u12 12) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5014 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1761,Z7748,Z1761,Z1761⟩,(R u49 Z2588 49),Z3710⟩,⟨⟨(R (R (R Z244 u70 70) u77 77) u85 85),(R Z5578 u124 124),(R (R (R Z244 u70 70) u77 77) u85 85),(R (R (R Z244 u70 70) u77 77) u85 85)⟩,Z1950,Z2817,Z3886⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6883 u64 64),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2218,(R Z3047 u124 124),Z4216⟩,⟨⟨Z1380,Z7525,Z1380,Z1380⟩,(R u109 Z2411 109),Z3395,(R (R (R Z4934 u12 12) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5039 u12 12) u76 76) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1820,(R (R Z7816 u64 64) u104 104),Z1820,Z1820⟩,Z2628,Z3759⟩,⟨⟨(R u103 Z335 103),(R Z5808 u124 124),(R u103 Z335 103),(R u103 Z335 103)⟩,Z2041,(R (R Z2864 u24 24) u64 64),(R (R Z4055 u12 12) u76 76)⟩,⟨⟨Z967,(R (R (R Z6978 u24 24) u70 70) u88 88),Z967,Z967⟩,Z2240,(R u45 (R u29 Z3115 29) 45),Z4556⟩,⟨⟨Z1422,(R (R Z7611 u64 64) u104 104),Z1422,Z1422⟩,(R u80 Z2468 80),Z3496,(R (R (R Z4959 u12 12) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z5055 u12 12) u76 76) u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1836,(R Z2678 u124 124),Z3821⟩,⟨⟨Z406,Z6505,Z406,Z406⟩,(R u109 Z2110 109),Z2946,(R (R Z4083 u12 12) u76 76)⟩,⟨⟨Z1009,Z7307,Z1009,Z1009⟩,Z2269,(R (R Z3263 u95 95) u125 125),(R (R Z4741 u12 12) u76 76)⟩,⟨⟨(R u29 Z1556 29),(R (R Z7653 u24 24) u88 88),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2511 113),Z3613,(R (R (R Z4977 u12 12) u76 76) u126 126)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z5371 u96 96) u126 126),(R Z165 u12 12),(R Z165 u12 12)⟩,(R Z1867 u104 104),Z2751,Z3864⟩,⟨⟨(R Z560 u76 76),(R Z6838 u64 64),(R Z560 u76 76),(R Z560 u76 76)⟩,Z2176,Z3009,(R (R Z4106 u12 12) u76 76)⟩,⟨⟨Z1167,Z7495,Z1167,Z1167⟩,(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),Z3335,(R Z4799 u86 86)⟩,⟨⟨(R u113 (R u65 Z1695 65) 113),(R Z7704 u64 64),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2532 49),Z3645,(R (R Z4996 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5018 u12 12) u76 76) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1786 u39 39),(R Z7770 u104 104),(R Z1786 u39 39),(R Z1786 u39 39)⟩,Z2600,Z3722⟩,⟨⟨(R Z273 u14 14),(R Z5638 u90 90),(R Z273 u14 14),(R Z273 u14 14)⟩,(R (R (R Z1974 u70 70) u104 104) u110 110),Z2822,(R Z3999 u90 90)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z6931 u64 64) u70 70),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2223,Z3054,(R Z4243 u124 124)⟩,⟨⟨Z1396,Z7533,Z1396,Z1396⟩,(R u109 (R u103 Z2422 103) 109),Z3424,(R (R Z4940 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5043 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1824,Z7830,Z1824,Z1824⟩,Z2649,Z3764⟩,⟨⟨(R u103 Z344 103),Z5843,(R u103 Z344 103),(R u103 Z344 103)⟩,Z2045,Z2868,(R (R (R Z4062 u12 12) u76 76) u86 86)⟩,⟨⟨Z986,Z7082,Z986,Z986⟩,Z2245,(R (R Z3182 u30 30) u64 64),(R Z4667 u126 126)⟩,⟨⟨Z1431,(R (R Z7636 u24 24) u88 88),Z1431,Z1431⟩,(R u49 Z2490 49),Z3505,(R (R (R (R Z4963 u12 12) u76 76) u86 86) u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5205 u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1846,(R u49 Z2694 49),Z3827⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R Z6805 u64 64),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,(R u109 Z2122 109),Z2962,(R (R Z4087 u12 12) u76 76)⟩,⟨⟨Z1035,(R (R Z7320 u24 24) u88 88),Z1035,Z1035⟩,(R (R Z2291 u76 76) u124 124),(R (R (R Z3313 u96 96) u124 124) u126 126),(R (R Z4746 u12 12) u76 76)⟩,⟨⟨(R u29 Z1566 29),(R (R (R Z7661 u24 24) u88 88) u104 104),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2515 113),Z3617,(R (R (R Z4981 u12 12) u76 76) u90 90)⟩⟩,⟨⟨⟨Z179,(R Z5430 u86 86),Z179,Z179⟩,(R Z1894 u39 39),Z2772,Z3874⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z6847 u64 64),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R (R Z2187 u74 74) u110 110),Z3018,(R (R (R Z4111 u12 12) u76 76) u124 124)⟩,⟨⟨(R (R (R Z1196 u85 85) u88 88) u95 95),(R (R Z7502 u24 24) u88 88),(R (R (R Z1196 u85 85) u88 88) u95 95),(R (R (R Z1196 u85 85) u88 88) u95 95)⟩,(R u45 Z2334 45),Z3351,(R (R Z4921 u12 12) u76 76)⟩,⟨⟨Z1712,Z7716,Z1712,Z1712⟩,(R u113 Z2553 113),Z3656,(R (R (R Z5000 u12 12) u76 76) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5023 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1791 u39 39),(R Z7786 u64 64),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u113 Z2605 113),Z3732⟩,⟨⟨Z308,(R Z5646 u90 90),Z308,Z308⟩,(R u103 Z2020 103),(R u103 Z2830 103),Z4015⟩,⟨⟨(R Z932 u86 86),(R Z6949 u70 70),(R Z932 u86 86),(R Z932 u86 86)⟩,Z2230,Z3061,(R Z4423 u90 90)⟩,⟨⟨(R (R Z1409 u89 89) u95 95),Z7564,(R (R Z1409 u89 89) u95 95),(R (R Z1409 u89 89) u95 95)⟩,Z2440,Z3460,(R (R (R Z4949 u12 12) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5047 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1828,Z2653,Z3787⟩,⟨⟨Z353,Z5853,Z353,Z353⟩,Z2049,(R (R Z2890 u88 88) u104 104),(R (R (R Z4071 u12 12) u76 76) u90 90)⟩,⟨⟨Z992,Z7091,Z992,Z992⟩,Z2253,(R Z3234 u64 64),Z4720⟩,⟨⟨(R (R (R (R Z1465 u76 76) u90 90) u96 96) u124 124),(R (R Z7641 u24 24) u88 88),(R (R (R (R Z1465 u76 76) u90 90) u96 96) u124 124),(R (R (R (R Z1465 u76 76) u90 90) u96 96) u124 124)⟩,(R u49 Z2499 49),Z3531,(R (R (R Z4968 u12 12) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5292,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1853,Z2734,Z3845⟩,⟨⟨Z530,(R (R Z6819 u24 24) u88 88),Z530,Z530⟩,Z2150,Z2970,(R (R Z4097 u12 12) u76 76)⟩,⟨⟨(R Z1040 u88 88),Z7344,(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R u45 Z2297 45),Z3319,(R (R Z4750 u12 12) u76 76)⟩,⟨⟨(R (R (R Z1628 u24 24) u30 30) u64 64),(R (R (R Z7677 u24 24) u64 64) u88 88),(R (R (R Z1628 u24 24) u30 30) u64 64),(R (R (R Z1628 u24 24) u30 30) u64 64)⟩,(R u113 Z2521 113),Z3632,(R (R (R Z4986 u12 12) u76 76) u90 90)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z5499 u86 86),(R Z188 u76 76),(R Z188 u76 76)⟩,(R u109 (R u103 Z1911 103) 109),(R (R Z2786 u86 86) u126 126),Z3878⟩,⟨⟨(R u80 Z755 80),(R Z6855 u64 64),(R u80 Z755 80),(R u80 Z755 80)⟩,Z2198,Z3024,(R (R (R Z4116 u12 12) u76 76) u126 126)⟩,⟨⟨(R u29 Z1255 29),(R (R Z7506 u24 24) u88 88),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u45 Z2383 45),Z3357,(R (R Z4925 u12 12) u76 76)⟩,⟨⟨Z1736,Z7730,Z1736,Z1736⟩,(R u113 Z2558 113),Z3672,(R (R (R Z5005 u12 12) u76 76) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17849 ok17849)
