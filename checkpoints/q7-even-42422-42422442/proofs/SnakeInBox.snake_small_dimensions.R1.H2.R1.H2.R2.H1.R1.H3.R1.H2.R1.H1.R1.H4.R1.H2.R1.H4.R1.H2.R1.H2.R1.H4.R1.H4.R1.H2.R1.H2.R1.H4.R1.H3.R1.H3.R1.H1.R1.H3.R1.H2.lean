import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s32230 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490077) (lf 9076861023945032040484) (lf 57349)) (node (lf 88255274414891845003001860) (lf 1144031961552699459) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1614019) (lf 9298113871936450363438) (lf 1614019) (lf 1614019)) (node (lf 1827031) (lf 1130538762775740532) (lf 1827031) (lf 1827031))) (node (node (lf 11208417415) (lf 3539277) (lf 11208417415) (lf 11208417415)) (node (lf 130303739076749) (lf 14362001424) (lf 130303739076749) (lf 130303739076749)) (node (lf 119310502109321) (lf 8265096220299510841420) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047274535) (lf 8707745983091911983112) (lf 7047274535) (lf 7047274535))) (node (node (lf 11745222791) (lf 3383707) (lf 11745222791) (lf 11745222791)) (node (lf 9002857885867424759972) (lf 1008893184392364062) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309199059) (lf 698136016963354636) (lf 16309199059) (lf 16309199059)) (node (lf 17114718443) (lf 1044912086343876620) (lf 17114718443) (lf 17114718443))) (node (node (lf 3825393673) (lf 900814488306475052) (lf 3825393673) (lf 3825393673)) (node (lf 1548443) (lf 1135017065582231592) (lf 1548443) (lf 1548443)) (node (lf 123709622509781) (lf 137999850012710) (lf 123709622509781) (lf 123709622509781)) (node (lf 2089211) (lf 9076861015148939018260) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1335431) (lf 3375401) (lf 891813886658396216) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 783712100156669968) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670172896167502018) (lf 112162266251316) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 827459) (lf 5534662808028219293704) (lf 827459) (lf 827459))) (node (node (lf 109960357789828) (lf 3359067) (lf 109960357789828) (lf 109960357789828)) (node (lf 16040452239) (lf 810733698323644444) (lf 16040452239) (lf 16040452239)) (node (lf 59928820162635) (lf 138552693194836) (lf 59928820162635) (lf 59928820162635)) (node (lf 15503777959) (lf 8781623031379431981064) (lf 15503777959) (lf 15503777959))) (node (node (lf 14161191059) (lf 139646432993296) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407757334) (lf 7896071241543333707806) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311307530389) (lf 1062934733606715404) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986913395) (lf 675618014800035854) (lf 7986913395) (lf 7986913395))) (node (node (lf 1286299) (lf 819754099167117364) (lf 1286299) (lf 1286299)) (node (lf 8389140541) (lf 1144052852273938472) (lf 8389140541) (lf 8389140541)) (node (lf 104576584825608356753915930) (lf 1130533261190987832) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523735103) (lf 8781478923887937257494) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 2483200005) (lf 3359035) (lf 1044942872669454404) (lf 2483200005)) (node (lf 57728185999397) (lf 95660598951952) (lf 57728185999397) (lf 57728185999397)) (node (lf 15503777927) (lf 112162400469046) (lf 15503777927) (lf 15503777927)) (node (lf 1892515) (lf 8707529810309797806088) (lf 1892515) (lf 1892515))) (node (node (lf 24740152582149) (lf 3342691) (lf 24740152582149) (lf 24740152582149)) (node (lf 12148170899) (lf 7527082315773431414812) (lf 12148170899) (lf 12148170899)) (node (lf 121509793800333) (lf 698136016694919176) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726059) (lf 6051198665889813790732) (lf 15906726059) (lf 15906726059))) (node (node (lf 117110136348821) (lf 1008892084880957468) (lf 117110136348821) (lf 117110136348821)) (node (lf 7010591510958326464662) (lf 138549069316126) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426915254343) (lf 1130493676355878932) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664461525) (lf 828740402130911246) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10551816850382935736334) (lf 1008911876090257472) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564735) (lf 7896125292435443646508) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 972886377069330459) (lf 1810525) (lf 1810525)) (node (lf 3227907) (lf 8707610890496253411364) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1543577607) (lf 3162439) (lf 8707908146763358076998) (lf 1543577607)) (node (lf 1417261) (lf 918833285130780688) (lf 1417261) (lf 1417261)) (node (lf 57730333745221) (lf 9298122889031309770816) (lf 57730333745221) (lf 57730333745221)) (node (lf 6778560549) (lf 8560036922513145774088) (lf 6778560549) (lf 6778560549))) (node (node (lf 7527046286980775231620) (lf 3195253) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 93091568025196665124454420) (lf 116558702215196) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122059348295822) (lf 1130512367248523272) (lf 122059348295822) (lf 122059348295822)) (node (lf 16980484325) (lf 8707601870102859120652) (lf 16980484325) (lf 16980484325))) (node (node (lf 100615985488019) (lf 1134993975838007326) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115288719541) (lf 954862082686615592) (lf 106115288719541) (lf 106115288719541)) (node (lf 122609976533143) (lf 1130533258909286422) (lf 122609976533143) (lf 122609976533143)) (node (lf 13798732086115580952630) (lf 7231862348601457147924) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 123158188507292) (lf 954875276826345539) (lf 123158188507292) (lf 123158188507292)) (node (lf 17114325175) (lf 9371756733043346669614) (lf 17114325175) (lf 17114325175)) (node (lf 16980353237) (lf 1062968266563715099) (lf 16980353237) (lf 16980353237)) (node (lf 3244303) (lf 8560181053094384680996) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 90119) (lf 3440927) (lf 9002839861568947552294) (lf 90119)) (node (lf 125906229436549) (lf 1135030259721961507) (lf 125906229436549) (lf 125906229436549)) (node (lf 1613893) (lf 9298167915131978907694) (lf 1613893) (lf 1613893)) (node (lf 1826975) (lf 6051162634893771505672) (lf 1826975) (lf 1826975))) (node (node (lf 1122313) (lf 3342673) (lf 1122313) (lf 1122313)) (node (lf 34637770711055) (lf 16912449552) (lf 34637770711055) (lf 34637770711055)) (node (lf 972888033719779464) (lf 9371909871923351961676) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7986798663) (lf 7969885227341442498568) (lf 7986798663) (lf 7986798663))) (node (node (lf 44531361898509) (lf 94562496643088) (lf 44531361898509) (lf 44531361898509)) (node (lf 9002857885867424645268) (lf 7527046288075924013086) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8929188018558074372242) (lf 1130494775330652172) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2089199) (lf 8707836057283482812428) (lf 2089199) (lf 2089199))) (node (node (lf 5972860937) (lf 1008900885470511148) (lf 5972860937) (lf 5972860937)) (node (lf 1564827) (lf 13690830888) (lf 1564827) (lf 1564827)) (node (lf 1008925627905638600) (lf 1062940781927301158) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 8389566573) (lf 7969732112650693017622) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 1597579) (lf 3391789) (lf 1062950674377605176) (lf 1597579)) (node (lf 819750800901554310) (lf 1008892084880637968) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8412670172895966150788) (lf 9371909858729212428340) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 942187) (lf 7305550239107557474312) (lf 942187) (lf 942187))) (node (node (lf 1006739467) (lf 3539291) (lf 1006739467) (lf 1006739467)) (node (lf 131404458745999) (lf 10469310492) (lf 131404458745999) (lf 131404458745999)) (node (lf 59929625501773) (lf 9371954913417183887446) (lf 59929625501773) (lf 59929625501773)) (node (lf 1621353597059760200) (lf 9076861008551869251592) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7748434236364146507923) (lf 878296495806578716) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091751) (lf 7896125284738862252062) (lf 105015777091751) (lf 105015777091751)) (node (lf 134704738771141) (lf 1107970729880502284) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577880275) (lf 6789140487533087719438) (lf 16577880275) (lf 16577880275))) (node (node (lf 1286173) (lf 12080930868) (lf 1286173) (lf 1286173)) (node (lf 4094009373) (lf 95669054717996) (lf 4094009373) (lf 4094009373)) (node (lf 2056413) (lf 107757508788251) (lf 2056413) (lf 2056413)) (node (lf 1148555360443678910) (lf 8560172038198548529174) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 8560262135479863541828) (lf 10000343173)) (node (lf 10920940896786378440740) (lf 112155286634512) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 48933166964805) (lf 117659958689846) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990819) (lf 7969669054559328321544) (lf 1990819) (lf 1990819))) (node (node (lf 42334217805837) (lf 3260777) (lf 42334217805837) (lf 42334217805837)) (node (lf 16308920467) (lf 8264961085922410414108) (lf 16308920467) (lf 16308920467)) (node (lf 990904631520952460) (lf 698140414741495816) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68726792478797) (lf 7969660049559096819724) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 954862087519248530) (lf 1135014318951071772) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9076653869361651826838) (lf 810742494416699432) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103366625961301253300994070) (lf 1130511268542185492) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1135041812513980628) (lf 8707745986390446866446) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10671546511) (lf 1135012667535679552) (lf 10671546511) (lf 10671546511)) (node (lf 8523358271) (lf 9371864818334892130348) (lf 8523358271) (lf 8523358271)) (node (lf 6510321693) (lf 1130534361642156102) (lf 6510321693) (lf 6510321693)) (node (lf 3449251) (lf 828752496758816804) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2617368583) (lf 3293511) (lf 1062977062656868432) (lf 2617368583)) (node (lf 11068532865973856059404) (lf 12214255632) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 48933703852041) (lf 139650862661696) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638241445) (lf 7305739390291907379208) (lf 15638241445) (lf 15638241445))) (node (node (lf 17043571204103) (lf 3228023) (lf 17043571204103) (lf 17043571204103)) (node (lf 134702322573477) (lf 123155772080156) (lf 134702322573477) (lf 134702322573477)) (node (lf 1071978770662473870) (lf 972862740790706184) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16980484269) (lf 7231871351402665394188) (lf 16980484269) (lf 16980484269))) (node (node (lf 118208171532423) (lf 94568939094056) (lf 118208171532423) (lf 118208171532423)) (node (lf 12886417590) (lf 900819985864507432) (lf 12886417590) (lf 12886417590)) (node (lf 9076798002144061571222) (lf 1130504672546062372) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310323383) (lf 8707601874500905631764) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 319523) (lf 13691805772) (lf 319523) (lf 319523)) (node (lf 1581121) (lf 7896071250339426730030) (lf 1581121) (lf 1581121)) (node (lf 16980353181) (lf 1130538760896692312) (lf 16980353181) (lf 16980353181)) (node (lf 3457297) (lf 1044925280483409956) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178789) (lf 8707908129171172032550) (lf 77978150488493595035746308)) (node (lf 1026919682161262724) (lf 16912449603) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 97926681079912863791333380) (lf 9372080992216517935150) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510288977) (lf 7305541231908302716936) (lf 6510288977) (lf 6510288977))) (node (node (lf 2751537157) (lf 3473749) (lf 2751537157) (lf 2751537157)) (node (lf 11142328850567594852366) (lf 6346391615862070296604) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1663051) (lf 138552156323916) (lf 1663051) (lf 1663051)) (node (lf 16577798375) (lf 9076689871766028861448) (lf 16577798375) (lf 16577798375))) (node (node (lf 10035389073414974177288) (lf 112155286855696) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 65424767508519) (lf 7895990176750040891422) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327135043605) (lf 1130511268005314572) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114718439) (lf 5534689832924518449166) (lf 17114718439) (lf 17114718439))) (node (node (lf 1261056275651919880) (lf 11543273516) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 2056371) (lf 14227767336) (lf 2056371) (lf 2056371)) (node (lf 123159866671304) (lf 1130511270958104632) (lf 123159866671304) (lf 123159866671304)) (node (lf 1139548161054703836) (lf 9076536757075279380502) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1089541) (lf 3359023) (lf 9076861034940148318264) (lf 1089541)) (node (lf 8486322024707295297670) (lf 774706000279355408) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821732469624815622) (lf 138550545711156) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892581) (lf 9076437670186895654920) (lf 1892581) (lf 1892581))) (node (node (lf 13624254603) (lf 3473761) (lf 13624254603) (lf 13624254603)) (node (lf 1581231) (lf 94568469331996) (lf 1581231) (lf 1581231)) (node (lf 59928551661581) (lf 138553498501216) (lf 59928551661581) (lf 59928551661581)) (node (lf 1621353597059530792) (lf 6124958620587021942796) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 3557007381) (lf 864776894858919964) (lf 3557007381) (lf 3557007381)) (node (lf 135802102669479) (lf 9371864810638310735902) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470204565) (lf 1130494775464869902) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007157) (lf 7969732108252646506510) (lf 2007157) (lf 2007157))) (node (node (lf 10478164998020038606860) (lf 12215148598) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953559197) (lf 8264952087519248678956) (lf 12953559197) (lf 12953559197)) (node (lf 2056415) (lf 972885279906660420) (lf 2056415) (lf 2056415)) (node (lf 8523849825) (lf 8707908120375079010326) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 11074117765) (lf 3473729) (lf 9076861041537218084932) (lf 11074117765)) (node (lf 3020251147) (lf 783720896249823248) (lf 3020251147) (lf 3020251147)) (node (lf 57729796874311) (lf 138550679928886) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852597349) (lf 6789140484234552836104) (lf 7852597349) (lf 7852597349))) (node (node (lf 112710479093899) (lf 3244397) (lf 112710479093899) (lf 112710479093899)) (node (lf 29140480991253) (lf 105563585773596) (lf 29140480991253) (lf 29140480991253)) (node (lf 1062970472097415308) (lf 1130494775062216712) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 13429788191944845590604) (lf 675616915288408076) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 2080563219) (lf 864777994370547742) (lf 2080563219) (lf 2080563219)) (node (lf 3825655861) (lf 11543085096) (lf 3825655861) (lf 3825655861)) (node (lf 119311441748119) (lf 1062934734143586324) (lf 119311441748119) (lf 119311441748119)) (node (lf 1135041811574325428) (lf 8707908115977032499214) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 105014031999119) (lf 918844288233209928) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228243487) (lf 117659287601196) (lf 4228243487) (lf 4228243487)) (node (lf 8389369933) (lf 138004279394384) (lf 8389369933) (lf 8389369933)) (node (lf 3293449) (lf 7305793448880598712356) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4765048839) (lf 3424585) (lf 8707908156658962727000) (lf 4765048839)) (node (lf 15906218155) (lf 1008916274136809488) (lf 15906218155) (lf 15906218155)) (node (lf 99135754527527676485877768) (lf 116561655005256) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443547845) (lf 8707691939896383438856) (lf 16443547845) (lf 16443547845))) (node (node (lf 9961448974183116652550) (lf 3342711) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 134702859493557) (lf 139648446742556) (lf 134702859493557) (lf 134702859493557)) (node (lf 53331750363153) (lf 1062934733338279944) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104127393965) (lf 828739302619283468) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 963857191810515078) (lf 112161125400616) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1007677) (lf 12214255656) (lf 1007677) (lf 1007677)) (node (lf 1777753) (lf 1044925283906158628) (lf 1777753) (lf 1777753)) (node (lf 1144050111280365750) (lf 8560117993903508357140) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1368227) (lf 963886874261880899) (lf 1368227) (lf 1368227)) (node (lf 12953559225) (lf 8265042160611307880494) (lf 12953559225) (lf 12953559225)) (node (lf 6510338079) (lf 1130537662458789992) (lf 6510338079) (lf 6510338079)) (node (lf 3375385) (lf 1107975676206120996) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1335429) (lf 3211559) (lf 7305793459875714990136) (lf 1335429)) (node (lf 25841275035655) (lf 17047249022) (lf 25841275035655) (lf 25841275035655)) (node (lf 112713432342661) (lf 105565196386356) (lf 112713432342661) (lf 112713432342661)) (node (lf 123709958095064) (lf 8707493781512778776584) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 79791760605864921497911300) (lf 3424599) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12819226791) (lf 8264852999531353325596) (lf 12819226791) (lf 12819226791)) (node (lf 1925323) (lf 9371909876321398472788) (lf 1925323) (lf 1925323)) (node (lf 16040911047) (lf 1098953083654373384) (lf 16040911047) (lf 16040911047))) (node (node (lf 1204243) (lf 1335312) (lf 1204243) (lf 1204243)) (node (lf 93694038668630720082395158) (lf 98966650126366) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102762974708232082422267924) (lf 137998105182220) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1958121) (lf 6124994650483552600078) (lf 1958121) (lf 1958121))) (node (node (lf 1269787) (lf 11678277678) (lf 1269787) (lf 1269787)) (node (lf 1548349) (lf 1135030259721961512) (lf 1548349) (lf 1548349)) (node (lf 778323) (lf 1130522266074546232) (lf 778323) (lf 778323)) (node (lf 9335178535360133824700) (lf 828744800177422358) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4630585349) (lf 3391797) (lf 8707755023276515573828) (lf 4630585349)) (node (lf 31338833174537) (lf 1008893184392282128) (lf 31338833174537) (lf 31338833174537)) (node (lf 13490512007) (lf 8265042165009354391606) (lf 13490512007) (lf 13490512007)) (node (lf 1876131) (lf 7305577260705321746440) (lf 1876131) (lf 1876131))) (node (node (lf 7453250302387237781643) (lf 3162467) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3691421747) (lf 7895990175650529263644) (lf 3691421747) (lf 3691421747)) (node (lf 100344827939107644646129676) (lf 16844980251) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 128108541542600) (lf 8559928838321111941132) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 99516339626131) (lf 918820090991370268) (lf 99516339626131) (lf 99516339626131)) (node (lf 135801968418967) (lf 9371909846634584522782) (lf 135801968418967) (lf 135801968418967)) (node (lf 9002984002601856041108) (lf 1130531059349127182) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13724904574675183108148) (lf 6789149494732342476814) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 12684861581) (lf 900827140743299136) (lf 12684861581) (lf 12684861581)) (node (lf 16980091061) (lf 105564659515436) (lf 16980091061) (lf 16980091061)) (node (lf 1728667) (lf 1130534361507938372) (lf 1728667) (lf 1728667)) (node (lf 3162371) (lf 7305658340891777351716) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221798021) (lf 3195205) (lf 1098987168514834502) (lf 13221798021)) (node (lf 15772000427) (lf 11543085072) (lf 15772000427) (lf 15772000427)) (node (lf 57729259986953) (lf 9298077853035035983936) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693637) (lf 8707601867903835865096) (lf 7315693637) (lf 7315693637))) (node (node (lf 774704907278172292) (lf 3309935) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 64325255864341) (lf 8265060165114212745244) (lf 64325255864341) (lf 64325255864341)) (node (lf 16040845511) (lf 882790748243132424) (lf 16040845511) (lf 16040845511)) (node (lf 16980484331) (lf 7305649320498383061004) (lf 16980484331) (lf 16980484331))) (node (node (lf 5838921751) (lf 1008893184392585246) (lf 5838921751) (lf 5838921751)) (node (lf 35737953542185) (lf 11677319208) (lf 35737953542185) (lf 35737953542185)) (node (lf 119311441649815) (lf 1130511268676403222) (lf 119311441649815) (lf 119311441649815)) (node (lf 13798732086116386390102) (lf 675621313334919188) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 15101075615) (lf 1135017065582231619) (lf 15101075615) (lf 15101075615)) (node (lf 12953575583) (lf 138550008840236) (lf 12953575583) (lf 12953575583)) (node (lf 15101305037) (lf 138005084799056) (lf 15101305037) (lf 15101305037)) (node (lf 3195149) (lf 8707745998485074772004) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13355786375) (lf 3391821) (lf 9076861061328427384936) (lf 13355786375)) (node (lf 15906218149) (lf 13690830864) (lf 15906218149) (lf 15906218149)) (node (lf 128107668906183) (lf 9371954905720602493000) (lf 128107668906183) (lf 128107668906183)) (node (lf 1892455) (lf 7305793433487435923464) (lf 1892455) (lf 1892455))) (node (node (lf 10671480971) (lf 3391869) (lf 10671480971) (lf 10671480971)) (node (lf 103915996881045) (lf 810734797835272222) (lf 103915996881045) (lf 103915996881045)) (node (lf 1513262256791027728) (lf 1098963530357309448) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 1648386740300103782) (lf 7969876222341210996748) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 7896026205551422750854) (lf 1335336) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 94905178124558540946620442) (lf 954873077803057192) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510288981) (lf 828753601303609382) (lf 6510288981) (lf 6510288981)) (node (lf 2056315) (lf 8707745989688981749780) (lf 2056315) (lf 2056315))) (node (node (lf 29140078370853) (lf 1135023662652096579) (lf 29140078370853) (lf 29140078370853)) (node (lf 565315) (lf 9371864819434403758126) (lf 565315) (lf 565315)) (node (lf 15101321431) (lf 1108015258624950299) (lf 15101321431) (lf 15101321431)) (node (lf 3375389) (lf 9076770951952484466724) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 90117) (lf 3522845) (lf 828753596270444582) (lf 90117)) (node (lf 88255274414894044026257412) (lf 15033720928) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630403) (lf 117659421818926) (lf 1630403) (lf 1630403)) (node (lf 17114587351) (lf 5239505895649074839560) (lf 17114587351) (lf 17114587351))) (node (node (lf 13355901063) (lf 3178833) (lf 13355901063) (lf 13355901063)) (node (lf 8707709974640019669132) (lf 1144031961552699408) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595131529) (lf 116561923440716) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986864231) (lf 9002893888271801679880) (lf 7986864231) (lf 7986864231))) (node (node (lf 11745353871) (lf 85766403489808) (lf 11745353871) (lf 11745353871)) (node (lf 9002857885867424759956) (lf 10603528222) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295916691) (lf 1130481581190922252) (lf 14295916691) (lf 14295916691)) (node (lf 1958123) (lf 1062926485121794060) (lf 1958123) (lf 1958123))) (node (node (lf 5972877321) (lf 900827139401121836) (lf 5972877321) (lf 5972877321)) (node (lf 2056381) (lf 1144024264971190312) (lf 2056381) (lf 2056381)) (node (lf 119311441764553) (lf 1130522264866586662) (lf 119311441764553) (lf 119311441764553)) (node (lf 2056435) (lf 7231862349700968775702) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1597575) (lf 3457321) (lf 8560181064089500958776) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 810733698323546128) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7822338331541218279556) (lf 8265096207105371308084) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 827427) (lf 6051171642093026263048) (lf 827427) (lf 827427))) (node (node (lf 13422895238) (lf 3391835) (lf 13422895238) (lf 13422895238)) (node (lf 96218744414351) (lf 918820090991149084) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928551710789) (lf 139652204838996) (lf 59928551710789) (lf 59928551710789)) (node (lf 9076870068535266164902) (lf 8707908112678497615880) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 12013723795) (lf 711654507528044572) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 105563719991326) (lf 101717107957927) (lf 101717107957927)) (node (lf 117112149942421) (lf 1130533258238197772) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577896691) (lf 7969669057857863204878) (lf 16577896691) (lf 16577896691))) (node (node (lf 1302683) (lf 864790095440904244) (lf 1302683) (lf 1302683)) (node (lf 4094074925) (lf 7527055302971760164908) (lf 4094074925) (lf 4094074925)) (node (lf 1827037) (lf 1130537659237564472) (lf 1827037) (lf 1827037)) (node (lf 69826975227999) (lf 9002839852772854530070) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 4630683653) (lf 3391803) (lf 1062957271447371844) (lf 4630683653)) (node (lf 57727112224777) (lf 98959536488464) (lf 57727112224777) (lf 57727112224777)) (node (lf 8486466154191170060422) (lf 7896161326730020814902) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990891) (lf 6789077433839769534472) (lf 1990891) (lf 1990891))) (node (node (lf 24740957921293) (lf 3178857) (lf 24740957921293) (lf 24740957921293)) (node (lf 16308936883) (lf 7896017197248293535772) (lf 16308936883) (lf 16308936883)) (node (lf 130305886822541) (lf 1130481580922486792) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943787) (lf 6124985642184786214924) (lf 16040943787) (lf 16040943787))) (node (node (lf 117110136283269) (lf 10940022812) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651925158) (lf 139648580960286) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106488855) (lf 828747553519894548) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664461493) (lf 8560117990604973473806) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10551960965571011592206) (lf 12886237248) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592311) (lf 8265060173910305767468) (lf 4362592311) (lf 4362592311)) (node (lf 6510321749) (lf 1130531063107223622) (lf 6510321749) (lf 6510321749)) (node (lf 3293443) (lf 9002758795676143108132) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617319431) (lf 3211591) (lf 9076861042636729712710) (lf 2617319431)) (node (lf 11068316684945203691532) (lf 954862082686615568) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 48933166948361) (lf 9371909865326282195008) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906709733) (lf 8707610875103090622472) (lf 15906709733) (lf 15906709733))) (node (node (lf 918828892453707908) (lf 3228021) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 101716973740197) (lf 9371900838335818137628) (lf 101716973740197) (lf 101716973740197)) (node (lf 130855441318030) (lf 85221278613512) (lf 130855441318030) (lf 130855441318030)) (node (lf 15906676941) (lf 8781388846397831544844) (lf 15906676941) (lf 15906676941))) (node (node (lf 118208171532435) (lf 1144003926154002462) (lf 118208171532435) (lf 118208171532435)) (node (lf 105565532897460) (lf 1008905279020367912) (lf 105565532897460) (lf 105565532897460)) (node (lf 135804116066455) (lf 747687708499165220) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310421719) (lf 7305649324896429572116) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 15033958558) (lf 1008918473160097827) (lf 15033958558) (lf 15033958558)) (node (lf 12819226783) (lf 8264961095818015064110) (lf 12819226783) (lf 12819226783)) (node (lf 14832803997) (lf 1062968269717995608) (lf 14832803997) (lf 14832803997)) (node (lf 3326223) (lf 8707755005684329529380) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 548871) (lf 3473695) (lf 1044926379995037734) (lf 548871)) (node (lf 810742502000967812) (lf 1135030259721961539) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 46734412161093) (lf 9371954891426951331886) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587295) (lf 6124949611188743929864) (lf 17114587295) (lf 17114587295))) (node (node (lf 1140924423) (lf 3375445) (lf 1140924423) (lf 1140924423)) (node (lf 61026049777679) (lf 17046683664) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044945627757707400) (lf 123158993305676) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7986798631) (lf 8560181037701221892104) (lf 7986798631) (lf 7986798631))) (node (node (lf 44531361898505) (lf 107213926793232) (lf 44531361898505) (lf 44531361898505)) (node (lf 1499191) (lf 8264916051025648255006) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 1130504670935449612) (lf 1744981) (lf 1744981)) (node (lf 17114718383) (lf 8707908114877520871436) (lf 17114718383) (lf 17114718383))) (node (node (lf 5973155861) (lf 1008900880973979692) (lf 5973155861) (lf 5973155861)) (node (lf 2056383) (lf 1135019264605519912) (lf 2056383) (lf 2056383)) (node (lf 123159866687700) (lf 1130533259983028262) (lf 123159866687700) (lf 123159866687700)) (node (lf 8389566525) (lf 8560027923010472411158) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 1335443) (lf 3440941) (lf 1098979471933440056) (lf 1335443)) (node (lf 1035927981531652258) (lf 10469212176) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1630279) (lf 123157382692916) (lf 1630279) (lf 1630279)) (node (lf 876611) (lf 8559928836122088685576) (lf 876611) (lf 876611))) (node (node (lf 80396297311661228071944203) (lf 3318163) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 8781505959233624260750) (lf 1144000075715117084) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132727140365) (lf 138552827412566) (lf 51132727140365) (lf 51132727140365)) (node (lf 1621353597059760168) (lf 5460875833932270125068) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 1220629) (lf 810737553593761820) (lf 1220629) (lf 1220629)) (node (lf 105015777091735) (lf 8265060166213724373022) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311307415701) (lf 1130485979371716622) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577880243) (lf 7231862345302922264590) (lf 16577880243) (lf 16577880243))) (node (node (lf 10478020865789331144716) (lf 12080144436) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8389107757) (lf 9297942734051098345516) (lf 8389107757) (lf 8389107757)) (node (lf 1810587) (lf 107762542051396) (lf 1810587) (lf 1810587)) (node (lf 1148555360443547838) (lf 8707745990788493377558) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 11074084997) (lf 3375425) (lf 8707836088069808390212) (lf 11074084997)) (node (lf 10920940896786378424328) (lf 116553870016528) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 57729259987013) (lf 123157516910646) (lf 57729259987013) (lf 57729259987013)) (node (lf 8929278100447367282850) (lf 8559964864919107715080) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 80999653353768227677749252) (lf 3309929) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8929043885775664726162) (lf 7822284264148849655836) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1062962225558880396) (lf 738675560167014408) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 68726792478765) (lf 9002677717688710758412) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 954862087049461892) (lf 1144000075715338268) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076653868811560468630) (lf 900814488306286632) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038939215151126) (lf 137998642053140) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1135041812513980596) (lf 972855590743834638) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12819095703) (lf 1144019866924638272) (lf 12819095703) (lf 12819095703)) (node (lf 4228309039) (lf 8265096202707324796972) (lf 4228309039) (lf 4228309039)) (node (lf 6241820749) (lf 1130537660177088582) (lf 6241820749) (lf 6241820749)) (node (lf 3514795) (lf 8560118002699601379364) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4764852231) (lf 3342663) (lf 1071986461069115472) (lf 4764852231)) (node (lf 11068532865973856010252) (lf 12885426192) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57729796874249) (lf 7822338331533634011208) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443613413) (lf 828737103596027912) (lf 16443613413) (lf 16443613413))) (node (node (lf 25840603766799) (lf 3252619) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702322573461) (lf 9298167905236374257692) (lf 134702322573461) (lf 134702322573461)) (node (lf 53331750395977) (lf 1130522262853320712) (lf 53331750395977) (lf 53331750395977)) (node (lf 15906480301) (lf 747674509326467084) (lf 15906480301) (lf 15906480301))) (node (node (lf 118209782210711) (lf 105564055535656) (lf 118209782210711) (lf 118209782210711)) (node (lf 12886417588) (lf 918834384642424872) (lf 12886417588) (lf 12886417588)) (node (lf 9076770979996205891734) (lf 90170356006948) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204310192311) (lf 7305739396888977145876) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 352291) (lf 1135019264605519939) (lf 352291) (lf 352291)) (node (lf 1441187619047702584) (lf 8265006131814288850990) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1826911) (lf 1062977065811017832) (lf 1826911) (lf 1826911)) (node (lf 3490065) (lf 1062939679261327396) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1106053) (lf 3195173) (lf 8781695105466144456742) (lf 1106053)) (node (lf 8412526040113556504708) (lf 16913031292) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115941660810297348) (lf 100067638165556) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 12986944728738600517712) (lf 630578719991365640) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 2751602697) (lf 3539285) (lf 2751602697) (lf 2751602697)) (node (lf 11142328850567594819598) (lf 6641539521041959993372) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1679563) (lf 139651667968076) (lf 1679563) (lf 1679563)) (node (lf 15638257863) (lf 972852292208951304) (lf 15638257863) (lf 15638257863))) (node (node (lf 1225023080250851340) (lf 112163272884240) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 65424767508503) (lf 95668115193886) (lf 65424767508503) (lf 65424767508503)) (node (lf 102762974726248130400632900) (lf 891789696731144204) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114718383) (lf 6051198666989325418510) (lf 17114718383) (lf 17114718383))) (node (node (lf 1261056277933637652) (lf 1144008874291871788) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 1400987) (lf 14362001448) (lf 1400987) (lf 1400987)) (node (lf 778333) (lf 1130512370469748792) (lf 778333) (lf 778333)) (node (lf 1139548161054703804) (lf 6789149499130388987926) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 872488965) (lf 3408175) (lf 891820483728162884) (lf 872488965)) (node (lf 31338833174565) (lf 783713199668314128) (lf 31338833174565) (lf 31338833174565)) (node (lf 12027736550504384708614) (lf 139650057355316) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925349) (lf 5534689829625983565832) (lf 1925349) (lf 1925349))) (node (node (lf 11476787339) (lf 3490145) (lf 11476787339) (lf 11476787339)) (node (lf 1581229) (lf 9297933718055750565916) (lf 1581229) (lf 1581229)) (node (lf 100344827939109294114947140) (lf 139653010145376) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1621353596925313064) (lf 6789041407241773760524) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 5704491029) (lf 900805692213452828) (lf 5704491029) (lf 5704491029)) (node (lf 135802102669463) (lf 7896161313535881281566) (lf 135802102669463) (lf 135802102669463)) (node (lf 9003002018649834406084) (lf 828740405016592398) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727329415253) (lf 8560027918612425900046) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 85837127663780156267462668) (lf 12214362166) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16980123837) (lf 98967589650476) (lf 16980123837) (lf 16980123837)) (node (lf 1826971) (lf 1130531062973005892) (lf 1826971) (lf 1826971)) (node (lf 8523849793) (lf 9076861016248450646038) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 13221601413) (lf 3506497) (lf 972886377069412422) (lf 13221601413)) (node (lf 7181017131) (lf 810742494416699408) (lf 7181017131) (lf 7181017131)) (node (lf 44535120453641) (lf 139650191573046) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047258181) (lf 7231862342004387381256) (lf 7047258181) (lf 7047258181))) (node (node (lf 95118293049477) (lf 3162479) (lf 95118293049477) (lf 95118293049477)) (node (lf 64324987412517) (lf 9298023790048298139676) (lf 64324987412517) (lf 64324987412517)) (node (lf 16040681671) (lf 828747552714588168) (lf 16040681671) (lf 16040681671)) (node (lf 13429788191944845590572) (lf 6125057699778824273932) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 5838659603) (lf 900806791725080606) (lf 5838659603) (lf 5838659603)) (node (lf 35737953558569) (lf 1144008871808172072) (lf 35737953558569) (lf 35737953558569)) (node (lf 122610110881991) (lf 1130533258775068692) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023543) (lf 9076861011850404134926) (lf 2023543) (lf 2023543))) (node (node (lf 8191210140077751713934) (lf 954873077803057219) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341871) (lf 123156845821996) (lf 8523341871) (lf 8523341871)) (node (lf 6241755165) (lf 129752774836304) (lf 6241755165) (lf 6241755165)) (node (lf 3326217) (lf 882795692287361060) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9597689991) (lf 3457353) (lf 9076861052532334362712) (lf 9597689991)) (node (lf 95119232770189) (lf 13422362640) (lf 95119232770189) (lf 95119232770189)) (node (lf 119310502125765) (lf 117661166649416) (lf 119310502125765) (lf 119310502125765)) (node (lf 16443547813) (lf 8781478916191355863048) (lf 16443547813) (lf 16443547813))) (node (node (lf 9961448981879765196810) (lf 3449251) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 101716973625493) (lf 9372080982320913285148) (lf 101716973625493) (lf 101716973625493)) (node (lf 12396644407632368042000) (lf 1130533257969762312) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 9298226494919463764140) (lf 8707691942095406694412) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 963870386419851410) (lf 112163272884264) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 516147) (lf 1008911876090232872) (lf 516147) (lf 516147)) (node (lf 5973401685) (lf 1130531060825522212) (lf 5973401685) (lf 5973401685)) (node (lf 1144050111280234678) (lf 8707691946493453205524) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1400995) (lf 14228414548) (lf 1400995) (lf 1400995)) (node (lf 12953559225) (lf 109962840309806) (lf 12953559225) (lf 12953559225)) (node (lf 8523604055) (lf 1071986464089030764) (lf 8523604055) (lf 8523604055)) (node (lf 3408153) (lf 8560262117887677497380) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1597573) (lf 3227943) (lf 882806687403638840) (lf 1597573)) (node (lf 56628003282983) (lf 1144052852273938499) (lf 56628003282983) (lf 56628003282983)) (node (lf 117111478853765) (lf 8265042163909842763828) (lf 117111478853765) (lf 117111478853765)) (node (lf 843877) (lf 8781280757807751200776) (lf 843877) (lf 843877))) (node (node (lf 9195012228) (lf 3473751) (lf 9195012228) (lf 9195012228)) (node (lf 11745419407) (lf 9371657643955939688476) (lf 11745419407) (lf 11745419407)) (node (lf 1663115) (lf 123159530176596) (lf 1663115) (lf 1663115)) (node (lf 16040911015) (lf 1107960283043332104) (lf 16040911015) (lf 16040911015))) (node (node (lf 1543675923) (lf 548880) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855654) (lf 7527091324072197799966) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762974726248130400518164) (lf 972854491231772684) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1941737) (lf 6789077437138304417806) (lf 1941737) (lf 1941737))) (node (node (lf 237595) (lf 11677491246) (lf 237595) (lf 237595)) (node (lf 4362575925) (lf 1144037459110920232) (lf 4362575925) (lf 4362575925)) (node (lf 778315) (lf 1044936279022436408) (lf 778315) (lf 778315)) (node (lf 2089087) (lf 7969822184643240591382) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1409392645) (lf 3424565) (lf 9002902928456405270596) (lf 1409392645)) (node (lf 57728185999399) (lf 10603446288) (lf 57728185999399) (lf 57728185999399)) (node (lf 127008023060679) (lf 109963377180726) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925351) (lf 666607517010395144) (lf 1925351) (lf 1925351))) (node (node (lf 1155085) (lf 3195235) (lf 1155085) (lf 1155085)) (node (lf 3557187603) (lf 8264925057125391384604) (lf 3557187603) (lf 3557187603)) (node (lf 130305886871749) (lf 129752774959212) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449976939) (lf 8707502790911056789516) (lf 7449976939) (lf 7449976939))) (node (node (lf 117108525670547) (lf 954852741669879836) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015642742935) (lf 123155906297886) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002017000365523092) (lf 1062934733740933134) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664576213) (lf 8560036925811680657422) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 103914386137229) (lf 918839882200670272) (lf 103914386137229) (lf 103914386137229)) (node (lf 12684992669) (lf 8265042159511796252716) (lf 12684992669) (lf 12684992669)) (node (lf 2056395) (lf 1130537660042870852) (lf 2056395) (lf 2056395)) (node (lf 3187075) (lf 747687703466000420) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7231862348606289805445) (lf 3227973) (lf 1107994367903793222) (lf 7231862348606289805445)) (node (lf 11745452171) (lf 1144008871808172048) (lf 11745452171) (lf 11745452171)) (node (lf 48933703852101) (lf 116561118134336) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315693605) (lf 6789149491433807593480) (lf 7315693605) (lf 7315693605))) (node (node (lf 918820095354028164) (lf 3342703) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 64324987297813) (lf 112160655638556) (lf 64324987297813) (lf 64324987297813)) (node (lf 14966907023) (lf 1130511267736879112) (lf 14966907023) (lf 14966907023)) (node (lf 15906726093) (lf 738667310071709708) (lf 15906726093) (lf 15906726093))) (node (node (lf 47832446984211) (lf 1008913529518686238) (lf 47832446984211) (lf 47832446984211)) (node (lf 4362543157) (lf 1135002771930857512) (lf 4362543157) (lf 4362543157)) (node (lf 135804250415255) (lf 137998776270870) (lf 135804250415255) (lf 135804250415255)) (node (lf 13798732086116386390070) (lf 7969669061156398088212) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 15101075613) (lf 1135017070347386952) (lf 15101075613) (lf 15101075613)) (node (lf 17114341567) (lf 139649520484396) (lf 17114341567) (lf 17114341567)) (node (lf 16980386013) (lf 138005219033168) (lf 16980386013) (lf 16980386013)) (node (lf 3244301) (lf 8781532974780047196196) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10134610055) (lf 3440973) (lf 9076870070726705397868) (lf 10134610055)) (node (lf 12684992653) (lf 1144026463994478608) (lf 12684992653) (lf 12684992653)) (node (lf 119310502125705) (lf 138551887888456) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449944167) (lf 882780299124572168) (lf 7449944167) (lf 7449944167))) (node (node (lf 11745222795) (lf 3416479) (lf 11745222795) (lf 11745222795)) (node (lf 134702859460773) (lf 819741997224230942) (lf 134702859460773) (lf 134702859460773)) (node (lf 1728595) (lf 1130537656016338952) (lf 1728595) (lf 1728595)) (node (lf 1648378493627318318) (lf 8560172032700990390284) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 1543675913) (lf 1597480) (lf 1543675913) (lf 1543675913)) (node (lf 1564861) (lf 963880277192015912) (lf 1564861) (lf 1564861)) (node (lf 5973385289) (lf 1130504672680280102) (lf 5973385289) (lf 5973385289)) (node (lf 1024123) (lf 8707754996888236507156) (lf 1024123) (lf 1024123))) (node (node (lf 29140078338053) (lf 1144030862041055299) (lf 29140078338053) (lf 29140078338053)) (node (lf 581699) (lf 7896161322331974303790) (lf 581699) (lf 581699)) (node (lf 1843423) (lf 1108015261108060268) (lf 1843423) (lf 1843423)) (node (lf 3391773) (lf 8707908128071660404772) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 286725) (lf 3359007) (lf 8560118003799113007142) (lf 286725)) (node (lf 125906229502117) (lf 15033172035) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663171) (lf 9371909855430677545006) (lf 1663171) (lf 1663171)) (node (lf 14967038111) (lf 5460866824533992112136) (lf 14967038111) (lf 14967038111))) (node (node (lf 13356032135) (lf 3211601) (lf 13356032135) (lf 13356032135)) (node (lf 1433647) (lf 15033171984) (lf 1433647) (lf 1433647)) (node (lf 128107668906121) (lf 9298113888429124780108) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449927751) (lf 9076680864566774104072) (lf 7449927751) (lf 7449927751))) (node (node (lf 783713206178758790) (lf 107212852920336) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002839869819446395028) (lf 1134993975837786142) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309215443) (lf 1130484879725854732) (lf 16309215443) (lf 16309215443)) (node (lf 17114718439) (lf 1098955282677628940) (lf 17114718439) (lf 17114718439))) (node (node (lf 5973155863) (lf 918828892922937388) (lf 5973155863) (lf 5973155863)) (node (lf 1564851) (lf 954875276826345512) (lf 1564851) (lf 1564851)) (node (lf 123709622509769) (lf 1044926383417786406) (lf 123709622509769) (lf 123709622509769)) (node (lf 2056427) (lf 7305649325995941199894) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1204363) (lf 3506473) (lf 8707755016679445807160) (lf 1204363)) (node (lf 127005875364007) (lf 900805692213133328) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412634141899923931268) (lf 116560312827956) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 942183) (lf 6124958618387998687240) (lf 942183) (lf 942183))) (node (node (lf 13422895236) (lf 3440987) (lf 13422895236) (lf 13422895236)) (node (lf 131403384971407) (lf 954848888546983964) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928820162629) (lf 123159664394326) (lf 59928820162629) (lf 59928820162629)) (node (lf 1908841) (lf 8781713103371979554824) (lf 1908841) (lf 1908841))) (node (node (lf 14161207443) (lf 774708756574732316) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957911) (lf 7896107270340352737310) (lf 101717107957911) (lf 101717107957911)) (node (lf 134705007239381) (lf 1071941932861472780) (lf 134705007239381) (lf 134705007239381)) (node (lf 16443662547) (lf 8559964868217642598414) (lf 16443662547) (lf 16443662547))) (node (node (lf 1269907) (lf 954862087988478004) (lf 1269907) (lf 1269907)) (node (lf 4094074909) (lf 7895990184446622285868) (lf 4094074909) (lf 4094074909)) (node (lf 1810643) (lf 891820483057057819) (lf 1810643) (lf 1810643)) (node (lf 69826975227967) (lf 9076626829067826954262) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 4630814725) (lf 3473723) (lf 1098986069003206724) (lf 4630814725)) (node (lf 57728185999369) (lf 105557411561488) (lf 57728185999369) (lf 57728185999369)) (node (lf 1646665) (lf 8265096208204882935862) (lf 1646665) (lf 1646665)) (node (lf 1925315) (lf 7231799291609604079624) (lf 1925315) (lf 1925315))) (node (node (lf 42333143965709) (lf 3211625) (lf 42333143965709) (lf 42333143965709)) (node (lf 12282388627) (lf 8264952078723155656732) (lf 12282388627) (lf 12282388627)) (node (lf 130306960629901) (lf 698139315229851656) (lf 130306960629901) (lf 130306960629901)) (node (lf 9224444023324234301610) (lf 6789068428839538032652) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 810733704834072708) (lf 10469531676) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653869361651925142) (lf 9372080983420424912926) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426780905495) (lf 1130504671472320532) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664330421) (lf 9002839848374808018958) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10551960982613777399830) (lf 12885450816) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592303) (lf 112161729380396) (lf 4362592303) (lf 4362592303)) (node (lf 6510321741) (lf 1062958374113345606) (lf 6510321741) (lf 6510321741)) (node (lf 3318163) (lf 7231952429390097743908) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764803079) (lf 3227975) (lf 1044953867785797712) (lf 4764803079)) (node (lf 11068532865973856059428) (lf 12080021520) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57729259970569) (lf 123158187999296) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443580645) (lf 8781397851398063046664) (lf 16443580645) (lf 16443580645))) (node (node (lf 1171471) (lf 3309941) (lf 1171471) (lf 1171471)) (node (lf 101716973740181) (lf 117658213859356) (lf 101716973740181) (lf 101716973740181)) (node (lf 130856783528078) (lf 137997836746760) (lf 130856783528078) (lf 130856783528078)) (node (lf 15906676909) (lf 9002749775282748817420) (lf 15906676909) (lf 15906676909))) (node (node (lf 118209782145171) (lf 1144001175226966046) (lf 118209782145171) (lf 118209782145171)) (node (lf 105565532897460) (lf 12080021544) (lf 105565532897460) (lf 105565532897460)) (node (lf 9076798002144061571270) (lf 1130494776941264932) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204310421687) (lf 738671708118220820) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 15033958556) (lf 1008918473160097859) (lf 15033958556) (lf 15033958556)) (node (lf 17114325167) (lf 100067235512366) (lf 17114325167) (lf 17114325167)) (node (lf 16980353229) (lf 1130533263338471512) (lf 16980353229) (lf 16980353229)) (node (lf 3375377) (lf 9002902910864219226148) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 155659) (lf 3490079) (lf 1062940778772955174) (lf 155659)) (node (lf 1026919682631049378) (lf 1144037459110920259) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 97926681115943860034904130) (lf 138550143057966) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1843297) (lf 6789032397843495747592) (lf 1843297) (lf 1843297))) (node (node (lf 2751537159) (lf 3391829) (lf 2751537159) (lf 2751537159)) (node (lf 11142112669538808283150) (lf 1144052852273938448) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1044953874296258696) (lf 9298167931624653324364) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 6912794663) (lf 8707754990291166740488) (lf 6912794663) (lf 6912794663))) (node (node (lf 44531361882121) (lf 105557613084688) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339772796967) (lf 94568603549726) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327403610181) (lf 882782497342185484) (lf 64327403610181) (lf 64327403610181)) (node (lf 1958063) (lf 8781695091172493295628) (lf 1958063) (lf 1958063))) (node (node (lf 5973155849) (lf 1008913530458210348) (lf 5973155849) (lf 5973155849)) (node (lf 1466539) (lf 1144026463994478632) (lf 1466539) (lf 1466539)) (node (lf 119311374647496) (lf 1130537658029604902) (lf 119311374647496) (lf 119311374647496)) (node (lf 68727329366077) (lf 8707601875600417259542) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1597587) (lf 3457325) (lf 8707908139066776682552) (lf 1597587)) (node (lf 1035923583015338118) (lf 1144000075715018768) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 47833655336967) (lf 9298167918430513791028) (lf 47833655336967) (lf 47833655336967)) (node (lf 942147) (lf 8707502788712033533960) (lf 942147) (lf 942147))) (node (node (lf 9597722763) (lf 3375457) (lf 9597722763) (lf 9597722763)) (node (lf 12953444525) (lf 6420241642551826022428) (lf 12953444525) (lf 12953444525)) (node (lf 59928820162573) (lf 139652339056726) (lf 59928820162573) (lf 59928820162573)) (node (lf 13282128667113555558440) (lf 5534662810227242549260) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1946329107) (lf 810733699330375708) (lf 1946329107) (lf 1946329107)) (node (lf 135802505339063) (lf 112160789856286) (lf 135802505339063) (lf 135802505339063)) (node (lf 134704738771093) (lf 738675560569667598) (lf 134704738771093) (lf 134704738771093)) (node (lf 16309182643) (lf 7305649321597894688782) (lf 16309182643) (lf 16309182643))) (node (node (lf 10478164980977407000588) (lf 864791194952532022) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8389107741) (lf 7527082324569524437036) (lf 8389107741) (lf 8389107741)) (node (lf 1827027) (lf 138001863278660) (lf 1827027) (lf 1827027)) (node (lf 1148555359906676926) (lf 1044917583902015510) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 13221568645) (lf 3408193) (lf 8781623064364780814404) (lf 13221568645)) (node (lf 1400875) (lf 327696) (lf 1400875) (lf 1400875)) (node (lf 40136939708425) (lf 9298167919530025418806) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876069) (lf 8707538817509052563464) (lf 1876069) (lf 1876069))) (node (node (lf 81000833945388945089052676) (lf 3342697) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1482805) (lf 7896071240443822080028) (lf 1482805) (lf 1482805)) (node (lf 1062970472097464460) (lf 1130493675550572552) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 59930564993069) (lf 6051207673089068548108) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 954862087519248516) (lf 810734798842003486) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1515577) (lf 918828887084204072) (lf 1515577) (lf 1515577)) (node (lf 119311441748167) (lf 972858891627593748) (lf 119311441748167) (lf 119311441748167)) (node (lf 1135041812513849524) (lf 1062927584633421838) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 14966579351) (lf 918844286085726280) (lf 14966579351) (lf 14966579351)) (node (lf 4228309023) (lf 116559775957036) (lf 4228309023) (lf 4228309023)) (node (lf 8389369941) (lf 1130538759688732742) (lf 8389369941) (lf 8389369941)) (node (lf 3178761) (lf 8707691955289546227748) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617434119) (lf 3375433) (lf 1099008059235991632) (lf 2617434119)) (node (lf 11611234469) (lf 918844280247222288) (lf 11611234469) (lf 11611234469)) (node (lf 57730333745161) (lf 112163608428616) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906676933) (lf 7969822176946659196936) (lf 15906676933) (lf 15906676933))) (node (node (lf 25840603750411) (lf 3277175) (lf 25840603750411) (lf 25840603750411)) (node (lf 103916265447589) (lf 9371954881531346681884) (lf 103916265447589) (lf 103916265447589)) (node (lf 44535388905489) (lf 1044920334828765192) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104127590605) (lf 8707610877302113878028) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 118209782145159) (lf 109964249595944) (lf 118209782145159) (lf 118209782145159)) (node (lf 499763) (lf 963870381587218472) (lf 499763) (lf 499763)) (node (lf 9076798002144061472918) (lf 137999715794980) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 135805189939383) (lf 828743700665794580) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 417827) (lf 1144026466477916236) (lf 417827) (lf 417827)) (node (lf 12953575609) (lf 105564793733166) (lf 12953575609) (lf 12953575609)) (node (lf 6510338135) (lf 1130533264412213352) (lf 6510338135) (lf 6510338135)) (node (lf 3522833) (lf 1071946878650286116) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1138821) (lf 3309861) (lf 9003056034351061729318) (lf 1138821)) (node (lf 1368103) (lf 17046986878) (lf 1368103) (lf 1368103)) (node (lf 117111747322053) (lf 7822284277342989189172) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101321433) (lf 7969624018563054534664) (lf 15101321433) (lf 15101321433))) (node (node (lf 4899086345) (lf 3359063) (lf 4899086345) (lf 4899086345)) (node (lf 11745452199) (lf 6715326497336932417564) (lf 11745452199) (lf 11745452199)) (node (lf 15772262603) (lf 9372081008709192351820) (lf 15772262603) (lf 15772262603)) (node (lf 15638257831) (lf 1044909887320621064) (lf 15638257831) (lf 15638257831))) (node (node (lf 1225023080250851336) (lf 116553870237712) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 30239992635415) (lf 7896017198347805163550) (lf 30239992635415) (lf 30239992635415)) (node (lf 102762089264516544363790356) (lf 1130512367516958732) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16040960233) (lf 6789068429939049660430) (lf 16040960233) (lf 16040960233))) (node (node (lf 1261056277933637640) (lf 864786790463569966) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 2056347) (lf 1144031961552699432) (lf 2056347) (lf 2056347)) (node (lf 761939) (lf 138001057972280) (lf 761939) (lf 761939)) (node (lf 1139548161054572732) (lf 7231952421693516349462) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1409359877) (lf 3457327) (lf 7969885260326791331908) (lf 1409359877)) (node (lf 22542605918217) (lf 819741997224149008) (lf 22542605918217) (lf 22542605918217)) (node (lf 14430052551) (lf 8265006136212335362102) (lf 14430052551) (lf 14430052551)) (node (lf 1990885) (lf 6051198663690790535176) (lf 1990885) (lf 1990885))) (node (node (lf 13624270987) (lf 3514795) (lf 13624270987) (lf 13624270987)) (node (lf 12886327468) (lf 9371720694350722990108) (lf 12886327468) (lf 12886327468)) (node (lf 100344237589254090412032012) (lf 9372081019704308629600) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638257865) (lf 639588118269378572) (lf 15638257865) (lf 15638257865))) (node (node (lf 5704687637) (lf 900827138327379996) (lf 5704687637) (lf 5704687637)) (node (lf 100617327796375) (lf 116558836432926) (lf 100617327796375) (lf 100617327796375)) (node (lf 8117540287063797563540) (lf 1130511268139532302) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 68727329169461) (lf 8707601871202370748430) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10537312397) (lf 1144014371850010678) (lf 10537312397) (lf 10537312397)) (node (lf 12685058221) (lf 8264961094718503436332) (lf 12685058221) (lf 12685058221)) (node (lf 1728715) (lf 1062957274601717828) (lf 1728715) (lf 1728715)) (node (lf 8523620417) (lf 6789149506826970382372) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 11074183301) (lf 3547567) (lf 1044943972181082182) (lf 11074183301)) (node (lf 11745468587) (lf 900814488306286608) (lf 11745468587) (lf 11745468587)) (node (lf 57730333745223) (lf 109964048269376) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047258149) (lf 738665111048454152) (lf 7047258149) (lf 7047258149))) (node (node (lf 112710479093893) (lf 3244399) (lf 112710479093893) (lf 112710479093893)) (node (lf 31339638464533) (lf 109961632350236) (lf 31339638464533) (lf 31339638464533)) (node (lf 13624729743) (lf 1130504670667014152) (lf 13624729743) (lf 13624729743)) (node (lf 13429720636300764741676) (lf 6789140486433576091660) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 3691241495) (lf 900827138461597726) (lf 3691241495) (lf 3691241495)) (node (lf 4362543159) (lf 810743593928343592) (lf 4362543159) (lf 4362543159)) (node (lf 122610110881943) (lf 1130537656821645332) (lf 122610110881943) (lf 122610110881943)) (node (lf 65428660084791) (lf 6051207677487115059220) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 12953313437) (lf 963880277192015939) (lf 12953313437) (lf 12953313437)) (node (lf 8523341855) (lf 9298167914032467279916) (lf 8523341855) (lf 8523341855)) (node (lf 8389369885) (lf 138004547862608) (lf 8389369885) (lf 8389369885)) (node (lf 3457291) (lf 7969876235535350530084) (lf 3457291) (lf 3457291)))) (node (node (node (lf 10134560903) (lf 3490121) (lf 8781713156148537688168) (lf 10134560903)) (node (lf 12684992677) (lf 954875276826345488) (lf 12684992677) (lf 12684992677)) (node (lf 128106595147973) (lf 9371909869724328706120) (lf 128106595147973) (lf 128106595147973)) (node (lf 15369543845) (lf 9002839845076273135624) (lf 15369543845) (lf 15369543845))) (node (node (lf 9961448981879765196806) (lf 3187075) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 134702591025317) (lf 774706000279437342) (lf 134702591025317) (lf 134702591025317)) (node (lf 1513254010118275088) (lf 1071941932593037320) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 1957999) (lf 9002839847275296391180) (lf 1957999) (lf 1957999))) (node (node (lf 963870385950048390) (lf 116561319460904) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1007679) (lf 12885426216) (lf 1007679) (lf 1007679)) (node (lf 6510288983) (lf 1062939682415673380) (lf 6510288983) (lf 6510288983)) (node (lf 1112522164304265398) (lf 9002839851673342902292) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1466531) (lf 14227767363) (lf 1466531) (lf 1466531)) (node (lf 1581245) (lf 112161863598126) (lf 1581245) (lf 1581245)) (node (lf 6376054815) (lf 1130534364192292972) (lf 6376054815) (lf 6376054815)) (node (lf 3424537) (lf 8707836070477622345764) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1138823) (lf 3309863) (lf 8560172056890246201400) (lf 1138823)) (node (lf 88859811120685952419553314) (lf 711654505045000208) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 125908377247941) (lf 109963242962996) (lf 125908377247941) (lf 125908377247941)) (node (lf 876645) (lf 9002641686692668473352) (lf 876645) (lf 876645))) (node (node (lf 109960357789828) (lf 3539287) (lf 109960357789828) (lf 109960357789828)) (node (lf 16040452263) (lf 774704900767809564) (lf 16040452263) (lf 16040452263)) (node (lf 1679437) (lf 9298167936022699835476) (lf 1679437) (lf 1679437)) (node (lf 16577781959) (lf 8560262102494514708488) (lf 16577781959) (lf 16577781959))) (node (node (lf 10134659219) (lf 1597456) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 8264961087021922041886) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311307530437) (lf 972854493581082636) (lf 119311307530437) (lf 119311307530437)) (node (lf 15973843176) (lf 7231799294908138962958) (lf 15973843176) (lf 15973843176))) (node (node (lf 253979) (lf 1135002771931029550) (lf 253979) (lf 253979)) (node (lf 4362575917) (lf 16912449576) (lf 4362575917) (lf 4362575917)) (node (lf 1007711) (lf 1130531062167699512) (lf 1007711) (lf 1007711)) (node (lf 8523800687) (lf 8560117995003019984918) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 2483134469) (lf 3359031) (lf 9076689904751377694788) (lf 2483134469)) (node (lf 57727112241161) (lf 1134993975837704208) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503909063) (lf 7896125297933001785398) (lf 15503909063) (lf 15503909063)) (node (lf 1990887) (lf 7969660047360073564168) (lf 1990887) (lf 1990887))) (node (node (lf 24740152582155) (lf 3228003) (lf 24740152582155) (lf 24740152582155)) (node (lf 7717953587) (lf 95667980976156) (lf 7717953587) (lf 7717953587)) (node (lf 112713566560397) (lf 698134917183275016) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040960235) (lf 9076437672385918910476) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516339626117) (lf 954848888547205148) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802505322663) (lf 9298167906335885885470) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002018649834291348) (lf 1130533258372415502) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 139104664576181) (lf 7231952417295469838350) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 8117414155484147122316) (lf 954868679756505152) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16980091053) (lf 109962706092076) (lf 16980091053) (lf 16980091053)) (node (lf 1663131) (lf 1130538759554515012) (lf 1663131) (lf 1663131)) (node (lf 3195139) (lf 7969741127546529169444) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1105927) (lf 3293509) (lf 8560262136579375169606) (lf 1105927)) (node (lf 15772016811) (lf 11677319184) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874309) (lf 8265105220901695832128) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564549) (lf 7231871349203642138632) (lf 7852564549) (lf 7852564549))) (node (node (lf 918828891447050372) (lf 3482023) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93089501971846011145191444) (lf 9371864809538799108124) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16040648847) (lf 891787497707888648) (lf 16040648847) (lf 16040648847)) (node (lf 15906726061) (lf 7969732107153134878732) (lf 15906726061) (lf 15906726061))) (node (node (lf 47832447049751) (lf 10940039198) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825639465) (lf 1144009971319816232) (lf 3825639465) (lf 3825639465)) (node (lf 135804116164807) (lf 1044920335768289302) (lf 135804116164807) (lf 135804116164807)) (node (lf 13798732086116386258998) (lf 8707538824106122330132) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 12886196380) (lf 1144024264971190339) (lf 12886196380) (lf 12886196380)) (node (lf 12819292335) (lf 9372080991117006307372) (lf 12819292335) (lf 12819292335)) (node (lf 15101304989) (lf 1044953867785797659) (lf 15101304989) (lf 15101304989)) (node (lf 3162383) (lf 891802891542118436) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11208351879) (lf 3457357) (lf 9076897092324469669996) (lf 11208351879)) (node (lf 15906218125) (lf 14227767312) (lf 15906218125) (lf 15906218125)) (node (lf 128106595147913) (lf 139651399532616) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986815079) (lf 7969876220142187741192) (lf 7986815079) (lf 7986815079))) (node (node (lf 96217938911367) (lf 3441021) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702322458773) (lf 918821190502776862) (lf 134702322458773) (lf 134702322458773)) (node (lf 5839167571) (lf 1107970729612066824) (lf 5839167571) (lf 5839167571)) (node (lf 1648386740300070958) (lf 8707754992490189996044) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 3825393685) (lf 138549404860456) (lf 3825393685) (lf 3825393685)) (node (lf 1548467) (lf 1008916274136809512) (lf 1548467) (lf 1548467)) (node (lf 6510288969) (lf 1130511269750145062) (lf 6510288969) (lf 6510288969)) (node (lf 1040507) (lf 1062930883168305172) (lf 1040507) (lf 1040507))) (node (node (lf 55528894341157) (lf 14362632278) (lf 55528894341157) (lf 55528894341157)) (node (lf 614467) (lf 8265096203806836424750) (lf 614467) (lf 614467)) (node (lf 17114603743) (lf 1108015258960576620) (lf 17114603743) (lf 17114603743)) (node (lf 3440925) (lf 8781695104366632828964) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 548869) (lf 3408159) (lf 8707691956389057855526) (lf 548869)) (node (lf 125905692565637) (lf 15033983072) (lf 125905692565637) (lf 125905692565637)) (node (lf 1728707) (lf 123156980039726) (lf 1728707) (lf 1728707)) (node (lf 2089183) (lf 5534653800828964536328) (lf 2089183) (lf 2089183))) (node (node (lf 7305658333200028598407) (lf 3244369) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 25841409253391) (lf 1135030259721961488) (lf 25841409253391) (lf 25841409253391)) (node (lf 1044953874296258756) (lf 117661435084876) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7449927719) (lf 891787498379329544) (lf 7449927719) (lf 7449927719))) (node (node (lf 9346855575561) (lf 86865915133968) (lf 9346855575561) (lf 9346855575561)) (node (lf 9002857884217955877012) (lf 1144001175226744862) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134419) (lf 1130493675819008012) (lf 14430134419) (lf 14430134419)) (node (lf 1958119) (lf 1107962482066587660) (lf 1958119) (lf 1958119))) (node (node (lf 3825377289) (lf 918828887084392492) (lf 3825377289) (lf 3825377289)) (node (lf 1564843) (lf 1008918473160097832) (lf 1564843) (lf 1564843)) (node (lf 123709622493385) (lf 1130531060959739942) (lf 123709622493385) (lf 123709622493385)) (node (lf 2072701) (lf 738672807629848598) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1335435) (lf 3375405) (lf 1044936275599687736) (lf 1335435)) (node (lf 127005875298439) (lf 954848888546885648) (lf 127005875298439) (lf 127005875298439)) (node (lf 8412670170696942895236) (lf 117659824472116) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 843843) (lf 6789041405042750504968) (lf 843843) (lf 843843))) (node (node (lf 1138699) (lf 3490139) (lf 1138699) (lf 1138699)) (node (lf 131403384938639) (lf 1008892084880736284) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535388872717) (lf 9298167937122211463254) (lf 44535388872717) (lf 44535388872717)) (node (lf 57731139051561) (lf 9003074032256896827400) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 14161436819) (lf 774704902311346204) (lf 14161436819) (lf 14161436819)) (node (lf 135802102669491) (lf 109961766567966) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510599237781) (lf 1130537656284774412) (lf 121510599237781) (lf 121510599237781)) (node (lf 16443662515) (lf 6125057700878335901710) (lf 16443662515) (lf 16443662515))) (node (node (lf 1269899) (lf 1008905279020490804) (lf 1269899) (lf 1269899)) (node (lf 8389107765) (lf 8264925065921484406828) (lf 8389107765) (lf 8389107765)) (node (lf 1810635) (lf 1130512371275055172) (lf 1810635) (lf 1810635)) (node (lf 1148555360443678942) (lf 882787995705966614) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 9463472261) (lf 3506491) (lf 1107993268392165444) (lf 9463472261)) (node (lf 10920724715757726105608) (lf 109955994943504) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 44535120453701) (lf 116560447045686) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925283) (lf 675614716265152520) (lf 1925283) (lf 1925283))) (node (node (lf 42334217707533) (lf 3228009) (lf 42334217707533) (lf 42334217707533)) (node (lf 16308953267) (lf 98966515908636) (lf 16308953267) (lf 16308953267)) (node (lf 1062970472097464516) (lf 1130484879457419272) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1941613) (lf 666609716033650700) (lf 1941613) (lf 1941613))) (node (node (lf 954848892909928580) (lf 1134992876326379548) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076626847213796245654) (lf 783720896249823272) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038939215151174) (lf 882786895388696596) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 134705544077493) (lf 9076626824669780443150) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10551960982613777399822) (lf 13087801408) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592287) (lf 9298077842039919706156) (lf 4362592287) (lf 4362592287)) (node (lf 8389402717) (lf 1130533262130511942) (lf 8389402717) (lf 8389402717)) (node (lf 3326211) (lf 7305739405685070168100) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1543626759) (lf 3260743) (lf 1062968266563715152) (lf 1543626759)) (node (lf 11068532857727317475340) (lf 1008906378532012048) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 57730333810761) (lf 138551351017536) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638241477) (lf 7231952413996934955016) (lf 15638241477) (lf 15638241477))) (node (node (lf 25839664226315) (lf 3162487) (lf 25839664226315) (lf 25839664226315)) (node (lf 99517816152213) (lf 9371909845535072895004) (lf 99517816152213) (lf 99517816152213)) (node (lf 130856783495310) (lf 972852292208517128) (lf 130856783495310) (lf 130856783495310)) (node (lf 16980484301) (lf 6789149493632830849036) (lf 16980484301) (lf 16980484301))) (node (node (lf 100615985488007) (lf 94560953106467) (lf 100615985488007) (lf 100615985488007)) (node (lf 12416630964) (lf 1135006070465789992) (lf 12416630964) (lf 12416630964)) (node (lf 8191327264458147414166) (lf 828752501791981604) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204310323415) (lf 8560027921910960783380) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 303139) (lf 13690830915) (lf 303139) (lf 303139)) (node (lf 17114325151) (lf 9371765740242601426990) (lf 17114325151) (lf 17114325151)) (node (lf 14832738461) (lf 1130537661385048152) (lf 14832738461) (lf 14832738461)) (node (lf 3408145) (lf 972867685371740196) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 548875) (lf 3522847) (lf 1071947978161913894) (lf 548875)) (node (lf 1026915284114751620) (lf 16912769148) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926090784102505085681668) (lf 139649654702126) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510321745) (lf 7231754255613330292744) (lf 6510321745) (lf 6510321745))) (node (node (lf 1140924421) (lf 3424597) (lf 1140924421) (lf 1140924421)) (node (lf 11142328850567594852390) (lf 711654505716105244) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1044953874296242312) (lf 9371954907919625748556) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16040927463) (lf 9002902895471056437256) (lf 16040927463) (lf 16040927463))) (node (node (lf 1224988445433233416) (lf 109964249595920) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 31339772698647) (lf 9371720695450234617886) (lf 31339772698647) (lf 31339772698647)) (node (lf 48933972254741) (lf 882790748511567884) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114718443) (lf 9076861010750892507148) (lf 17114718443) (lf 17114718443))) (node (node (lf 1261038683465875464) (lf 11544059948) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1466523) (lf 1008922871206674472) (lf 1466523) (lf 1466523)) (node (lf 123159866687688) (lf 1130538757541249062) (lf 123159866687688) (lf 123159866687688)) (node (lf 114852565098911132447113276) (lf 8781388851895389683734) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 7158066364012550996100) (lf 3506477) (lf 9003056044246666379320) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 86864103194640) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12027736542807803314182) (lf 9371954894725486215220) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 106994141370981130044981282) (lf 9002650693891923230728) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11476770955) (lf 3408225) (lf 11476770955) (lf 11476770955)) (node (lf 1433773) (lf 7895981168451274506268) (lf 1433773) (lf 1433773)) (node (lf 59929625468997) (lf 9372081014206750490710) (lf 59929625468997) (lf 59929625468997)) (node (lf 13282128667113555558440) (lf 6051171644292049518604) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 5704425491) (lf 819740898585133084) (lf 5704425491) (lf 5704425491)) (node (lf 101717107859607) (lf 9298077834343338311710) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510330671253) (lf 1130493675953225742) (lf 121510330671253) (lf 121510330671253)) (node (lf 9224480056519836713138) (lf 738668409583337486) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10478164998020038606868) (lf 864791188510081078) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953559221) (lf 7896017206044386557996) (lf 12953559221) (lf 12953559221)) (node (lf 1827019) (lf 972885277557686299) (lf 1827019) (lf 1827019)) (node (lf 9408965512754617893054) (lf 1062931982679932950) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10000375941) (lf 3440961) (lf 8707908145663846449220) (lf 10000375941)) (node (lf 3154485291) (lf 138546786926608) (lf 3154485291) (lf 3154485291)) (node (lf 48933703852103) (lf 9371954895824997842998) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315726437) (lf 6125057697579801018376) (lf 7315726437) (lf 7315726437))) (node (node (lf 95118293049483) (lf 3195245) (lf 95118293049483) (lf 95118293049483)) (node (lf 31339638579237) (lf 8265006121918684200988) (lf 31339638579237) (lf 31339638579237)) (node (lf 8707854107422429315212) (lf 747682759421771784) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792233005) (lf 6789077436038792790028) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1237015) (lf 819741998096760862) (lf 1237015) (lf 1237015)) (node (lf 35737953558581) (lf 1008900880973791272) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804250415315) (lf 1044920335634071572) (lf 135804250415315) (lf 135804250415315)) (node (lf 1103514964915290292) (lf 1107963581578215438) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 12819095695) (lf 918844280247222339) (lf 12819095695) (lf 12819095695)) (node (lf 8523341879) (lf 8265105209906579554348) (lf 8523341879) (lf 8523341879)) (node (lf 6241820701) (lf 138003205521488) (lf 6241820701) (lf 6241820701)) (node (lf 3211529) (lf 9002839860469435924516) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764917767) (lf 3408201) (lf 1108015258624950352) (lf 4764917767)) (node (lf 11611234445) (lf 963880277192015888) (lf 11611234445) (lf 11611234445)) (node (lf 99135164195684672269221896) (lf 9371864833728054919240) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906676901) (lf 8560117987306438590472) (lf 15906676901) (lf 15906676901))) (node (node (lf 9961376916589078724614) (lf 3309943) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 103916265447573) (lf 138548935098396) (lf 103916265447573) (lf 103916265447573)) (node (lf 53331750395921) (lf 1130531058946473992) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104127590573) (lf 7231952416195958210572) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 819742003734659206) (lf 112155286634531) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 499755) (lf 1008906378532012072) (lf 499755) (lf 499755)) (node (lf 9076798001593970114710) (lf 972867689868099620) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1144050111280365782) (lf 7969822183543728963604) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1351843) (lf 1144026463994478659) (lf 1351843) (lf 1351843)) (node (lf 1581247) (lf 9371810776238875213870) (lf 1581247) (lf 1581247)) (node (lf 8523620447) (lf 1130534363923857512) (lf 8523620447) (lf 8523620447)) (node (lf 3277079) (lf 1098968476817162276) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1204357) (lf 3162407) (lf 9076861025044543668262) (lf 1204357)) (node (lf 30239724216359) (lf 17046683715) (lf 30239724216359) (lf 30239724216359)) (node (lf 125907840344261) (lf 8265006135112823734324) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101305049) (lf 8559919828922833928200) (lf 15101305049) (lf 15101305049))) (node (node (lf 4899282953) (lf 3408215) (lf 4899282953) (lf 4899282953)) (node (lf 11745452175) (lf 7526983236581629083676) (lf 11745452175) (lf 11745452175)) (node (lf 13758980235) (lf 117661971955796) (lf 13758980235) (lf 13758980235)) (node (lf 16577847527) (lf 1062924286098538504) (lf 16577847527) (lf 16577847527))) (node (node (lf 1225023080250834952) (lf 123151745310736) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 65424633159703) (lf 8264952079822667284510) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726248130400632852) (lf 85221547048972) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1958125) (lf 6051207674188580175886) (lf 1958125) (lf 1958125))) (node (node (lf 1261056277933621256) (lf 900827139535339566) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 9224227824150015983770) (lf 15033172008) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 761931) (lf 972878684984377400) (lf 761931) (lf 761931)) (node (lf 1139548160517701820) (lf 7305739397988488773654) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 2483101701) (lf 3506479) (lf 8560181070686570725444) (lf 2483101701)) (node (lf 57727112241189) (lf 918821190502694928) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503794375) (lf 105565330604086) (lf 15503794375) (lf 15503794375)) (node (lf 1876163) (lf 6789068426640514777096) (lf 1876163) (lf 1876163))) (node (node (lf 13624500363) (lf 3539297) (lf 13624500363) (lf 13624500363)) (node (lf 1466419) (lf 7527055294175667142684) (lf 1466419) (lf 1466419)) (node (lf 100344827939109294114947084) (lf 139654889193596) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638241481) (lf 7969633027961332547596) (lf 15638241481) (lf 15638241481))) (node (node (lf 46732801187861) (lf 918823944650850332) (lf 46732801187861) (lf 46732801187861)) (node (lf 135801968418983) (lf 117658348077086) (lf 135801968418983) (lf 135801968418983)) (node (lf 9003002018649834406036) (lf 85221681266702) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13724936101522781798452) (lf 9076536752677232869390) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 12684861589) (lf 900825483422752832) (lf 12684861589) (lf 12684861589)) (node (lf 12685058205) (lf 100067101294636) (lf 12685058205) (lf 12685058205)) (node (lf 2056403) (lf 1130533261996294212) (lf 2056403) (lf 2056403)) (node (lf 8389402689) (lf 7231871364596804927524) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 13221666949) (lf 3178821) (lf 1062958370958999622) (lf 13221666949)) (node (lf 11611234443) (lf 954857684640038928) (lf 11611234443) (lf 11611234443)) (node (lf 48933166964745) (lf 112163071557696) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852630117) (lf 8560027915313891016712) (lf 7852630117) (lf 7852630117))) (node (node (lf 112711552966797) (lf 3285391) (lf 112711552966797) (lf 112711552966797)) (node (lf 64325255864357) (lf 7896125283639350624284) (lf 64325255864357) (lf 64325255864357)) (node (lf 16040681615) (lf 882780298318929928) (lf 16040681615) (lf 16040681615)) (node (lf 13429788191944442740780) (lf 7231862344203410636812) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 5838725143) (lf 963857187447791646) (lf 5838725143) (lf 5838725143)) (node (lf 3825655849) (lf 1008901980485435432) (lf 3825655849) (lf 3825655849)) (node (lf 135804250415303) (lf 828747553654112278) (lf 135804250415303) (lf 135804250415303)) (node (lf 69826975031351) (lf 6789077440436839301140) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 15100797085) (lf 13422362691) (lf 15100797085) (lf 15100797085)) (node (lf 12953575607) (lf 9371954890327439704108) (lf 12953575607) (lf 12953575607)) (node (lf 15101305045) (lf 138004682096720) (lf 15101305045) (lf 15101305045)) (node (lf 3178765) (lf 8560172045895129923620) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208302727) (lf 3375437) (lf 9003074085033454960744) (lf 11208302727)) (node (lf 11611185293) (lf 1008918473160097808) (lf 11611185293) (lf 11611185293)) (node (lf 110514274869385) (lf 123158724870216) (lf 110514274869385) (lf 110514274869385)) (node (lf 9003074085041038983332) (lf 9076626821371245559816) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 96217938911371) (lf 3219847) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702591025301) (lf 783713199668396062) (lf 134702591025301) (lf 134702591025301)) (node (lf 1513262256791060496) (lf 1130534357481406472) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 69826438324271) (lf 882782498147827724) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 963870386419851398) (lf 123156241842216) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 417835) (lf 918844280247222312) (lf 417835) (lf 417835)) (node (lf 5973401673) (lf 1130537657895387172) (lf 5973401673) (lf 5973401673)) (node (lf 1144050110474928310) (lf 882786896194338836) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1351717) (lf 1135023665269669972) (lf 1351717) (lf 1351717)) (node (lf 1581241) (lf 9298077843139431333934) (lf 1581241) (lf 1581241)) (node (lf 8523603999) (lf 1130537662727225452) (lf 8523603999) (lf 8523603999)) (node (lf 3473689) (lf 8781623046772594769956) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1204359) (lf 3326247) (lf 8707746009480191049784) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 85764591550480) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 117111747289221) (lf 8265060178308352278580) (lf 117111747289221) (lf 117111747289221)) (node (lf 942181) (lf 9076428662987640897544) (lf 942181) (lf 942181))) (node (node (lf 109960357789828) (lf 3277145) (lf 109960357789828) (lf 109960357789828)) (node (lf 12819226767) (lf 783712100156768284) (lf 12819226767) (lf 12819226767)) (node (lf 44535388921925) (lf 9371954912317672259668) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577781927) (lf 8707836055084459556872) (lf 16577781927) (lf 16577781927))) (node (node (lf 12013707411) (lf 138546787147792) (lf 12013707411) (lf 12013707411)) (node (lf 93696104703966975552176150) (lf 100066161770526) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134704738771155) (lf 1130531059214909452) (lf 134704738771155) (lf 134704738771155)) (node (lf 1990771) (lf 7305586271203111387150) (lf 1990771) (lf 1990771))) (node (node (lf 221195) (lf 1144009971319988270) (lf 221195) (lf 221195)) (node (lf 4362575901) (lf 17046683688) (lf 4362575901) (lf 4362575901)) (node (lf 680011) (lf 1062950677531951160) (lf 680011) (lf 680011)) (node (lf 8523735135) (lf 8707691947592964833302) (lf 8523735135) (lf 8523735135)))) (node (node (node (lf 4630618117) (lf 3424567) (lf 972885277557784644) (lf 4630618117)) (node (lf 31338833158153) (lf 94560953106448) (lf 31338833158153) (lf 31338833158153)) (node (lf 14430036103) (lf 8265060179407863906358) (lf 14430036103) (lf 14430036103)) (node (lf 1892547) (lf 8559955857719852957704) (lf 1892547) (lf 1892547))) (node (node (lf 42333143932939) (lf 3309923) (lf 42333143932939) (lf 42333143932939)) (node (lf 12282405043) (lf 7084360458003596869660) (lf 12282405043) (lf 12282405043)) (node (lf 130306960629957) (lf 1130480481410842632) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726091) (lf 5534689831825006821388) (lf 15906726091) (lf 15906726091))) (node (node (lf 117108525670533) (lf 963856087936163868) (lf 117108525670533) (lf 117108525670533)) (node (lf 135801968320663) (lf 9371954882630858309662) (lf 135801968320663) (lf 135801968320663)) (node (lf 1761367) (lf 738675560972320788) (lf 1761367) (lf 1761367)) (node (lf 134706483601589) (lf 7305739393590442262542) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1302559) (lf 963875879145463872) (lf 1302559) (lf 1302559)) (node (lf 16980091037) (lf 7822338316140471222316) (lf 16980091037) (lf 16980091037)) (node (lf 9224371956932425629850) (lf 138001997496390) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3219847) (lf 8560036937906308562980) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1006706695) (lf 3342661) (lf 8707836089169320017990) (lf 1006706695)) (node (lf 8633859947400709554314) (lf 1144009971319816208) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120437257) (lf 117660629778496) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564517) (lf 747672310303211528) (lf 7852564517) (lf 7852564517))) (node (node (lf 918828892453707914) (lf 3178869) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 93091568025198314593337364) (lf 8265096193911231774748) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 130856783528134) (lf 891797947497889800) (lf 130856783528134) (lf 130856783528134)) (node (lf 139104127639757) (lf 8560027917512914272268) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 84023517546408279781031942) (lf 10603749406) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4362543145) (lf 900818886352863272) (lf 4362543145) (lf 4362543145)) (node (lf 118211661586583) (lf 1062934734277804054) (lf 118211661586583) (lf 118211661586583)) (node (lf 13798700558169410289718) (lf 6789140490831622602772) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 15033680028) (lf 1144024269602144328) (lf 15033680028) (lf 15033680028)) (node (lf 12819292319) (lf 98967723868206) (lf 12819292319) (lf 12819292319)) (node (lf 14832804045) (lf 1130531064315183192) (lf 14832804045) (lf 14832804045)) (node (lf 3211535) (lf 7969885242734605287460) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13355835527) (lf 3490125) (lf 13355835527) (lf 13355835527)) (node (lf 103915460010125) (lf 1008923970718318608) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107668906181) (lf 9372081006510169096264) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047274567) (lf 8560172030501967134728) (lf 7047274567) (lf 7047274567))) (node (node (lf 10671480967) (lf 3473789) (lf 10671480967) (lf 10671480967)) (node (lf 6936804533563976614036) (lf 963857187447570462) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430150867) (lf 1130538755527983112) (lf 14430150867) (lf 14430150867)) (node (lf 13503584176538450182190) (lf 972854491232206860) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 5972877333) (lf 139648916504616) (lf 5972877333) (lf 5972877333)) (node (lf 1548459) (lf 13422362664) (lf 1548459) (lf 1548459)) (node (lf 12691792317210438565960) (lf 1130512369261789222) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2072827) (lf 8707908119275567382548) (lf 2072827) (lf 2072827))) (node (node (lf 88255274378863047984037892) (lf 14362001475) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 680003) (lf 116559910174766) (lf 680003) (lf 680003)) (node (lf 15101321375) (lf 1130538762238869612) (lf 15101321375) (lf 15101321375)) (node (lf 3473693) (lf 9003056033251550101540) (lf 3473693) (lf 3473693)))))))
set_option maxRecDepth 524288 in
private def p32230 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8828ffc695220147f6285852b08263f4a8fcd1f91f0e47f419881811f9147f634a91fb83e208ba8fcc69503e20cfc11751f7806200e401a8f651fa614ac200866723eb11fc21351f383923cba8f8c3fb03d21a341108431061614fc3ba45239fba1a340f48fe700ca3fc48f1886910c222ac47a881d0f9a088404c830b062e0624018803923523e1c7b28fd3036a0474865912702ea07342918564a3df21244359152a3db1aec7f651eba20247a60c18f86a3cf06347e451e5836a013c89351e387f61a242a08430a3c30a7487e51df853a08b28d7d1af103d477600980230ce2476e2948426a3b309ec1378396a3af039c00851d58026007c29691d385ee052a8e8c3f706d1473e455881ca39b472c4345167a2ce215a8e5c8ab11961aa28e3c27d238d47268e286af1fd6194c13e8fd3238f130c06e51c58c9e1aba2aac5550aa216fa46dc8db0df5470e35791c1a2a246fe89a88c2a37b0ccc7f841bb84f606ec8b751bb8c861d228dcc3f90cba1434209513b909221ac8a8456d880611dc89d456b8ad616b42b651b789fe15a28dac50f082546ce3388529227942662009098a2c3013c0da9160a3630c5c8c551af9092233435551ad888a11cc35786531fa5057e0af8181037e3f248d5c3f703b946a601b80331db5469e3448545086146960e6916aa34722ac3e843498d3a01e42214347868e0e141a451a1808e1dda8cfc6650d7144b60f3912ca33b1d24161874ca31707a48c5519b8096466603c80a0a32f07a4188823b0442450c35851959036464e47587e0a3231564221518f802e004c0b7518d802605c28c5c68100da0882184c48501490c16184837d0609462630084350ac942ce04290b2a30f181c38487a6a1870f948614177808e026c00e80dc82e705dc00f8172a30b0d648c0475b8cfa194439086a9118623d4473875aa30707bc028820aa3030d7c60c517f892613828bec11d02891d4639a8ae08e9b1d4431a874ca2f723fc416c8dd105902d627384df016a04128bcc67f0d5d45de47a917590c2454a8b9c24f052145c629185bea2df02b406c516d818e3c0a8b5c11d02e145a642488cca2cf23d44309150a2cb04740a55163815a04123bbc0ad01b91dce3b9863d0eed08c634f8230907f23cc41f5161815a036a8afc1a70342036a8aec5010e5d456e43188e191ee23828acc2e50289095e0f98257005d44fe032913ea2af0c4411051558042192a8a9c68d22a30fec217514f87f601c4218514d857e0e5a8a5c057028d452645c87cca28f04942a88508a28b17ec27048138132204c47b87cea28722e44615141a26a220a89fc3fb085e026443088f50f993556235845119c10b566d182d51aa923f647e888f91e6223a89ec401090244ee0268426a273192c3c187290b7d44de1fc8410a26b23d443041ff83ce07fa899c075013944be3c1912ea2630fe4329845d082144be39285bea25b0b5432a8041040144ae32984610d5d44a63a28794a24f04740a340e38c160f9c3d640df81be0054071512589de044a891c5df082a1322890c7810c061dac3d5511f833a0f340aa81c4a23b1d0439d864aa2371e041ed85fd0f561a5c1d985db0f2e1af488751198bfa445e3c0911587b61eb2889c7c9101144462f28796a21f1dfc3ca87970e4619ac32541498292005c0a6510d83de012c33982f50421029605280130145442e03a80a2a213015c21147bf80221efc3de47f591e61fd2883c3e50f5d44163338420a20719540ff510183e20cbc11747a987c21ea287fc557088543f60f88695045943ee3af861f0d5d435e0e490ef02ee05c41ee8297024604941cb84d509b60fd42df800b83c617740ee40018016000486b50f9858e0e5a87bc2bf068543be0e490ef020943d602b814aa1e7015c878c531029543be0128170a1db23d446150eba1062b6c0638ab0a1d304740ba47af8f021eba17dc40103de016401742e985d20bec1cb50e78cda12fc21448e58bbe16fa469c8f511a51f163e288e4a1cb1e9c871c79d18f9438633a80590849437e0e4816f004a041286ec8f71025436e3918774823f047c1cb40b9834e02e286cc299052a0e5a86bc6530d5e42a420950d591ae227a869c5d9218f124c2644805a18e2012868c7810f59433e38990c8a19b048c0b750cb823a05ba864c49309c9431e48088ac827704fc09d802ea18b177c29a50c38f02181c38987aca18307c435082308fb723ac3ed50bf882242c436848d191d6234285ec7230e9142ee2ec84c8a173176c1dc90b78efe1e5a85ac8f710b142ce350822ea1632344475885a912b240444a48998fd622ba414c8fb10511f263e48898a15f21744558814a15b20ec47987fca11b18bc84688568f531e043d450ab8d5e42a642c88f71189429e1a5838d055542960f981f5072d426e1e1909a8ff721343f5c8fb0ff51f2e3e587ea907323ec41c50a3880a101c2df454b89fa152a850c2bf04ab09541da8396a13f066c2ea81aea13b14242df509b85720c7284cc671084d425e40888b991ea205a3ddc7bb117218ba41ac8dd106920c64808830a12b0474017509389fe14da47cc8fb11f14246425908f92022012406c8b51019423647a88b8a1171f2c40050898336030c0d89087822642163fd88fb0fcd420e8418bc5018a2962841c0c3019229e2840c6c5072616fa83fc49909bd) (ReplayFast.packedGroup 6 0x3f247b283f7009e06d408e922106d20dac8ac832b05de0e5a91dcff11f763e1c18b818302f606047f38f651f9211e40da83f716d20dac0ee83df05ca0d2a91cc1b503b948de3498403246d48be0478fdd0d26100c91791011f9206347f3923788f24642918c10723de3cba917cf8703e2023c7ee86931ada35ac87e822f02f606047b28fc907ee0c8c1b582ef21b147be14d90fc8dff01948a9408f8e36023c7f590bf1fe2019437f8fbb24363e1c0f4868923de3b6c0838f2f22a621a4455881d2402087c913c30b050a437a90dc3fb062e469c90091cfa39e21a28f7d0bf1fe201948ba88f510ae47bc7f391e3031a21a47e488ab07ee20741b4830b240147be03283fb24623f241fb8369061647bc90046ffa17e3fc4344806521fa478414292271fda21a435d88ab11b21e7437f50bf8e3642fa8fcc4c3084942fe85f91f91fb9130626084bd0b7d47e687f8fe7243643fc90550bfa3f23eec85f8fe700c606347e483f7245e0da291ac6010b7d483e2ad8174a17f47e47dd8feb0d22483c7e490bf23a1483e8fc8fbb0302061c7c38f650ab6483c8b58edb0392041c797520fa3ee0fec031923324020c2c187920ea467206447b8859246306040c38f871eca047402781b523fa051a8f7d1ef103d48be34683fb06160ccc9008f87103e150c424886b086148b62888feea1ff100c348847921fd48ae9018fc8a4531a1437d5227a3c248667f687598d0a4542291c1b5009e036a208cfe90822148c38fd205244d148e38f852324323eec11c8fc91fba1c6c3ac513ba276207a911c29704e202cc12f47599fe2018c326861f0c3635b47f586570cb23fbc7e987590c7a44547f391e30a8221a445588ef0ebe0c2c8e85115880211fc294874f220a1d241dc91108eb31ae438c847f1fda3f9c3ce91e30a8221a487187588e3f148c90c8fbb04723f24326861b1ada1a4438d86b91fd61c6432b86591fde3f4c391847f08ea3f9c7ee871f21b61dc4301911506d14866291864d0d2a1ae490c8fc922023e1c91192279fa6196438d8feaa44711fc90e5219831a3f9c38d847924323faa909c0630622088440b88f50f9a484c04c520d8cba3fba8f8c4bb0b7d0cf63938396866f0cdc19e8396a3d7061c7b281c922d5148e38d8feb0cb23f4c9028feb0cb23f4c20086571fde19346b58fdd23d618f434a86911f76148c23f852923ea109c88287490e9e3d9402985e5077206f456a813318e147ae0328feb0cb23f4c32b8fef0c42186c8f58fe7241a1f4c424886b23c63fc439191f0a41b02640c68183031200c48d48fc91f0e3d940da82f722f947c6310861b0fa61f4442488ab10d6207421891f10a7e150c9068fbaa3d701948fb847f0a5202643e9884910d610c429f858c88233fa4526871b082122ee47b88bb0c5d46e60bd8f86a1c722ac47747c58f8a2172473c8f511cd104620890e3237247ac7dd9223047247447e452239fe21c643d48fed0f3a2a2a8f5c41121c63f9c349818d23d546e67f391b91f7608e490dcfc903063e1c19991d0a3731a4c0f891b9045d4816349847523db199c35c51b99fce0cc48f35177a3723fba871c4110d26100c6b684790886155c7f8871921c5459602b916488233f7403283fb1fd648647e4921b1f7607a434684110d1e1a447f68ff10d7602448e891771fce478c0c488631eca23dc1fb88bb06d618bc17b87211fdd45de7f5868f1fda1aec3488ff10c6218fc31e868d03d20fec185915310c621a447b88ab119e22ec42c881d0c5e088c39082851fde0bc47e984130a1648143a483610f0e0ad413086d285e31c847f78d6d08fe14a49028749220a0bc48884a838a620bdc3a744119fd6486c7dd868d08223f9c8e8871f80ca0c2c0c181891f0e3d9419983f71fe20dac8f1854105ee21a47f788ab0e4223bc3af4411a3a23fac90d8fbb00ca42fc20886651fe23fbc3908fbb0d1a07a41fd8a830c5e1c7c45d4a83a3da3faa3cbc7191fd910467f5921b1f7601948bb84108e3f23dc91244119fd61c647f686bb24363eec85f8ff10f3a1ae423f8fd30f5247dc34681e900ca0fec6b68411082612c42858edb15063e1c91288f711761c7c31792230e4248142c58fef06c205ac17887490f2e17a40f0522590c6454a911cfeb0e323fb435d8d6d0e3e18bc39092051fde0bc43a485db0f2d2a0e2a2817b1eca0fdc0da81e50b0a2a0a85fd1f700ca0fec6b68d6b06660c9c1968f8702f63d941fb836b05ee0bbc7f7839724423b6c85f86671fa612c42089177a2ee215a85fc6b90e3211fc7f68fd30f121aec25890bea443013c0da80af04de036238fc71f0c5e47b638c91eca43f06d40a3521b80ca0fec0f88695220208bc1168f8706620ca47f891a710c623dc42c921b243b060c7f3521b87f647dc0bd8f6523fa486c7e9866723e9486e6b68d6b082212742588edb009e06d40a681472142009407052199fba01941fd82391f7607c434a822d23c20a147f686bb0d0a10bc43488ab11b21bea90bc1e900c6455e3459156a42b0cc411750e3a30e438c7f65213a3ee482a908c53f061605d28fac40123e9483e0c38f871eca156c874520d8eea0cfc7c351eba3d63f22905c18d1fcd48263f588068ec309741cb475d8ec218943ae520788f22dfa902c71f0e423fbc332874ea40706047c351f580ae47d2900c1e90d1a)) (q (ReplayFast.packedGroup 6 0x3fbc7e9864d0c6a198c38c83f908c63fac7f68fe70d0e1aec3cb8ff10e421e7437c48c1886607a42088fe901461a4c6b687191fda1e5c34386bb1fe20884390881f0c5e212446048e9810648da46ac5210b7d1bf60c48f6489b7136c2df46838806020c2b1844288673eec2088fe901461a4c0438445233e3fbc04281f1045e0cc47f88721061608b41428403088614fc35c870d0cc63fb47f586830d761bec46a88eb11d21d7a208c43308223d9402480a3010e11148cc8432882310447f3818b1f911046051843300f21042219cfc90146395421986fca45f14c421346fd9caa3f247f4922f014510ce041920288233fa4043844501463f2491b925085e31e7437e40a3814601747ee83fb1fd20bc472a807500ee01cc7c38fbb1e5e07a434684110d1e1a447f68ff10516151418b84328823021c7f482f11caa3f742088fd308920c247f35267862e3fc28fbc3e903b90bc67ee80871fd2115c2268fe71fa647d47b2818705e23f22467c8f7119d10ce219822289cf124c2df44e389c616bc27351158cba144439c48bd837e05c2051cfdd010e111405191f7010e11141788fd3089a029472a47dd91ea1f72178cfe9010e111438c8fed0e363fac35d868507f635b420086670d7218f434a8691222a3eec7f88fef03d21e7417886570df318bc45e86f924cb23ac46a51b9a3723d92051cfdd010e111405191f79fce115c2248e551fa6013404f4433903e212443584328147021c22291f7014639528fbcfdd1f92021c7f4844d1fa647d48fb52618a5216328fac66723e949368fb8fc8a45707240b8520f80e2483a90dc607214547de0c38f64a3eb14ac8fa4841920221041bc46899f0e023e7e481811ca9021e7f4808f010e1a2403c8e5501063e1c0428fbb243a1a4c6b684790d721c6431a8fed0f2e3fc418b879d18761ea463e47978aae1dd43b78607065a1eb2344c0791caa020c9154087811e01747f48fdd07f647dc043807500ee01cc7c38fbb1e5e1a341848fe70a8610c443488ab103a07a41fb836906161e5c11140879fd2023c8fb86891f763f74043807b1e5e01741fb836906161a340f487970446207c424886b24351e5e1458796a48f0ed4183521b8eb21e5a043c6891f7639548fb8fdd00ba35b46b58f87010e060c0bd8fe71eca47547f792610126486c7f883f706d60da417282ef06160cb49008397248e206415a88f704c209c438c88cf2499498e0ac8430a4c339547c381831fce47dc0bd8f6523aa3fbc34480871fba3eec34681e907f601741fb836b06d20b94177830b24c210c4431886911ee22ac467881d04460a1415a82610e321c6c926cfed249a3faa930d1f707ee0da41b58fef1fba35b46b5854502ae3fc41968397248e0ad413880ff1fd61e4c3c48a3ca4bf002c0f1925d8bf6186292dc1e906160c9c1b08223050a0ad2926c6bb0cae1e24369524781fa0a5c0ee83b7072d48b6391876ea417199c332922d1fa51a2672a80811f0e1a2490e50e3a48e1d62344c0811f0e47dc7ee805d004205ec7b291d5241647447f783fb06160cc47f88689234e1c84871520b8d2a14fc2a28ff106621dcc861822aa3ef47dc7e480751f0e0c2492651f79f923f7472a91f72415484e0a3841501b547de7e4805d002648ac040807b1f763cbc8fb83fb030e3d94909810722ea3b6c47a91e510ae4962909c68d047207a48fb83fb0132484c3e787d11fe223dc455855b10b2207492c9201224e162c18581d702e5496690691fca4af186c8a85253861e48028dec0490139023e0478e551fd2494c8de525583e242ca928d2511f0d494e23e80a4a4a30284024817d1ec914f629685908a7314e42d2853ca49b06147f351bd9fba0fec0478e551fd249349288f8723fe3eec038868d014a12142418fe71fa6026c00b8031009246f47b284310a1e218c43488f71156216447784130c3e474418583330ebe3fc2928c0a5090a3f9c925c17f249546f629f8541237a05d2927c401084d49367e480a5090a3f9c0c5924b9eca4926024809aa41f48048ab830b241e3fc2923c0f123262192922c5b50b5e1592912c85911ee01c4912513b808e026a46dc68d00e244ea38fc0470139104624191ec811f3fa420888db0e3e023a311c6230c3648c61878220a3f3130c21451778802014c8fc43138c42187c30d8545234e0c4c871c86921c61d7a46dcfdd22ee3f9c0c688daa2ef45dc46dcfc901260194047861b0c3a0fdc1b4830b11b63b6c9188fbb2276480246dc3f706d60da415f830b00ca35b46b5923d1eca05ec7c3832f06563eec8ec9201056a207c14287191092236c7f651778126023c0c081871f0e3d9408e920d23ca3b6c08392311e5e3eec0e4917702e2156c7f8520d8a5614b49068fd287e70fcc921c2ef06d549062ad833302e548fe1998368a47b0fdc91081b503ba0dac1b483df24770bbc1728396a2af07a48ab475d8f3a1d728bbc063062245dc900522f830206347c392371fcd481e35d86d4a2ef207c424886b0dfd423635d908c864f0c9c19691d8a17f0c2c1b4408f8126022c0478fdd217e3fc49178fbb24763b6c8d481071e5e481c7c392371fce489c40c88f710b206340c48fc91eca0fdc902836b1fa60bdc8bb52278d1607a410f92270441481e0c192071fcd48ee917808f1fba42fc6b68d6b247648dc7f3818d0312) (ReplayFast.packedGroup 6 0x42cc116832306520a6c0bd90d903a63d941f881b703b908c6185831724aa3eea097c3131caa08c491b82310626395404384331f0e0cfc3948ff10cfa436c7b28035025e02622c7c1e90516087a097c0831ad635b486b8f2f07ee021c7f8867d21b63d9420187ad1f7604bc221858f0d3218548728fec825f07a40438473235a3f4c46288c307f2194c47b88f510b21ef440b8413043e04bc8eb50db8106021c874830b065e3eec0f48221103e212446686af235a48342c64729862610cc7c3808304623954043869d0666436c88090e91fde3eec7b286510d0200d435790a90e510cfe18984331f0e020c20180870fa61f4419f884911563eec466881d03d21a04110830b02ea005c35791ad0c9a19443298fef23b63f4a394c08321d23d94043869d0d06436c2398fef1fa6194437cc5110d130fe420944338626021c2198fbb0d021a247f891b1103e212446686af235a19443298fef24c23f4a344c4331f763954189817b1eca1a247e9847324cd1a260bd8f650d3a021c3408d6d1ad60fe432980390d5e231446188f711ea216440b91fd2316162c185815902aa185c30a87730eea2cdc39480e309a616fa219ce5504620c4c2018d6d1ad607c404286a1088642cc116847302f60cc419190d91fa63d947f88039036e1be41778148867f1f4c42488cd04620c4c201808703e202143508443216611cc1988fd31fe2194c33e86ac846339547e4823100ba018402f8f8723d63cba118c0871f9208c47f8867d06261a2419f86a1232e3eea19fc313010608c47f8843308063954221818708e63d947e9916b0072072437c920b1e5d08c672a833f00c6018402f8fbb1f0e3cbc14d8230867f0c4c34e84331caa021c0c381811eca3e1c0418683023a45ac239817503923f4c185833f1e5e0fe432980391f7646a40f4868124660882219c3130806395404387d322ae212402e806300c2017c4668fbb1f0e3cbc350829b088608c42198ff0a2af0c4c20180870fa61f4442488ab119a20748e0808322ea3fc433e9157235a3eec3508442a2eb021c34e8683235a19ec3408fed22ea3eea541c1e9044114e60f4868124610c4e72a80871fba0fec33f8065062614e429f843110d2218445588f5103a232c47787cd22f2187c32886531fde3f4c29491f923523cbc1fb8a831eca05ec7c3855b00f61eb47f892271f752a0e17b8a8306ca3fc4185875e8dff1b0491145399fba395403285391f0e47247dd92032482395403281730dfe21a445588cb24a646a48f946ff8dfe3952929c0871fd245e47f786531fa614a48fcc05323f14906043867f085f0fec185842f2401483e1dc8396a40749cc7ee51c99fba0c4c29c8f8703e2441e1978081220208a434d829b09c51eb619783688a7314e47f88fdd0a8a2e4a29ccfdd0626395403280870cfe0fec29c83330f5a1a5c86d8fef0ca2441c8bc5175853a08c23d6c31324820ccc3b9860b07ce35b43d645399fba0c4c72a8065010e19fc1fd86a51f0e45d47dd817b1eca14e42458a831fde19448bc88c311ea205c4309263231545d66b68d6b03e20cc434f877504561cac86c852187e20da2189ce5500ca021c7e483131f7614847c391750ab614fc7f8831111e145d672a806524e23f241898fbb0a423e1c72a8065010e19fc0c38f6524060074009807b1e5e45d48d490ed2391480e08e8065010e483c8b5881f0392212479788cd235245e490691e48a43395403280870cfe0fec929842f903e212421743139f92395403280870cfe0fec0f885210a7e10c44348861115623d446588ef0f9a480c7f88fe922f23fbc30f865306261d7c7e98f87061614a404082290536061c7978f65241747948d452039caa14847e4855b240514867e48e5500ca35b46b5808f1f0e020493788490fa6061c7b2811d22d646940ba83df03920cd479791a9009e47640da91e501b2149c290920aa3533b6c8d49275820e0262217c86b085d08c604081f1067e08c290cc29d243147e620080870cfe45e48e2864d23f23faa939ce5500ca49c63e9884924df21ac04390fb8cfe4542478c68103d2088440f8849119a23c487d51e9a42a47a2879d12b0d5e3f4c3288fef05ee43ca90ac1f1242949b607d802ea4d7150c21852698106110a84ec5d90886007c24985fb2139499e295858ca46f018c91b81f11f7549460f8833f216548de03180611f763e1c90ac32f2165482e05885bea383480c72a51698cfe4702883c8c311ea21842174a838e4619c45414fe98ca245e2460c69f24291e5e20a858a8df3021c33e84731fa60fe4222925910ba22ac46591ac8a73021c22c83fb0b1a142c295920d1fa600e42098471a15245e2219c67d235910463e991690d59028e3899106810f3fa40518693010e111437c8e5500f2467c90286b91fa6198c7f591bd1eca482c2088fe70a7202840238edb096215f464190d319351046219808708221be4051834d085615c42388875116a209412544339fd2021c22280a30d261be472a86b900f246f47b2920b233e48142198f87246e1e5a219cfe9010e111405186930df2395435c8079237a3d94905919f240a1e5c219806d1fd2021c22280a30d261be472a86b90cc63fac9028fd307f218d4326919f1fde01e446090ff24cd1e5e29c8b908df310cc0f484111fd2028c3498087088a35b48cf92050d72))) (q (q (ReplayFast.packedGroup 6 0x7c4024802f093645ac0e4822109c9227e00688a7242a3f24350840300ea110c2ac8fe7031623c23fdc7dd10ad021e7dd800d0ff611dc7e9847b1fce111444f8f65010e194c3408c7391de21768e5885c82bf11840af422183e20034453807523bd024634081e90122088244fc00d113e229a112c075044929be03b81f1053608b2464c5a709c9229e00688a71fce232400688a71fce3e1c03788c11fb9229e00688a700ee492c7c348a79f0e3eec5378fe702fe3d94006806d0e5201e492447e18b420de43f088a694df003403688c891e346f47b248ef808631ca476c1b511af0514466c02501b1232639488c188f602921a4c47b0806155c1a44861837e078a394c00d010e1a9439488611f0e01d4052809b009a121a44fc049111b01d404d45618cfe1584876917890c3021c7ee87291fce115433f83fb001a1a942a1817f030a10c47b28fc910d2012445580a50136232c243801f0d5219447f7853123a51ca6006872910b31114052481f8cda45da394c729010e3f7433f86a9010e45a47ee481783d219fc1fd9179118623d440b886124c60882400c3dd21411fee052800c8fdf20041bc87e1916a211a3e8c07701351d76166814a8e53003404386510ca63fbc8d98fd2825f01dc09746fd9092207a29cc23b0a71187e1f181e28ac307a41fd881710c2088490884308827124c2664231809a1204899422582ea005c04d415f808644ac8548c728123450c357408f8b6a15ba006c0871caa023c1228fc9001a019491b8fdc801b3954043808f048a3f246b58d6d047a3eec00680850d4208bc1f892151f0e05ec9218f64801b021c72a808f047a3eec0f882451f923f741fd867f08b2024429f843110ca23ac3f082311eca00347f3818301263e1c19780812196072411481bf1e5e0a1407a400d810e3954047823d1f7607c41228fc9044a3954043808f048a3f241188f651fba19fc1fd8459012214fc21888691156232c00691d51fde053632886a8801b08c47b28e55010e023c1228fc9047a3eec1fb814d1fe2024c7ee867f07f61164048853f0862219c46b87ef10ca23ac3f08869115623bc46584131e5e158414280f101ea003405481551db606d40af45619caa021c04782451f9208f47dd83f7029a3fc40f8822d04521a6c185875d1fd9104e0f8829b04520c2c3af861f0d5108c672a8087011e08f47dd81f1048a3f241188225a20e3e1a048c0871caa3f7422c808f047a3eec0f882451f92024419780810452486443288eb0fc2021c72a808f047a3eec04081f1048a3f24197822905363cbc14c82851ada35ac0b98175037e009400b812301ea43640838edb23b206e406c40919caa3e1c90e80871caa023c11e8fbb01223e1c1188f651fba116433f83fb048a3f248ea8fef0ca20fdc0a68ff1239a469a0a6c33106d102467c38e55243a3f741fd80871caa116404782451f9208f47dd812f1fe2469c43188f710b215141188f6503e21a946b68d6b0122024c92c83f714de122c02b814d044a08a41b182e521b108960438e55011e08f47dd8d6b1ada09147e482311eca3f741fd8459025e3fc48d3886311ee216404892590d4a15140498a6f0916015c0a6822f0d361004318842906460ca411283970826138a213c15101dd104e05981050c120cfe24984de845f07c4117822d064643620a6c2ef036e0532118c17b1ca904be0f888c0811f3954043812f088a119422c846d1fa63f747f38401011e017403180611f763e1c3509190811f3954043812f08ca3f4c200846d1fce11647ee84451ada35ac047852b00ae4424213864d0c6a18c43388fef067e14fc2ab85591fe23e1c33e82310e421d7c47688d711921aaa19fd09d0b11023e0478e55010e04bc2328fd3080211b47f384591fba111419f8559010648542218fbb0cf2104c40f8849119a49847f786510d55104e200808308861a647f681e90cf2088410f830b051647cc0b9433fa3723952047ce55010e04bc2328fd3080211b47f384591fba111419f852b00ae109c318808f1f0e1564934433fa49a3952199c8fb111904be72a8fe91f76018c0438fe91f761a043fd8403067e0ccc29f812f1fce39548598f650e523e1c2af85630ac2020c7f888f10616432c2098fd30dfa232446588d71156227c3e883f703923cbc8d491e5036a142c0f2860d0afd104e04383f90ca600e489588c5119623dc45588590fa207242098f2f0a16482a7f4c7fb067e04bc7f391e91ca931ce1fc865323691fee199853f025e3f9c72a80870d4a3f7424683fb0cfe019421888691156232c7f481891fde3d948bc912b0c9a3f4c2008057245d1bf602b80871ada35ac35791c50c9a19447f58fef0a6210a487391f0866704bc7f38e55010e0cfc3fd83331fe219f437e811d18e6020c90a90e91f760c2c0f480630442207c42488cd21e531ce04383331fe204bc7f386a51fba12342a08c728dfb395409786fd1fcd0cce3fd833f1caa35b46b5833321663d9408e90e902e60074009805d010601ec0e58fdd1e5e49c48d481b522b2476406c50b3825e3f9c0c48e548ff71ca47c347bd8ff60faa394c12f1fce060c72a443387f649aa19fc12f1fce479c72a4317a25e16fc0928508862714bc8b8412f9caa021c6b68d6b062604bc29f85530aae15647f88f8700c206047e4823111e23eec0f880850d42) (ReplayFast.packedGroup 6 0x53227cc5db0f210536222800d09f204248d991a702fe46d4797854310ce44d486a88c30afe142c8d28f69028e43d40da82f7029a3b928daced922e23d8a8d3cf85234e3cbc32791cca36718440064f699ed2471c76044f9888a003427c8f2f10ca221c88051a79d9a471c7c644f98ae211140068f850c2205fc7b184f91db245c60da921289f3003405484f921ae29fa27cc06902ae03bc3ee888309f1435e47a925c9f9b1f5c0528571090e01347e68fcb013601d48cb4fcd814a1f5c2b88487009a026c03a801d2242111400690d71f8e3cbc4329135110e230c8b881091daa471c7e691a58c9e1aa28b8c445001a440630884f8a1af111411d91711da701a445c91350a723cbc7c247d7814a1114006847b00f211dc3eb8f271f7e3ef489d8ed3021218447db8ed321ae44023ebc0a508ee01e4222800d0fae3ccc79586810ca644ec757915990ba42223ebc1e9014a11dc03c847b001a01a43eb8ff31faa0fe489d8edd021202a4844803f117a215c7c487dd084e1ee23ebc0a500f2111400691590fae492403c913b00d207a48d28f8b1ece469c76f51a58d0231cc8cac65310b931ce42a91948faf01e49248079227601a40f487d70d02194c8d2810918e54696329913b117a31ce6398ec08faf1f5c76f48bd87f202a4844803f117a215a8acc0a508ee01e423d8445001a3f5c8ac807922763b5c084807922763b5c054868100d2026c00b817102ea06fc18580ef0fba464c461881b04460a2c7ed87170d52193c7ec47d7894e00fc054810907f2469445e850b0a1e1f5c7b380cd009206a489351a587f2042405484a7117a46928d6c8c50d51469e02180a9094e469a8d4c8450ff1469e1fc811b0a1e1ee48d2c857081d456692491591f0522f63ee87b901de046445e5197830a3e2a8cad0891d8146460c58f12a30f002c30c81e2a30b12047e8517784fa037a8bac8c3226a3cba8b8c8c3088a1aca8b3c5d9098d457676c8ed31dae3cbc3299135118645e286dc0a9007e436a8accf6102fe3f528abc6510d5d422601f9088a2a7197434451479506473c21851438a56493a8a0c60907be074a896c37b0695004600880f089ef13dc078512b8cce1092894c70d09c54486340868d1fc1222615f83008fc71a4435c44f789ee1f8c444511b809a466284ec30f2139444605880daa2131a449165107858a04a286dd0db211100468c9801098d7143c635510580ee3f72881cecd1f163e147c1867f00d600fc8b39088a20300fc84484f321e7221c42d46b38d66186c358481983d20c3c29c823b0122206431087bea1df19b420950ed8a624262873c60b03a543962fe8618a14f0f7485350e1894e44da86fd257226d436e3dc88568ff71fec07750d79da6129c7db50c1a166194c02188c5216a1a22850d0a11e5d42ce32986aca1571a6422150a1a28213e284ecf2f2137473c7dd5089894e44c27f3cfe71e5d420633684249fe3062c7b34fef8e5e192a7f6c5ad0b6a13827f5c4a7007e194c85591309fd303c48ca821e9fcf21ac37e821e9fbb0a747e9c69b045923d62d188f4920317ec8bf48fb8d42110a47bc693088523d62d384e0862f428c18b48f38d02465a477c3a9211123b602788ec91d701ec86f48dd80f643ba45fc785210122d6039809a8c4701b431148b387f6469a455c3e9230922a60f39102914b1dfc89448a3a23644620d7c19b035d07060ce81c0838f06740e3478f8ef61e3a101c1e7040508060f382008363066c0d841b3833606ca0d5c19b035506b60cd81ac881b0fe4206440f87f2103a450c34f213507160ce81c4838706740e1422383d2088a218c3fb0861087e0f4821e843b07a410e485588c223ba407c855101d200e42a88028fdb21543f6487f916a22ca43ac8b510fd212645a88748f8f21243e347e390921f8a3e9c8490fa51f0e45587c290d322ac43440ab91ba02aa43ec8dd10f921ce46e88729047237441147e991ba1fa2438c8f310e120ee479883a908723ec42147c191f61f0243cc8fb10f121164808844907b240441e488791d6221a3ecc8f70fb11ee647a87b88c5f22fc31745a191521682423c8a50b41211645085a09087228c2d04379908e0de23eac84506f11f06421837881571f5405540118f8200423dcc7b900211f0e3e180108f8f1f1c008475980d61d627e4c07522753eee03892009f0f1e0c8ae4407880e451a7b2c781230d3cbe03891529db71dfc8884e55848244b26b6c401221135ae200910482530694094472f8f061cba12fc1f304bd1e9e3c087a68f571e043d5422d83e208b2115c1f1045506f60d081bc842707bc109421183de0842106c1ef0419083e0f7820e845307c411444238802108a214c40108511b163c286c48f2b1dfc3ca47938efe1e4a3c8c77f0f21110e2018442859707d41654509880e1422105c1ef0415074e0d181d28f331dfc3cc442588021092210c4010841028e30380a28d071a7434148f1810247fa37fc1f30dfd229e03e91ee913f0f8489040e38f02038a394c0852181088620090e0810f01ac0388f26801b08840438fdd0e5201c47dd800d114e01d40358f2f0136005414d81f1045205ac082463f805e18fc1164221810e3f74394806b1e5e003445380750392026c00b8170810f00344538087242a3f2444f847b1fce062c7b28075086a1a848d28403023a)) (q (ReplayFast.packedGroup 6 0x34b685a908920dd31ce86e88c50d5d29fe039913a91ab011c7f58f0e8fbf129c524461da0de414430e86530d021abc46290b5211244ec787475d808a1a24100850b0eb9187611b90010a4f012c04d44d18d0208f410f44cb8996169c26844718ca611c484442a7854e3f4a043c52711a9002605280870012187479680770fbe3c5c23d8f31013601240bf8f12917b142c442c2cd02911f7e23d92151e5201dc3ef8f309107194c8ac443380de10ca3efd24923211f760c58ec08013021c00480a508fa01dc8f084e28d831b0405747db807e129c27a8885110642d489a90de8013002430ec42b010e01dc7ee84e28a870afc17f42f18d3e08b2004c0a5001211ec2b88d2f0a86021c222800d00ee44ec76c8109117903d62d685b509c903ce85486b28013021c03b80a500120fdc04d804d090e485492a83291dca497a004c08700ee0034004810901e644ec76e40f3801a002408480f3010e0034084807722763b340c28ed481e7021c03b9249014a11147e48f551db23b7c760867b1e6e03be8ca88548013021c17880ef00ce002453f8fde801303bc033800905e2021c03b8fdd014a111400680f31f223e2c7c7869f1e5608b2077c087014a003407785431a5e34b47ef40ef81ea3e1404380771fba138c04380771fba0294222800d0d423cdc116913b0fa20124639885710b61f743ed888701de3cac77142f1810e01dc7ee80a5088a00341788f350012019c07984e31f163e3c3508f37045a0a1430e84f5094e44ec76640f3810e01dc0528445001a3f244468017009a01240b88487037e1a84116828501e61f7c85a8f8285e301dc22285431a5e3f7c7b386530cfa1a8411686a9050a230c46982f09e6b03d404380771fba138c79a8f85a32e3f2a79ac0870fa2012403b913b0d4208b40528477088a003433e8f37232a3cd207ac08700ee0294222800d111a013424386a1045a03d42a18d2d1a5d03d603b888d002e05c40df828501ea1f7c85a8049009a3f247c1cf351fe23f2a79acc731e693da62d985bd09c13d9e7ee8ff68a6314c42144f638cfe3d8632991c29eab01dc7ee913b1dc53cde04380770d42029423b8445001a08b479a810922763b5a79ac0771fba3f6c795c2850c3a4402772c60903a5187633d8883110e234c463861c9da71b0c057c0af04bd187637d861d0d5134be6978fe1090a3f7a697c47b08fa3fca696c077088a11ec89d88bd1db929fe7fc92511f1122f68448867894e15fa3fdc60d03c11f5e13e871c8f8f1294898457fa1e613d22a1c54308f646122a1cfdf08ee3f52043c543010d03be08480ee8a87029423e84f38e32138a0a6c3f71da904662ec861881cf124c2634087814a111400687d7029a039c6968d2f1e4e3ccc7988f2d224212040438f2b0ca648948448eaf1f921aa478b88c3117244d429c88b31e523cdc1fb836924b60daa076c3e1072d039e0a687d7014a11140068ed3090e150c1fd806b023207a48908f2f01da218c4358109216a1bf42798fd71dbe011c7e4913b1f16007400f857f1ff609f406c81b51ece010c08d87bf01ce088c185830f23a23f2a2bfc4a50cb2103489b850b0086487c7b344f380d604647979135118621ac37e886524ca44848d284f31f92219c3e383f70afe3f6413e82b50e2e0a143548fdb0c3a48a2279c06b02323cbc89a88c3021244842bf8ed682333efc7db867f0ca647348a840ed8a8601ac22291211e5e21944359193110e1bf407681191fae3e2c27980f502aa088a279c28b1ffa1c5c7fd84a509e903be054803f094e03bc06684f3037e06a436bc60d03bd0466222854301da3cbc89a88c310d61bf4432919310c642d4890806b234a219c3e383f70dae046407a828b0afe29fa08cc1bf0ff607747c18119036a010c7aa46d7888a440c3fd86d68f8f3f142bfc6530d5103b67979135118621ac37e88652326218c89081e900d60fec03a8fc90afe03b48d286d781de03d4054828b1dc21c5c7714543888a3f847dc8fd10d0201a42a186531f8e0fdc3e381091db244ec35488c5118642fc46790b51172088c14282b504c209f436b47c7888a3ee47f086811fa2150c7e383f7117a3e143fd87c68daf3f8c25286d722621e240218fe523aa3d8a3e3c65300d21a043e38ed90d52231446190b50fba03d4077828500060ad4898827d094a3f8a3fdc15715011f1e03487c702a21fea45ecfd11f7201a40f48fe100ea3f2445e8ed89da7111402684811f7a3fcc7ef912100d23cbc43291350136464c461801d234a3fd48e38edd021202a4078828b0e2e3fda53fcfd90e2e3f6a08ccf831f1a44c413e849d02ed03b685a806903d206fc0b8817322d60464185822301da1efc53f8ed700863b0253fd08900763d82433c0690a8614e47c147fb87f201a40f490da8f8f02a43fd90888a87194c11d86af118a230c85a8ed3211201d489d915c829b1f5c05284450ae2121c026814d1e4e3ccc7969121010e223478b8543086244d446191a50f8e3cd20a6c7d7029a3efc7dc806b1f720294222867f22a244d446191a51f821f1e38b84e2829b02943eb8571090e013400691211f9a05347f0809b003a007c03a8f8b0a861f1c0848edf02fe45c47b347c78ae223d4308925d14fd15fe03a913b1dbe02a407781bf02e245ac08c8f6700761f1a0a6c04d014a026c00e801f00ea) (ReplayFast.packedGroup 6 0x9560778ea908a60bbc83140a787ee029c7b39016814f03bc754906f1002029c13b9001006e023483d8dff1bf6218c7a980ad1eaa3ecc0e4807b06d20dac082832b064a09520ddc69308ea467a053c0a70376103c1f990631f723cd483982e5202d103e0778ea9006200dc107900085cb41ec0778ea9011a37fc6fd88631ea60ad414f8297072e06247c082e511d906ee400808d0d6e2dfa053c0ef1d52103c7c69001006e06ec053901683770fcc831808d20f603bc75488631ea606ec7db8f8090c71a1c031810b051602648a4821e881f00c40278f8107e63edc83143f3811a41ec0778ea900ca1a1489f9151021621ac15a8f530dfa0a14453821f202d023683d80ef1d520234798907910020fcc7878051200208d411f8f8287e73cc483c8031002603bc75483f3202e08d411c90012062016402a90511f023edc831906f094e3cbc43190b507ee103c1b5851105ea41f27dcc69308f21ae27dbc0ef1d5205ec0c48fb311d241ca1f9c0ef1d52229c87e8f53050a017c054810721c6418c117c69501de3aa46ff8dfb1f6e3ecc0c0817b20623e041f9822e9f6f03bc75488f111d240c47c8c18d20e53cc600980ef1d5208f41228243202e40c4800805900aa01448288f811e1e1194798906300ca3e447d9832f04520a1414d8f530152041c8714f9181de05ec7544f3181de3aa41229031047a405c90a86f982f63eca213c6f920f9023683d8f311e1e109c046480181de3aa417783f187e2418a213c0ef012e3aa2177c0ef1d52481482880cb88be41ba046c0ef1d5200cc6ff8dfb011a024c065907907da40040f38235047e405c8188695114e23c47a98fb3015205ec0c18f8120e647d41fb905106d60fe4177822f010a418c3ac886310ca1efc8c9842687db03bc7548dff1bf619a4108820f076a3e3c7d98801202e08e4818826d07d92006040880087db3e3c7d98dff1bf60b8c1cb83ed06560da27c7c0ef1d5206040bd903105e63e02065c0ef1d52024c0198dff1bf608f41228243202e40c48008f8f003e0214040807d20c63ecc7a9817b01521d647c0886305e61f64105814504c206a40654f8f9f1a08bc3188211041e0b8c13690d9072e0ca41144f8d84ea0bb41054f8b88ea10927c4c6a104593e1613683969e6303bc7548f312002090c11a823f20f23e0e80b90311ecf23c47d98f5581de3aa46ff8dfb02f648f47c044f781de3aa41f8c45320dd029e0778ea9114e3d4c02f8f3507e23c5c0dc828501b2037c053849d20de042c27b8f378c1a079279ac6951bfe37ec11788a7010a138a798c0ef1d523cdc8188f31202e08f479a4f3781de3aa41228f35a0f209dc6394f319bfe37ec13fc27f04ee083c8c186310c660b8c11790d9003a08ac12f8329072d3cb60bd8f8084ff0bb413f4edf911e211a76cc04b014131ce334820e91ab13fc91a48678bbe104a42cd1750d5909fe13f820a90ab46fc21848018d2a19a48fd822d0422200410748198cea0842077c8591032405c46a910501de138a219c675041d03be40c9017220a41ec03b84331f0221547878047013e11dc23d847d20a241cc83c867b01dd21562198f8111aa3d4c8378109014a11dc23d847d20a241cc83c886710a9206676c907310b210cc7c0881920f231cc03a8edf20a2010c28780a508fa41bc8318f2f10c642d4344840f0c9a198425390011e1e012c795c277041d31ce7d984331f023b640bf907290333b6483984331f02206411b9001009622340bf8fb290331a0476c907310b223547a9806908663e04639900100963cac818815f20a219d410782771e1e02a401d888d1f66046c40c4f2b91aa3d4c2198f8110b23b64639900100961a0483980691bfe37ec886907d0ca2057c0489051061619d4107821104ea09b4171839707da0da2639c68100d2010432a8c731caa22a481882610d5e230c45c821f050a3c5e1fb82b498e71a046394ed990b210cc7c080a5090211ec242905120c641bc83c80431e5e218c85a90dd2262422424e8f0f1db205da789c20120013b661308277200208dc4544d2f8096082a29cc601219110ce29c906300f210cc839847b237918768fa90508a7301243e89017014a10cc839848120a2121483c906f11aa3d4c035867f088a454443190b521123c3c43586fd0092492403a8fb30a7240c430e8237200209dc179820a8c3b01ac7b14433809210cc4468fb2886701243e890170866418c03c809d088a11dc23e861d20f110ce02487d1202e23547a980670d1a34bc1fb80a5088a10cc43588690dfa232c85f88d51ea62a0c111828b20f61c6483c823720021aa4886865120f934be0c2903094df11f404f48d580e6235476c905091ab01cc04d8a6f202e029422288d50062012c02490011f02198411b9079090a11f483990630a1e34b6912868894df34bc81880a5088a01cc4538a6f053641e433c86a1045229fc831832f1e1e3ecc03791511a5a218a697c8d51a5e4004766c0730a4d34be120823320f2229c80b48d580e634bc46a9051009a120404f48d59a5e22d4052844508f61214831907920de19fc46a4d2f80e641cc7668f811a5e41e445390171dbe4144021850f116a012c8008661014a111423e8689244a418a76fc04d0906027a697cd2f20e63b347c0815f20a201cc76cc04d01353b3603992489a5f19e43408a6f202d)))) (q (q (q (ReplayFast.packedGroup 6 0x32e18980cb20a10c4e696808d202e03bc7548f5300be37e46fe805707da1044189907323ea41e426c9001006e0a2420782f981de0be475442898caa00dc340805f0f9e1f3486e88b9115208042688a8305720e8c14382891082209c13444d9811a405c696805708220c4c839852b01de3aa47a986751e6a3d54927849d20c611148378f2f0216219444384f4882334b4046901701de3aa411a8239047a4004818880120f10c4e6968f5301de3aa4208907920de042c30e8312882303bc7548f5308da0be4189c31307da3c3c696805701de3aa47a9805f0132060c0c680371f6640c47b090008627023480b80ef1d523d4c02f87cd234622e4465831320f21a04236841115063f5c7ec903086271f3489a83ed1e1e34b402b808d202e000c6ff8dfb0cce41bc30e8f2f20c611d47c5924f097a13641894411a346232c046901701de3aa4340846d0d5d0fb66968057011a405c7a980ef1d520fb483c823d0d0214bc876907d0ca22214839846d08220182442c3ed20f234b402b852f21da41f4328808d202e03bc754823d1ea6041c054803300be14ac92784230cea127480088850f9e103a442c0ef1d5200cc3ec90dd019a08040d488848a5f023480b80ef1d520fb483c86811ea608f422280610f9a22e402f8a832346232c7ec852f20613f6604690170d0203bc754823d1a5a015c1878fb30d5e047432a8651200241f417e90f08a5f023480b80ef1d523d4c1f690790d0208f403091a311963f621f6cf5301de3aa408380331a5a015c046901723ea41cc29790630d1a115c89f823507d914be3338d2d00ae3e2c2498d2d0cce015c23a924f0a5e3e2c05d84cc9a5b03bc7548f811a5a1a127edc051041d34b67c080ef1d523d4c17c8fd520f2023480b868101de3aa411e80351ea6017c69680992346232c85990511fb31ab47ebc64d0caa1944800907d00b23eda7c8c6751f21103e20780989fab1c640014fd180aa20023aec6610eb93f3639382ca9f93181c3d54fc78026083a213c64d0cea19cc21390509f8b015433982fd04213ef644b85469f1b014c2114f5588e6450a79ac67500b210a21f6c3ed20010ca632a8f548647097c1cb408d80061a6c0778ea91bfe37ec14e808d045a08ac00e80130e3241e412282432062400419483231f1a0e5c13686b18d86097a046c003011a0fce38c907884ff181c319408d9ea603bc754808d081e03bc754805f00c23c3c13f9001006e0fca13fc003053a1a6c0778ea91bfe37ec028822d04fe020481881811f6502360778ea91ea6017c046463387c21eaa0e5c6430c661d3a046c0ef1d521f3489a8003053a1a6c116808520c6116487d40618066017c93a400380c2468c4658f3520f6000c83c867b011a1ac2030c0611f663cd40e58f0f20f6000c83c867b011a03bc7548fbd00ba018c02f8065202e3d4c831906f1fd641447e3907303923f127e3c55908e623ea7e2c0ef1d5206240c68f8120620cbc8654fbd9e6a03bc75481cb1e1e00cc0468099021a41ba030c0ef1d52018480081811f1e40c41fb836a9f6f0bd41084f9180b2493a030c00320f241ec0468f350caa03bc75481cb1e1e01848378f83806619ec0868f558822026279ac00320f234b6077840f1d51154e2a9854d0b7d072e001907901de3aa40e5840f88d641ba0e5c00320f2072c800865520f619ec0468d2d0822103a696c0ef1d520174030806300be3ecc80b8f5303920a6c8b1440f881e02340778ea90132000c83c81cb200219542078d2d20c641ec33d808d01de3aa4837810b0d5a3d4c46288c300fe437445c88a90402098416688ed1f0205ec0c382e71f6640c48b192151ea9072e207808d01de3aa40e58f5300be3cd41f9c09905f3042c83742e781de3aa40bd83f2839701446969063080607bc03f80ad005e072c7c080ef1d5237fc6fd82770eee45bc2f384db024a1be20e5cdff1bf609dc0da922111da0be41738f8f072e3ecc1f781cb03b93cd602891a311963cd27b3c28b09a1103e0778ea9006e00e480090510cea09dc2074f61836a047417981449a5b03bc754806520f6000c83c867b011a34b40298f6120a13d5614284d1202d3cd683d800320f219ec0468277041e19343574f318a5635b2696c0ef1d52019483d800320f20234523864d0caa3cac8004a478cf6470a435c05721d918760778ea908d2117c30e907289b7135426d481b836a45ba065c0ef01963aa2400c6690dfb0bcc1084685830e40c2172c66121c1000e83782e520a203bc75480031e1e0234192c10d094e132c52442e59002000c787808d20f603bc754906f021a291c23a906304ab1a14019810d227d08be24a86c481e30afc1a240a78cba14446964003a0de03bc75480a72062000c80b88a71ea6042c12a8f9101de3aa44538f5300be023483d80f120a200e404c87cd226a1d648318085045d03c60778ea923ea061c7c04003a062023483d80ef1d52018c34382e51ea6042c145821f1036464c078800310c6117c234818720a241cc8fa8f8085cb41ec34380ef1d5240c404680ad04aa0b94192906308f23e421f9c1c91f650c9683d868701de3aa4031808d22a242744358fb30dfa072403d821f05df0a1408242e5815a03bc754806320620b940e482ef00f6041483182851fcd0bbe0778ea911d23e42172c21520623ecc1a3830f16d1) (ReplayFast.packedGroup 6 0x1a0419451538bee071a8a3cd89047a37aa8a1c1a7034601cc08251298d3a110a892c64f047a1ab2890c5bd0b663e2426f51038b7a16cc052847b09bd440654290f595161ed45354f89810a3e22879c82d10a134de8418a2a9a03340469b81070212338a69bccbd0216345a680ccc11a02043469b50f1834243b60d181dca1c701e4270425588a60952536c40309bd23f609a88fc94ab06940d38401009a00ba512ca6d144a032452a50df83de012c017421380aa084a6d5d0df08ca11ac6d550df99c6117466c50dba1ba23143554a5181922942321c6430de543560d281a30ab205c2637c79d18dd18ee31d86f2a197143c5c250bf986242563d98c329a1f425425684a51a1d425668b84b11b5541f60ab81c2914b17841dc88a4a0f70bd41065079819206c2839c6db0dc6192a837c435020644a2831c83f109d41462e484d882c7058c0b4802ea06315ac2b784ff0b210bf627f85830a69084e17e8212a02f100420284c6a0031b8436c864a9ffb1cf43a1864a9ff3024c08b4ff78c7a18c43a748b78b923fc23f6c7ed116d3fd6338886b249e15a606a81bc84d716d42d7856884cf09ac1b782669fe70394274408f8c02023c2744ff18752030c0d84fe7a0823a5422690549fcb111c22f8e6891fb173439a878f11fa3f7a7f1c55309c13f861df87949fbf13f42b9851690cb17a44324fd9a33a0bfa7ebc39d11513f0672c8ffb047a3f027eac07f0add084e3398212893f167c24f85149f6701fc2214f8f8dce131a7c5c70b07c93e061f0877487cb0f948684f618bb642da7a9c69f04553cb639a82de9e270ecc85b4f0f80fa08a2754c68311f60d0a6ffc66f041d37f630391169bf302041144d2d8cde083263fc77d0ef631fa41bc80d106d06ce417908b0365236e4188290917b0834339866f0f3122a61278268910b1b3c2e8878e90cb0efc85b4839905220e4134837705bd1b7637286dd0c951d761de875c90b30afc18148178b5e1332400c49f0a251f86336924e8ebb176c2b046f98d3608aa094c2c50a0604a2361c80311251a1627f85668cbb1ec463b4623887a192a30ec2170635158637490b68a5f0bdc3a644f7a25e1d3a26cc131035d134628f85be885f0ae442043f387e612d2213c137036510461f6818e87e721f43ff43f18ce608321f6c7eb0fe50c9602a820a862719a410642f9841a082c318801304590b9e06380eb038e4494154c7e91015095e33481d18096083a092c07b212903be3a78749057e483a065c4fd0fc102363588396806b195401b87cf0f9a437445c88a9040213441d1824f0d02018c26880cb1505000e046800309ba00d2065c2b907960a4441a87d4806b418c001803507e5029e2fe87aa806b00d480086550006023415390170d1a029c0658858814f023400184dd09ee418a01ac08d000603bc754803509ba0fc201ac003011a00d426e9062806b0be4001808d054e405c0778ea91bfe37ec1f690790cd20c4c7c08035082204941548fb3064a0b8c17a82ed20fa029c10782e7081e41442008257072e0744195816e85cf03bc754868d00c6032c0468857117244d47dd8431061614fc1738178814f03bc754803500b2029c828432587da41e4334821100b201447879051019603bc754832520dd0aa60778ea906263cb2092c41101de3aa41898f8107da41e433480030d1e023417c81ef1bfe37ec00b821105c60bd417686f9005a0094092872f0c961b0c1cb82a903a20412208c0ef1d520c4c3428f80881f14448a9431387da41e400182f9011a0a9c80b805510020c4c08e868d01de3aa403180cb011a072491590cb0a7e0c2c8a342e9802a02cc174821087db000c04682a7202e1a340778ea900c6032c1f68f8f1f66103c7dd821f06160a14475440f8006023415388db202d0fb604683ed1f66103c7c082e71f66000c04682a7202e1a340778ea900c6032c2088211085e463a208c0ef1d5200d49128426881f0be40778ea900060234153901700c6032c02a811d042219342b043ed81de3aa4001808d054e405c03180cb02f63e0402a83ec85f303bc7548003011a0a9c80b80630196004c03f807b20c63ecc17c907908b23e3c1f6c2110c9a205a189c003011a0a9c80b8fb30196427481842f9811a01ec7d980130cd23e3c10840cb811a000c15380cb202d0a9e03e82a68197000c0778ea9047a0fca046c0ef1d52023480b8d2d019608d420880552001032e1f680cb01de3aa47a9805f0626414401c82f901321f3445c808d202e103c541830b09b241e4329852f07ee0d92297c3ed019603bc7548f5300be0c4c828803905f202643e790dd1a5a0b341798f1289b3023480b80ef1d523d4c02f80cb0626414401c82f901321f3445c840f15060c2c1f687cf21ba34b47e8900106ce19841668200881f023480b86811faa41e21f6d03107da032c0778ea91ea6017c189905100720be404c87cf0fb234b40d481b51e1e02a406684a720dd0fb606580ef1d523d4c02f831320a200e417c80990f9e437485a8d2d07da015480086610d1222f410043ed819603bc7548f5300be0c4c828803905f202643e790dd216a34b41f681811f660474893875d0a16400434482fd0cba41f21f6c0cb01de3aa47a9805f0626414401c82f901321f3445c87cf216a34b40469017029245f42858fb30c461a2217cc2f91ea5)) (q (ReplayFast.packedGroup 6 0x46c45308cc919be020c86a8ce90c3218446594179806a1c5c17288bf19da1acc46191350b6616f410e817919bd087601a871719ea22fc67682e5043d01b617288bf19da1acc4619135006a1c5c67a806d199e087466f821f948e1d6402e83931981087601a87170b7a16cc0bcc08507261392036c2e5117e33b435988c3117200d438b8cf514c2337c20187cf043e22fc67680350e2e33d433d82e5034a069c0d1806d00d23324660856302f20c2c177821c94c301c45234a558ca6195466c8a538652332a10fc8bf19da19ec17281a70346087c142828b020a33023e7c67b0d5a230c45c801300ba291c66f87cf00fe333c2c78cc0944b00c402b8201139b0b6c66248bf8e3600d242fc07309c1204e01191548fbf16cc1c490d08f7f04d40998a228d1704c40d5461b8b660e243d5428180a20a022bfc05503310ca602c819885cb00d419482e50e36186c187857e8c371efc6768ccf0476334a2bfc5bd0afe066400985b30c3515fe17283290afe334c345871b19d915fe172857f0e361f7a2bfc3290e3615fa3e9c8131996333c1198cd28f8b1f1488a47bf8f7e1f4a409c813047e08e46b148139af208d46b347df9b36090c6b3457f848a15fa3e9cd9b047a35e23dfc24504723612345c241048a332a2bfcced047e35c21c9c1a703460e4a140c66f0502083a194c32900ea06940d085b30b56068c0b880a503be161430c432985ca15fc0248329034216cc2d581a3014a077c24286188aff1c6c172857f00961a2c3df8d9b1ae208cc6c247bf8f7e090411d8d628f7f359c11b8d788d17441434587bf1aae350c0bf91031b2d1efe882804b048234fc881818b1add1a2e6ae8d4f02fa366a2bfc2e506530ca46cd82891ae208cc3e88d8486530b941448329048208dc3e88d788653359c11d87d11ac50a26025819883ff01cc871419984f237fa01ac0351ba5056e024814680c319cc7db403794a6032453040358b7a16cc2bf84e103fe00d46908053006e11dc8cc4037806a34840ff8053080215fc69d815b1aea32ec0cc8cf1006e042c02f87bf0d161f3c6c480610132218c14483291be51f3e0d281a703e2021401747bf8afe3da2345c57f02b635d42de85b3046a3624042861a83ff16ac2de84c71b6a15fc69d815b1aea00d469085b30862457c1308013008e33c4085845f00be07fc11a8d890c373f7427241ff8cc2011440981fe8aff15fc0ad8d750c3601cc678807d1b1208d46e2861b00e633c4229807b1abe06840d1909d2356367a30dc5bd0b66069c0d181050542137a2bfc0351a4210c40d381a300fe0abc08244318b7a06842d581a701be036402984c682b700d469080510342069c13b80d882370394270406199e211ac22f846922fa37ac6da8de31abe47d40bd8d50806b018469d803502b60c3c6c44035806a046c67885bd0b5602ec266844508be08846da415b823633c40ad82391b3e0b961fb90f082b700d408d8cf1021a018469d85bd0b5602ec26681a5034e056c17d87df1b69056e019806301321f3489a88b90f9e07a42de85ab017613340d081a300fe01ec6e28d5f07f61a347dd843102ba056c57e8a8f017e1efa01ac11b19e200cc0868061197606646ba82e51bd611ac12186550afe36240318f83006a02622bfc061061e34ea1c9c29b02090c3e14d807d1fba4482172c0611a760b944538d8885cb35d41728db50afe0e4c05d83810506046c6788235061d15fe3338401023633c42de85ab017613342d9838f0b7211142298469150610946b58dc51bc622fc00980190d2643fc2948fee861f046c6788063006604342de85ab017613340d080990f9a44d451284751e5e3712172c11b19e200cc08680611a76117c172885f114e1f4c6c48063046a026208dc0611a7616f42d580bb099a16cc039914305420a6c6f98d8909be100c08d8db5094e0c3c6ba861b1bd60c246f1845b14de378c08d8db50b5616e40248d510afe14d4635461b8d0e117411b8fea8aff01246a8811b1b6a16ac2dc847d08f637ac6f18535046e432a187c1a5034e437a030c06119e203942de85ab017613341c981a5070216cc0d384e109ca100c03c811b1b6a129c2bf830f0c3600bc02582828aff16f42d580bb099a018467885b301ca138408d8db5094e0424222847d1bd615fc844461b8b7a16ac05d84cd00c233c42d980e509c2046c6da84e502120684194845d14490c3e4e6871908ba37aa08dc079009a295423b86390849018603080e50b7a16cc27280e50b7a16cc14e8f8909c10186019805f021202a42de85ab017613346c481e90c36357c0308239228e08d46cf8d751fa235448ac811b00220fec1fc8dc50d1636d2030cd8900be04240548fe91be62a0c0309149061d2a0e2358328861f02a4084805f1b123fa46f9861b1abe01843e787cd216a44d47978dc5061e462c194c7191bd50c3e01985bd0b5602ec266830f1b3e1c646f590891b6a1a2c1948d748d1716ac2dc822100b219d479a847304233edc10882f30a6d186e6c4803300be45c48be80610f9e1f3485a91351e5e371430d88b915060c2c8ba461b8c361a043458deb1bf61a0c23a90e11b6945f6229846b08d237146f588e91bc545d63e69135034a068c7978dc5010605ba7f4c28b0d0e3fa28b8c0e50b7a16cc8a3915d8e3213928acc28b0e3237ca194c23508d6) (ReplayFast.packedGroup 6 0x48762e7839f243304cc0d742279ffa00bc113816723dd47560fb91d4a4271dfc37880e30c161a5c8b45195a32a3192908c2f70379483e0998fdea41b4924024801f028d482e1ab8c4aa407181c86887ab0e1e125a900c7111ff91bbe1da87430dde1e4a8ffc0c5035947f61d68320a3d747ac40451f9875a427a8f9c43709c53e1636e8f850c9547c62258e868ad713742b551ef857e0d028f5c7f5032947a67f58ee4a39b0ed48e642e985d204128f3c43523c3180426f51df8d76234436a50e38566438a8eece231c4e090471551cd840a199418047f78fd21fda05cc3970b7602e264fcca915da327c2ea8c6b026647328edc69f00fa08b28ebc07323a6026a8eac12b05fd474e00a8104a3a314c4842810ea39f32945748c9b0baa31ac8e6c6c31fbd10461d68411213d472e41e87f8a393024c8e34e2f9c5e1e2471650e3a1c631928e3c21706ae396a8e2c6f521a1470e19987f29f2708947c951c1802e05d28dfc01d01b5438e1f490e28a9715cc2a54293901603ac41a828c843f0a4c1bb828d051e03943ce821f03a50a4e18c831b029e1e740e980e5052546e60aa831ca1c7438c65851b58af6326a6bac5e31ae9438e3d990e2a34f1be48d351b38bee447a047c081011d035e06b91b18bce104a8d5cfed0acd469e3948f0f09c5467614683770631465e6048b3d097631328a4d14918991ebe3b587aea32b0d7c5cb5193905a202a8c8cb0b1e5e2e9a8c5c3b91db546163de81aa86df0dbc1f5517d8db608ba6a1c3b51a860bfa18acc0917aa093c18a8563167943ce54190f31fad45d63748864a2e310d42444315a11e03ac18a859d038d45a6851910ea2bf2ff410b8c44a2b3181c8644edb8dce3b6a8aac39f064145265cc82171811451e3038709063d450e21a84e2a24b138c92a82aaa22b18243869114a24307dc18251158206432240bc5a3102d0c560ce908f10620c544204f2f8bee3cba881c24f04c93e0e06b8f82a1df2a640758abaa1d31f2c4174feb81fe3faa30ec83d1062085c1a9861c944b432424980ff1449439e1e881c681fb040493640f781fa03da871cd6f1965438609e85689ac703ac1e88d62a1bf20b43ff461d8c3a0ddc14650dda2c6004c3bb50d587c2432e303870921a142c61a2909d810208b26b8cd71100d424685886d491b7093c46d8d4ea0fb20c43fc507b827204f4017421f829e087a83cc7490609365e2ef8d969feb10542654fef8a2243027f5c0f9005d3fa61c6837f060103de07b802e8e5f0b0c39747c58f8a103a7f0c301060601541074fb78ba2175456c4f8589321b12160c2c1005d236e46d87f8862b0a3418a81c09f07179c0de4d718fd6353a24bc7691ae1125624a849704bd10c62d585bd086213327b4cc0717a6322c1278d3a9ecf01446394f61878a3d827b1c04f01b93d861e18be29eab0b0c1cb4f2f81d6071a640cadf06423202795c6350c621dd26fdcd43060d37ce1cb90a504b2192a536c40514d937ae0498b969bc7026c2454dd3a1220faa171c3b505c63e126e2c053085136d601281749b5703940a78ee49b3f181c3d34d9b80ee08a26cbc415098d3626059825e9b0b0b8c1cb4d798c160f9c3d74d75828206f26b8c7650c9535be2b181e29acf1c2438e4d3b8d9e34ea6b1c5f5038d12ee07584ba9abf0f7c1cb4d5d80a23caa6abc15d0bea07126a8c5b5098d353e2ea8ff08cef105c33b4d43871a0a0a399c733117534fe04981949a77031c134487584d212dc43a882e9a431c0c383864a99fb18042724cf9818e3fe2174c1a705d10b9e1e882e699eb111c8b447db888e1f6a678c5fb0f9d29862288a608b2f1a04892449f8b2e127a523c451148d11c6228847099db112c7b14a6f8ce229ba4e6c493139933a633d91a4807b197c01e48fd874e23f2671c5f520f913661d284d899bf01ec915419f80c63d9a055c19f015533161d48cc499b317ec8644cd38bf60462298c3ad0a61333e2ec8412916719cc83d440f8086103a442c3ab110901be03788b294a71824529421d8ce20872219c0590865332e1d98f60999317a47f048fb810a23ea662c5d320f132f62e987bd20f132ee09f81bc98d7173409983ad035d18ce2fe863295070e741f54a6f8842179c7fa4a558b9e3fc2190c5d30641294e1f1810303a5289626f85bf0d3a157422149cda1de1322385c70b01c522fe0b59140822b071c15481148f9f13942d386188eb317d40ab81c48de3182c1f387aa8ac71c2407145318baa06c225fc493063e133225dc15503810c7e18f84e487271bc476d43898c1a078a190c0c503610c7e8b1807f09bd0c361f390e685f70ddc1e183eb061a0a32177c4bb097e16fa10fc32106e60c7a10ec0570a6108062ef849311a905e603a90e880db055c0ac8b1e807b0b6c100403b834a069c45f8ced19c601b42228dab08ce33a401d86550ca2332c67c91dd05f500ee45f8ced006a01b42228dab19c6114466f846719d2207c65e866d0e2e33d433d82e50d56231486e803b19f2294c512803d04023d544e6403b85ca22fc67680350e2e33d433d806d088a36ac671846719d21aac46290dd103e32f433681a5034e21ac8ee8529198a0bec210803b19961b9c10082cd0e9901b645f8ced006a295417288bf19da1acc46188b9006a338c38b8cf5071216cc86885ab00da33f43ce8179199e))) (q (q (ReplayFast.packedGroup 6 0x438c10988650d8e23e41e483b71db646545e98a83109a20a47eb80c7191507360e6831691ff32cc47c87b3196123e61098c64910b1264379480d8926139438192288f1f1b1c20944bf857e357a149c4bf1e5d084e10f83b703420a4c3bf85e91992084c1ed90a50efe486c9004213843e0edc0ea8c070526332439e85e910ca22943bf90e31db61b641f78b3b0e3606840ea8bd3167e19ac075878f01de1b0437f825f037a00741099249172e024c8ee478f81d62c7440588090fd220d441f8885018e4712149d22f052512fe406837885270a4c10f81d516750a4e10f83b703aa12fc919878f033a438c47c82b7057e301c1278b3f163a0a4c403877b07561f0247cc3010cde3f823c7c21f03aa2cec60380eb043e0edc0ea8b3f2466093c25f90e307de1e3c403880b101220d441f82910dea23e415f83011fc219a438e48f9905203ac127819d043e0edc87182930ef60eac69d87c1110a0adc1808303086606d4265478f81d63cbc0e08b1d196a2e6c0a782bf012647bc8ed83450d3e08b403b8e2e897f48bc10f81d51676087c1db81d50e62301c25f86c7246623fc05d8d75018e03ac1278b3f0cd61e3c15f83d70e2e23e44058835051a085485e834291f303ac7978d630382323c654814f0926476c67e478f81d6093c59f8b1d0526201c40583ab11f220d43c7828d0b9a457a47fc0eb049e2cfc5d383ab04d2209c416908f11fe071c2c9878e976b15ec20585130b3e12ca25fd22f097d262624a8396897f087c25f80bb03aa48cc063898923622caa4c4c4bf2466031c603824f043e0edc0ea8b3f017635d40758989057e0f5c5da880b106a0a3414882150dea0d0c391922b0e912ed679791b1191d26261278b3f0e620a4c8d88988910b2e1c4428c3e963b3cbc25d8c4e910b055410b8357233912fe91790e3043e301c39881d5163a2e9c1278885176a2cec10f85e721c62c741278b3f01d637ac08787e5211e20c40e382910bd61bd425f4ba7967e2cf465a8ba717312ed659f8c8f16562e1c5d3cf2f01d60aa2149cb3d232e45241494b1d967e2c2c5eb8b4f01d64644154c093055126264428c8a85530aa4087421f843e2ba2174c5e50dce1e6210fc21f07720ba445287931db61b1c5d389890752030c1278c81131b437c134498985d2087c1dc87950b82169c2d187930dc22294871898d13122f2c7f0813322f6039458e4ba785d2087c1dc87950b4e168c3c98edb114a438c5d380c319021ffc3f4871709ca039464f4b1d858648f210fc21f15d10c6e1f481e4843f087c0f2431580f605ba10fcc07075e066c17490e3043e2f5473083a9049e0c6c15b8b1d193a2f5412783cb10821df418a8cb4963b0ea43fc882703564484131431b87520c0418181f702560c6a10fcc07075e066c174877b075a48cc061824f1a9e1fe43ff882d04c607dc18082b7070a0afc42083cb07a2087c58e4825818620861278262863748c40d5421f83361dec1d6821f0186093c6a787f90ffe20b413181f706020adc42090cb1531087e8718b4f176a024c1ab83cb042e209415b8821107a0c6c3a986f1043e2f5a410c3ad0ff2208484f8247224304ac890421f879620c441e8609043d20961d68301060607dc0958247213e422c41251cf8826131c877c05322dd0ba617481e48fab458c009916e85d348bc57487d505d21d0c39e8745075e438c60390ef17a6030c76d8c810ffe1fa48e2cdeb021d45ee76d8bc3018a47fc5a787ff01261fa408750ef875e438c0728bd3049e030c1d4877f07b2068c8528edb19021ffc41682690d8e42dc2d185a7140e48f264fc10f01262d5a2efc5df098d327615f8c4c8fab077c1ec90cb0faa2ba2442c3ab110a45ec69d47d5980e0ebc0cd9233049e0ea40618c9d193e32d45cc877d07a6024c08787e90fce1ffc3ea882903560adc8ea8262993f030c6f591d0993b077c91990e301ca32743a3873f193e32c27b4cf8909c5327e1d48d4f0ffe20b45038f691406471264ec0e503be48cc1ec8731193e2e6464e80931dca173c0998a55029e1ff43fa888f031e3f7c1ab90ef194d327e60380e503be1cc48e783d3153222fc64f51cf83be301c91983a90186093c6a787ff105a098c0fb87fd0fea1fe43bd819b07b20ebc42082b705fe04ac0728731239e2e5c0498ee5117e053c905818ea38b182469090c8a1df22fc6264fc7812603ac0874a9987960f4c627495b87a2423c41881c7052217ac8e242e9a466301c3a1873d0e8a0ebc8718b3f049e1dfc76d80df07de256c5768a9921de2b645538f2f018e202c3f48835021e0a3411c82351d663b547e382e892b73b6c59f824f0efe0ea40618c810ff21ffc84788310fd220b413482630d8e42dc2d185a70b56429491b895b160249041468235021d4906072923d9a42139291bc0eb1e5e0a340878235173532061d48a55190148069008dfca467438c5e95231a1be098a8edc2bf23de476c1a24b3f87a20f4c59f522f87b6432a915c66b0cca1c72730cbd501862baa727ce5b1c9e0904730522989ca1c1c32590730ce2131a8bec70122f914d62db85a90a69489e0868e26a4471fe41e9908f1e5d438e87191751fe5487e36388649fe70acc0f2411390f21fa425b811309223fca900c70f24010fb61f68196a433173c90c515fa2be2e3a8dfd13b008e46fa463c8d1118d) (ReplayFast.packedGroup 6 0x5c06e52ab8bd21e62954c48b0802105c3254d758b6216ec26f473f876e35d2161c2c30e7d4a9e21b86a2a54b119481f44bf834612fa951c5c911dd244e48984eb121d4a86029924ea53f0e7c0d8529d8cde1bca94dc6b10eed46ee33591bb0de518f67f0863d0e914a66332866906014a1e9438a72a52f199c9275295873e0e745584dfb80b237ea65ec3a919794a4e7098e97096239ea939c5a324e54a461888b70a51f1794263528d828e087a321c6350c854a2e1108304a5130314548528789d629e27c3c66f03a118ee318863a8e7f1cfc7c34525802a004c08244d18a4a13426f9c3b51be54a1662b8bb9198a2b42941c7eb19894a06829906508b23a4a687cd0f006949fe33684209b8b19b46e24fd9876a3f6293ec38506f60c1a559c39f073a0e845594e57900a07126c2c0c701862a5a176c2ed1b0903b63c082bf01d9393e72b8fbf1f6a08dc1218e4e9f7f395c122823b1c9d3ed6728823d1f69395e72b8fbf046608fc7274fbfa00a08d47374e579f963efc11c8e56a4f719c43a44dfb876a014c02b8dfaa4f30e341bf83068abb157426d52778af215f46384c598b8e171462c42c1876e068485282c1072d49d631e86310e91035e37580d6a4e7169c26f52718af22cd2937c57918b5151e2f68546a4db15d462f4db5803a36d2143c3d1033a0a1a7afc3f71ebd49ae2198d2d2306132a8dac5ab236a0b92934c5e1223a1e52933c15711fe1d62932c0c91d89498e847911e850f423c41e884103820a1c18c5261834217a48b451b9879a46e28e9c3db1f91204e339874a8d83482c409864a862b01cc8e9809c858b477418a408d804a0b14046433987ce06843c083bf0d81048e19c812291430f0c450525b8c0643428eec025003e0412409c81300520412831d1dd048a418a92ccf291e86090c8ee42cb9e723ca411b8f428247048c39582ca884f0e942e784269f070eec7c14cbb8bc60eec0698cbaa4af08dc74a525381d60452797c3d31e5d475609891d4a36f18148db525187e234b43c9524da492012400f814aa497460c105804b1c19094612880bd04d1490e0d08200a48305ac529523d83920aaa91bc0530eed48ce28285bea457178c46a51398d3a44e2914c4ed022d46e6404883f23711f0612783a30f8146e615c83512371486e1a882dea427034c0de521183020702450c34f1141482e013802102092c761bb82b7163a0a32900c351063910be1e5842e85bb0e9409882dd09b142b602781449e5b0e946ab90ad1e591cb6396850705950b1e16383429193168c46442c98f060b241cb51ff804a005c06d51db804a036a170c73105c1475609a8ade87270ef41c951d1808e036a8e7c6e70f21471684788d6a3831fac0d5429d89260a7427251b58d8e3c4a8d8c3b30f291ebe1f087aea3571a4c325519d8bca1b9c20951958bca1b9c24991cea24b1fbc0d548d790962a0a412c04f11ad0a961e18a8281670a94059441182621042345c825105e422c3455063847e3cca412c1f91049228683188a09e5b04dc79650e38baa1362831d06307d5431638c80e29aaf0e942e78137035d34fe024814490570f346ab481980b2206216ec7fd10760b723b0c0bb09951c2e00b801f01350bde07591d085d7009c00c80da84b7014402782fe844f312c65987571949084e7788e6b020e3d0209ed1912382037209cc39d04d102e68d5870b233a2194664873d03420ee43bf8213218a078c1f190a521c63b6c3a188a5017203bc12d85e902720bdc0de80dd003640040298177017609348ca86c714a645240a78bd321e60e74134882b0fea34fc5cb413984261c2c3bf919d199206843a188a5218a078c1f1873d017203bc12d83b9057e1d8487190a50bd223e40de813d0272281c11340b9a18a1c2c8ce836921c6084c0f183b9199206843bf83e3214a17a40818a530c121c348519125037a0bac09e81390172020c27151258e1a449447c51aba18a3192892c38d070a44928ced0c503c9465e00981469e973d2c77f81071d25449e893821e91f306d447c5191803a004c06e517b8bee0f540e2515f87721d142f08798a2a70f548a951498d6a10dc2455121843e012c17f50f3a36a31da870c70d21911c2e86281e304261c2c64e50df87860faa862c2b10425427e334866506093d5621a86012355105633586f281ef105486240b9805e03dc12d80b8841308241824e6189322352717c3b71aea050447c44cf8ce2133a10fc2ff043e083a3b0c7850ec135be0b38161005d357e3c18f548d63013c0288304816702cc3584c9d9abe32c2640d13b008e007406c4213993a1dfc1dc8d6f190206840f1821307ce1b068528e2e842735bc0f18c9d1902068487183b90efe084c73082bf07be0e5c2f483b910ca332436092109cc3301c9198a991ade327464085e90772084c1a6886519921b1c17b81bd017643cc6324e2f8bd2068443292130d7a038a6b7c3f70425327664e85631add37ae2f383b721c128966bc860b0f0228926b7ccb1190232740ea8d5f99661ecc6324c9fa49244ec0de4c9d84260fdc0f14c8184260fdc0f24c3f89fe14ec29b8583103d2e9e28385be967f04ac0cb4b1d842a0d0247fc8090fea064a311c4e509c6126431148f9843e3f6c17f421f85fe19cc1814213842635bc10f43178c0e1c24249831e843f32cc47f8c07043e)) (q (ReplayFast.packedGroup 6 0x11c400080430c9a2d7c6ae897a96bf11c432c80010086131c215864d0f0607bc6e884a516ee25cc89b848b10b6012c468820f04c2481c6908dee92f7196433f86ad118a42d43e3913b1a3111c6000864d0f061dfc0f784711baa19bc36a8dd10cfe430428585110e92376236ac7850f062dfc35a897b0c9511c623886d5000204ac2388535085619345af86a5090e2de428785111bcd2d7e000812b08e214d4263842b0c9a36747e8851116f225d424390b3242d11c600084c70c9a2d7c68284711b3a3f442888b7912ea42cc90b8deca1671e143c181ef050219bc68f8fdf8d6a192a6cec12b070616a405d84a7037a2e140998aa288e300045af8d050c9a11c48bc8d9d1fa134163c1877f0ce61d225afc0010256131c32685a90b6e14ec5af85b10b7610ac26f81ef0b621e0c2dd87850c9a10ac3398fdf10261384153838b0f020e446828b93173e1d4c3ab834316e13f7e2c1896d0c961c1c26f4d058ce61e143bf8d051bd309e43794d058f0237b4884800296bf142c33f90c08003131c9798001094e2e22000d2f31a0a2d7c263800119db12945c44b6b8cfe42ca000cb6b0a1619346f482811a3e19fc0008cec9bd337b433f8de89fa337dc1408d2696d73f1402a8fd11fbe1dfc2528b8b0f122daa979cd051f8a3764263857f1baa4c0468c92eb25e54c063bf84b125cb1e245c54b5f9a0a131c5af92e52602346402a81991baa12c45c4530185024bcc6ea52f78efe1e245c052f3898e10ac326877f1aba09dc334848b17022ddc3678b4aa5cb2d7c26392e51a324bae13b8176a5cb2d7c682857f1baa12c476c513b807e4baa5afcd051db21294253913b16bd485e3348d5d1a4544ee02a8fdf8cd235740cc8d2296bf129c2528b5f1fbe029489d8d1f197e019467a9178a2770a046d08cf3030247946b04fdf80aa10ac2458fdf0e16051a7efc4a700aa026c02e81b519db33b468f4d55a276348a5afcfc5085619343bf86fd05e619bc6fb8b5f1aaa122a76fc4fd1dbe3f7a700c42b1ae92dae6d189730f0a1e0c1c5839103de19a432586950d220d0c6c68e0106222daa682cd4b1a0a3b662638b889a0b12942538d53050234126f4c00119d91b5633986d496bf2e045bc873516bd355602582f30e16052a37ec0550df933fe6d0824519e533ae11c92168dab1e0c3bf8fc50a6a1d22326c4450daa33ac110864d19fe114c2268dac99ff33942238cda8c9b1b542228ceb044219346708da708be36fa263c5bb0b52132414084c699d733ac96c85bb0b5233fc21984c899ff16ec2d486eb099933ae67586d50c9a4bcc6774ceb8c9a1b546aa8ce508b236fa36ac6d500e616c432685bb09c11b562228ed88c9b1114326919b0da9193697b92ff088a19346d988df84421aae2dd85a906524b6c266464da5ee1114235846d0c9a1aac11e8dad03de19d49598d808d5736b497086991bae4b8433c86ab044212742198261118a233c90386a786523752326d2f7080611143c285bb072a16c42d481ef0c9a1a9c95991391b0236b41c5839110323e4497282f50a520d0c6cc92911bd11b5697b92ff088a33bc66d843304421b5432786eb19e51b5697b8cdb088a3e442858221093a2064166843304c24bfc67788df0c5618b4672846719d614a467d873911c6234436a930091bf07bc97b8cdb0cea4acc66892e10d3233dc2d884030b521e142dd8395227233fc97f8cef19ca07a42228f910a164b8433c8819059a119c675852919f61c8439c88df0f761aec980c32919e54bde97b845d08ca11148cd8ce4a5ef4bfc97b8cef088a466a97fc1ef0cd246aa6ced0a9081d36466ce8d911b463fbc6a252fd80721f1a959c7850f06100c9594733919e1ccc36852fb8ab61e0c3c0869f0edd4be63c187810d3a155c3b748138f061dfc17a8812a5ef117c6e852f3a5e6370a84dc7830f021dbc3b8853f0616426a97ac69d0d2e35d2979c4531ba14bc661d835518a9426e84d914ea3571e143c1840323554bbe02882770eed4bb6201913891e7362c0018de500c611b447951afa35e485a975c4b1226d4ba62948748a5cf30dc62887b318a54b963288dd8a5c736040388dbea5c31e143c181ef080219d432546578cae1434252840ca5bf194c3288dbaa2f3194c22591788d5f1a043574287878e0e6c15c83eb050e212a96ec155223e0d4447f48e58926239296dc27708654b6613b8f66a29f1a348a74045808a080a96bc2331cbd4b5603b822ca32f007c8cb52d3835a4b4644c8612a59f0ecc3c952cd8bba06f2849c5d70b02424a965d1f924120712964c4d924121d6236fc3b31db508be36f822e8ddb1bb43a08798a4b301f487e4cfd99fa138a831d06324b13ede2e38fb6807b010401e5051874a41427f1c6011fc520e61d188389d53020c75442c9834a0b22070c559256d009601280e097cf0f241e283c317cd4b1e73e845d1d3921ae180886b05fd00960128146a58b0ea40d8463f83e218fa950c66725414b0e2f785f10bda2ce2960c67108514afe1e38758810302048b552bd91f6138a873c0eb21cd4aee2d885bb09c94ae630085669fd308747f452b78106110a95ac01d00260362959c6a10c9537162be8c7c99fb33f422144c389863712805c243046a402a6fdcdfb08453e1632582591f094a2e945853aa56318c422152af870a0dec18052ad804a) (q (ReplayFast.packedGroup 6 0x19a497f8da70662371c2528d75081b1e143c1868f13d2192a198c00125fe369c334806f098e19343c287830f0207bc14087151a2a372425389e90c961a4435a8c6f1b990016000800519c2012c04d85bb0b62217a002c4c7000a0cc4206812f19e5103603c85351aaa103425185351bea194c0379089216a231432686a90d0207b46c544a388061e143c181ef1b6e36e433786990c951036263840d081f04bc6db440d8c9a19ec03786530d52231485a908900f2131c0978d548663001426382f3825e37b2002c15f00090a167ee820785364aea0afc0790a4d032e6c685a90efe16dc299815f1b050016065840300de131c32687850f0607bc6778cf719b6193c34c83f9094a192c3398cfb050a32fc10391a5118a230c85a88e10f8e103c2068005198e1ccc31481ed19a209dc8c182cd05e61cdc66a823b0c49081e1038cee850b193c84490b5118a1aa4103c68119a207b60428fdc819701bc32680cb19de336c33d81ed197e12bc84441ed8dea131c97792ba819707b433d864f00de1aec263864d066219cc8cd80cb1b7633a446288c3119e234c1038d3525de344425687890da1081e37d828505163e246be40cb8c9a0cc433981ed0cf611ec103864d00de128c06584c7216a42249758d268197032c32b44a380de129433d864f0c9a379c251840d095f42d410344a3894a0fe433d864f0d76193467488c5216a1ccc00287c6866307b4025820f04ee012c10782610c9e01bc32683311a2212b467488c7240d0cc6025820f04c219ec327806f0c9a129490388cf040f23148d241ed809601bc35d864d1b66196425281ed041e357413087db1a3d07b633981ed08f6466a0f6cdf100de36cc25284c70b521dfc2db8ddf0a66057e28687891909046e33c868f0d221a546e48dcd1afe1aec39081e90f75032e85a88c519d101be263806f025e3752037c06f1b5a00046df92ff1ba2194c32680cb1bae144467440cb80de00046df92ff1ba2032c6ca87551b5a194c32685110d65032e0008dbf25fe374408d8dd900de09846d68cb90c9a1de40af8d8124aa021418583311bb6032c7ee8dd6819719f4390865307f21aec674875b118a230c3d287a3119e42d445d88e7240e1b4c0f5800503da1d7c25184af0f1a032c344415f800236fc08d8dd900de36b40af820725fe3744329864d0d5e144646290b522761442357c6af047a339403c809a82bf4bfc6e8868103d2194c1fc84030c9a1e142dd8783072a16c42d481ef22721bf43258ddb1a961a64390840f211a375a08dc0011b7e4bfc6e884031b5a19343c285bb0f060e542d885a903de19cc7e292b32272192c6a586791026376c6c0865307160e446ca834304760c448d78b6902be339423d8dce80df36b40008dbf25fe374432984c70c9a0e0c1c881ef00de34643658dd5227642d4462811b1bb219cc7e288b307e24acc8908d810b2e33923aac245047633948828d808d971e143bf929c823736b432984b1227642d4462878902364be46ed86c98cfa1aa208dc7311b5a16a43bf85b71b9e14cc2868c8480df00046df92ff1ba236b432680512306083c16686731bb2046c179806f1a95046e0008dbf25fe3744028820f0ce637641408dd5098e1dfc08d867f8f122e72312c625169a259c36487ba8c4b1b2c367896f0f7501be329840f0f8a42d431291ac8003131c000806f1a3210ac2dd85b10ea9046e6ca824525d63392037c4c700de000408d8dd1025e375433f864d0ca6217489d47dba12244ea288c2771a31046e21587191ae9000670087190a22380400084c7085616ec2d886d50fb6046c43492ef1a1208f47668cbe90d334c4681823d25d6330a08dc42b0b7616c408d47db885616ec2d88d1f0eab014413b877709c11446700806f085619342dd85b10a6a1b542888ded1b0e1964912913a8a2301bc32685108a6b131c09745118cfe220a035c06b02121f6a037ce0100de1c646d9406f898e193433f806f1a6a1d5443488cb025e46946db412f8f0a1dfc288406f800210ac7668cdb047a35f41538d748003131c3268001025e35247e2806f1b6619fc96f85351a221ab446191350eaa458469a475580d643ea29ac001025e35247e28dbb00aa36b4263877f033236dc25692e4825f000426387850efe04bc6db85118cde37a2097c0011b5a131c326877f025e2e045bb86cf095a2d2c13b8d10825f00040378db30cfe193421584870916144431886730a6a36f4097909b1af904be095812f25f636440be8d588a6b00040378db30c9e19fc32686ad1186131c21585bb0b621dfc3c085351c0235f436ac2a709c11446037842b091600046d9864f0cfe193435688c3098e1dfc3c085111b7a380429a91051af914d689a88b907f607a47dd914f0eaa1d5c3dd8ba10d922e32288c00100de36cc3278dad0f0a1e0c0f785110c961a7c34b8d7d14c236e2288c0011b5a131c4b984ad1aba3442238c68f1ae901be334864d03de1b52000c4c708e233b44bd866908e219640008043025619340f7851112ea142c29a86891026215c6ca9135030e3394025848522661f8c6ad806f1bb525d63c1877f0e91144609587850f0616a42db853b1bb24bdc28889751fbd25ee2388001008604ac263864d0b5216dc4bd86730a762d7c33f8b6b1fde37625b5c7c721522daa5afcdd11be212942888b8492f7) (ReplayFast.packedGroup 6 0x22648284533900a184a288c3d1259114361ab81f905720b720c9c1310325021620184050c0e02121cac3d124a50cc684790e680df17a41df84030046006c20086df10ca332437481d5072a06f4158871b0136122c19885eb140e143429e806e8a1b243c4c189d112aa0b9c4cb44f58dce2192263c3bd0dd21e4a257c3bd0ac108462f2821089470dec86544719aae10ee3618516881f4afc0ab88fe881b1ba478943f39c323a042538e96872b006c01486df22ea03721a1c3bf03790c2e1d7830a86631dfc0d085e921450c2e15f836106050bce15f836107ae0d02142c93513a203244c141ff82664b4a050c0a103fd095650c87b31425084620284011f1d081e2ed925c83ff497403784030046101401485a30bb6276c27080f30e1a1c244ef87b313720764082409d8bf21862037c06f088a02720f6c6030b7d05e650987b70f62271c9178a1880df01bc201840102f239f474484471d2505e6201840102f2114c22f903482f3100c200903f089a414a0afc5d9202d03ce2fd8a6c80df01bc201840101e504be23291f081e703cc73c844f1cf503ce22d84491d0d01be231806e819702648fe409d8046006c04e40a18806008c00d84010136122204cc0c507e502463fe888f0a29021638484de80df100c200846908ae40ca032c13502622a9202fcb6102662a8202cc05f021611ac04c40338caa1ab2002c5db236100060008059006601bc6ca80051b9e000497085b107160e442db80651ba24bfc34886950aca0d0c0c2818b1ab606346a5817919c90196019806f1b2a00146e780651f8a062c6a54065806600146e7800125c22064166864d1bb219440328dd7010a33a435340858066193400092e110320b340028dcf1bb219441c1806f07220c0c3528d95118a230c47091350e721c846ed869d0d3e36fc6c092e3030a08ec048914f1ab60c2c29f8179091a237a037c0050002206433a85a90b6e0bd437e853700dd019634c869b0d2e36fc97180651bb5018e3d88b9c80c331f43d88c7a80b3142c0374033800201642dd85b10066018424081ff0141018600092e125ea0004970864d0b6216dc042806117262dfc21d856480c30004019806111be11dc6ba406180c60184065800125c21a6c1948d8b04763682042c0cb00024b84042812f0d320ca4079412f825e032c00083291be9021600080cb06523792031c0850066000433a85a90b6e4434031412f825e057c019412f8dea35d2079cdc70a82000a042c06f0001019639091e322b61ce2030c03301960004032848300c10196000803302be01642dd85b110be0282030c3291bd900ce0008033019601841948dc680c3018400088df0d5611cc0428f3480c300cc06580010cea10043c285bb072a16c42d481ef11be0ca46e38cf31b424bfc959913908e623cc6f640338196000497092db065233cc69180331b4201846fa825519fe08e46f686951b1501866d08cf307160e44347869b0d2e37b46c583430006091494840338196000496d83291a46043401986ab1e6a237c97086790c9a021423f8ded00c237d434d8d8b047a44fa030c0010652032c46f86ab1e6a021423f8ded0cea1bf46a9805900c2019411e817b1b1635841fb87ac80cb01940658255148e19447e840cb80024b8407980ca8237161c30c40cb8002206496d86ab1e6a1cfc46f84330566032c2c381e48197000406588df00b212343e880010d8e4b8408d86970e39046e00080cb25c219d4200878303de348435140cb80021aac79a92db11be032c33a81ef256611cc23b8cd1010a32fc6778cd5095a08ec5c440cb80024b84044800511be1ad406540f3a5fe11c2065c43709190216000867500b216a42db821080c71bf429b40058002018c002858700df1aac79a40058002018c0028797000210cc40c8f3525b61cfc7f9406391be0002002c0010d5608842c18f34800300040028f89010a0a12002c06300024bfc002806f0c9a032c6d980390cb2129489b885b110e13d400092ff000a01bc263810b021a34e49778d1e8197018c002806f098e1dfc0658d7d047a3b642568d111aba4bbc3398d351b76042c3c48a4e819701bc0318001000a131c32684a525fa42d4462859701e609146bd8813234a19f46c792f9019503ce326800500c601bc07992fc80c7000497f8403000a01bc263864d0f0a1e0c0f7811b0a6a36dc6f68039094e348c0978df50d32192c3398df703da362c340823d00c64bbc69e810b0132468c465915683db14d4000812f03da37d2097c535000204bc6c58f890dea081a097c53500de046c6db84a71a46000497f8ded000a00e4263864d047a218c9778d3c8237131c207800125fe131c17980050072022400092ff00de046c2479131216a23143298001098e193409792f90d92000a08dc00125fe0014263864d0b762ddc0978ded047a362c7c486a1010a3f7414d8cfc8003131c000811b025e371a08dc0011b4e046c6e1806f000a022424584c70c9a16ec2d884a525fa2ddc85a823d118a35fc36a8ce91b91046e00280011b4e00e403784c70c9a07bc33483311b8e1964252913710b6234408d8261240e10346e4411b8002369c03783311b8e129400280390c9a196489b8857117219a41fc87850f0607bc1898c730036192c3488695023637346bf8dcb19d60bd46c9400580de131c00081ef000a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe9419043e38032008404d402b87c61f6c402875d00560f741f482b480570f8c1df8edb0eba075c406880507d21f6c015816f8f760ad2015c02b004205bc40983e90782217c4da8963132627b40aa80c706d23b3a42fc813136225744c791c5236520161f181db13850f8e175877f003207cc01081f507c607641d982b124160fbc04d8d01072d0f8e1f189c28f4b232c40243e387d20f8c1dc87a5115601923f6ca1513323cbc4ae47a592f20f8c1dc875d07d20bac0f787a5131e26a40fc836b1da90f8e3bf83e90eba43b485291f707c60ad23e3c1311d891d2e0d1877f10bd0a963e382a50e961fb445d87ac90270d544d847ed8c720064015864903de051c83c474b854a1f1c1f4874b0fda227c3d6474b8c72006401586490e960514849886310250a963e383e90f5a227c1b287c70f5a227c1a680190056234c04e814711860a9448c48d38c72192404e87489197030c0628984918f3d947c090ca8f8f250c3d68563004200ac0b888c7069a0d543e389b0918f0e7c4fe895d0cfb0f1c33e481390263dd2461c1f503de491a09bc4fd026d1eb63d68a149177175c2c090e4916708dc66848a38bca473a04ec58101391fce8e087f2854b18e432481f503de1d2418383b7131e228c3f5884d054a26c2451c8a314aa250a451c93b1a9e27da44cc3b725991e8e3d18a0290bb0b443e04813902621744d243438bd20d0a3f6c7ed13420d6c4d648878b0e4972441c97d10d325fc3d8897690c7283c4d4873513e5217e1ec83b321492176098893a90af1d5c362481b85723cb204ec5d70139204e09981351255203600c80270eba3b6c06e4805924a031c49b42eb8032009c06c839305d51fb61a8835513451f6e0d0877f077e42923e3c64103e219240fa8341068e0f843b747c592fe25dc3ddc5fd1f151eb63d98a0e8f530dec1a047a59286030c4c747a38f6e283a362c2b92401168e36c87a321a2168c2d790b706fe1b123d1c37b070e42dc2d386c48f33125c3d447678ece10ea3cbc0c7018a2ad23c6c78d1c8e3e640c38f588f1b1e3471d81811ed91e360be817b1cd51de605c8a7081b7007400980da8ebf180421a917e84bb1dec2e68842845f0974117475b8b962ed23aac6bd0f551ce63b387630b2d1cce2f890e68e43030c4c688b68ad30efc2f4813f0ad11bf621a92b88877180c3d341af887606ba36ec3b90f2911c62fe85db0f561af486841378b9e04dc23846d58e221c3c2cb401b815a013c00d46d388663e1c26546bd8d2e42dc35e86368993043c84281b08833106406a84c88d9717c472b861281db1dd4076876e824b014c26184290ce21e6200dc01b02491b2600d8df28d77006c7c242c180360b02359c01b24d11abe00d907a8d5b006c6b746ab80362032311c01b0c451a9e00d8d208d47006c8f4469b8036480a07ec01b01f91a3600d8fea892f006c24b465580361b720b1c01b02c5194e00d90008c9b006c839464b80363ff209dc01b0275191600d911c8c7f006c45146378036443a2cbc01b0c9500be00d802e80e31a340388cf500650d16295916485e3013c40d42d985e20d1411442d780020b6416b8d6885b30004120823b1ac90b5e12082371af50b5600082d51ad235dc16c8d4085ab0b5416b82db1a89112e34090da880b000411e82431ac9100e3c1877f0ce24ba2200c6310edd06b609981ac871b1c245124293871a0dfc17f428583f2099a032cb6506b62dd202fc06500bd095600b918c8423324c3da8c5681e703cc1088eff094a3be2108c4ad096240fa079d0671e12129c8254085911e21ea00dc0f30036021450341998bfa1e9a0bcc3e121a100b61eb802c81430d8487b401b8566006a04fc7ed0c2501be1d49218805b0d84078402987aa1d62011c19d0efa0f54149401b8142100c00d840509be181c0798a070dbe194a00dc0f3140e084432a82110806008c00d840102f200a482b9043013e3a5c226825480531c6c10880f30c8a18dc0168023003600a422586f3056201bc0cc80dd013e18fc006859712da0a1434d444b82f20844201840120ae410c834844b04ab27444c1801b005203748b6890e82f3028436381790e3908462018023003610046f181798e3605e4050840324e63c4a0bcc0f302f2281a0afc45108d639e2079c0f30143084450380a103b60952050c0a10422281c38b815e814327a435386a304aa084450380a10c8a18dc00d84010052185c30a80db05661bcc68790a30c9a0324062890a8c9b10043268d23094a3442353c6a304aa084450380a1003600a430b861501b6241415989490c8a18dc20086f31252343c36780c71a46428a12ac9c70e120954351c211140e028430a86170efe428c1c08717216d1a7e2538f0a8d373bac11b8f008caf158c0ee449f89fa04cc24f88448c9b028468b8d190c2e18548514211810a0acc10886370046006c38c865701363f741fb820f0c99084610889e909de247232ac91309de13c44e84085810a195233ecdd3257d195e20180230036100438c8de283ff15e40ff4655938e1ed450c4211842205e2329ca190f62284a328c1871eb514d62e485348c9b393c2cb896c8c530afc10f4597880610042cb8fe70896189622c8e7a8b2f100c2009033025e41521f6d21902660fb22b0c61310fa22c22a0c5750a664afa29ec5790c26226490c45358c26) (ReplayFast.packedGroup 6 0x21143fc888b0a261cc4508875d19922644662894490e321c443d491989660216042851291f317d43e99113257d212642488528f7b0e7c1ad87bd09b11d560eb894a88e305643aa441b91f22464238892b040e258217ec41b05f924ae2ff88f91226246450849138bb6186246fc8df0c3123e647c85710b0e244c494c9f501230fe41ff8090924b0fe41ff89150123173c09980912439244e2388912923311c44af8919123b158c50b49198f6623e2489c95f121f075c4a2490b8eea225c2a449058baa0fe41ff8133012231aa47fc3f907fe220a47cc9c503b211c44af48f383b2076c49147ed921a0cf4490409987f20ff48aa85d3013111c623885db0fd9159e2fb83d50eb215cc47c447188e2284444389ff13ea09762fa819d07fe0ff42b9825d11e511c62388a110ef617e430c85a50b8210d495c814f0ace0f542fb88fe8acf11c42b3809d120a27ea2b3c5f90acd241623885f90c3210d447a80e50b4a4ae40a785dd1422251463587f9211e07041e8899b2186285a47fc19d07fe0ff42d0880f038923e640487c90fa523ce44b87d28acf10d492e90c3113e16942b34843833a0ffc1fe85a1101e200c0e381090361204e2ea85d112711fb6238925c82bb0ffc1fd815d0a922274407882a88e316142b883f907fe1fb419989ff0bea1f4c44e880f257e204c4218869142e0cf423889310b9e220e099851488e317d43e9889d101e0efc23883c10eb121a62fa87d3113a203c0144843902616142c389ff0ae217d43e9889d101e4afc0ab89bd067a45ec4fd48138b0a161c3f689ff0ae217d43e9889d101e4afc409884313f226f42ea885f83b624f2421c19d07fe0ff412e85cf1392076c4a348138bea1f4c44e880f033a1dd41ba87588fdb16143f685f513fd1fb644b857113fe1f4e1ff83fb02ae15223d6c73100091a1630286848b2b024c1ae81968a370ebc8a645198a32165428d42ed993a0bb43d1c7b70f6a32da176cc9d0f46319a139c27305d91e9e05c8a868f4b024c0ca87f7022d1e8e3d88c688f330afc7ed83068ef30f2c10b828c8d8b13648e586c48eeb0ff41ff88428e2316b432084e51fda0c3438892b68e730d441aa8c188e2701fc47b46fd9856326c39a8cb08dab013c8ed814680330f6c1d985e500311b063bc8c1a877b17ec19f401980320ef235ec0190e251aee00c86fc845f0064117401b8032006a359c0190f311abe00c86d48d5b006439c46ab80321af2238c01908e11a9e00c91aa8d47006435d469b80324aa2346c0190d65195600c86ae86e700641b9465380324bb2326c0190d59192e00c86aa8c470064311464980321a9a323c0190d45191600c869a81fb006407e464180321a3224bc019092d18fe00c88128c73006432a41638032058a31bc0190ca516c600c864c8b570064325413b803204ea2cbc0190c890cf600c863e8677006431b42a58032165a017c019005d07ce19e879483e3177492e4087810e16320f7ce650486404a015cfc10056404411a8ea28057090c11b8e62804f1c6c4324021873e1ef490e40198032008415881f28043430c00cc33b21aa009c2d582b3067600ac0f88019004207bc3d182a50bba026c1b485b11c9e25e22d8c5fd0c8218e432487190d721e9c3ba86188b57009c15989c28677009c15981f380561eb2013c6470c8218e40f88019004219240f788f307ee0fbc1fa80270342075485286c10b6216ec19d809b22ba393a013c01911e60fd41f783f703e200840f781f3004e429404d87d283e707cc015897d0fda21a2013c8f30032009c06c83ef07ea16ac0f983f7123200ac0f8802103de1e9438d87172576482c0ec809b1c9e220a3d2c1f108261e94684885f1a16348c119897d12d21b3c4b845ab8b5216ac85247ed91e607cc48c81d9131e1fb46b8894283e723cc1fa81f30b661c2488b48f3805623cc3d6c7ad138523ce01588f30ac6257208dc5d7023523ce0df81e30c9218e432386410d8200843e286f30c0e1c2467880b51eca43fc38e47758b0a1dd23e2c70922b10cee015897d0f8a076c19d88688f8b00ac4be896b056a1edc3d987c4867706841d881f2805700ac48c43358bae4972054c6f91ea61e9a033c33b066a0e5a008c06701520042475c50111c9159e47a88eb0acd239e005925c91bf17fc0ee48d38bc2230a465c3bf2555230e33286630f2105d600b801302e922ee7b7817b1cd90e360d1838c8c3b0f2c30e43e38b5e0f8a20cc5e7083106b62e781ac825f117409748878bae221a050c3d701411bb62f286ec808b198402248ab83e24aca450c0011999218e0008d7290bf000468348138efe45a21b9c77f24c10db61b98b1c85f70db417d408d834a0232406c3b711f104f66da813c8c47180431147dba4fe37ea35dc6a70d751d561cd88a0853b0a6c14e43ab875634ea171c00105c50bb600082ec8e970d347df469b87c21a6a37ec6030e721eaa0fac6fd03ea06fc36f83888e270ecc1ed83bc8dfb17145c4461f89fe160c37e43bd8eaa445a175c77f24850a0e30090e0845f028c389822f092d07d62e38b9c83e707cc0fa878107b60e5a015c02b077a07cc0f786e90506219417543e38b6a134c2b2402b8032009c1f180d90fb60fbc01543e38efe0f8c01583b30e960fbc85282b124163402015c02b03ca0ad4015861f0fb50b9e2f882e6900b)) (q (ReplayFast.packedGroup 6 0x106e0ea89ca878713bc49043718b8617b41fc83ff07f6332443283390e6219ac289888b112a15240ac8645129d09760428a0d06722562048c08507fe0ff40ce88f90bea055c3e9825d113a1f2440781c506ea211c2e185cb1282270450589e507623b6a042c085012211bc0ed83c308360dc4479893f0ace252a20dc0910a16021420d87cf0fb50dc61e1846f03b212e41b88964897302442e7819b09720fe41ff83fd0efa2114445888286e312e41e180851402055c1b844b98786021425c85f70bea280225cc3c308de076404289570be625921e1d22f08dd0dc604885cf033611bc1fc83ff07f6152448588970ef60ccc50d87ad0a250cd64a7830b1299032e1ff83fd0efa17cc422409181220dc41e1895101220dc448689bd0bae032c4e5841b136e0cd4276838d13750cd6048841b06e226dc04289bf0aee243404a81a30196272c2fe8781137a175c1fc83351376124c47290e50a06147438890d3008e39ea1e1c08501220dc44df85f50196272c20d89b70aee1f4c44e880f0eb20f44861899486e3032c042841b07fe0fec9178a0113ba07644b289210bea055c2bb854911362274439880f1286070c6b184ed01ca267c4f785fb21c107c61ff83fb0ee9032e23780850836275c4ff81f110d207644af4085878617ac2e9819b010a032c2c0857101220fe41ff83fd122a12e409989070a2a222c449880318d6486448f8371126e1fb22f5c3c3010a032c2c0857107f20ffc48889150b9e04cc28a8893100631ac037891f0726242225cc1d908dd0f0e04285eb1205021623780cb0b0215c4409808509720f0c4f0894310de0ccc421886c878712e4042846f019616042b883c3128621bc43c885f07f20ff406285d309690f0e23783c31122076c4218944878712e404280cb0ae20f0a25cc085102611bc06585810ae2106c4e789d3097221ec4ec44b98b9611bc065857107f20ffc1fe8ccb000a1b1c3988918810b106c0658581102621242378871010a13b44f581db0eba24e44c388430d8601ba042c81308de032c2b8841b07f20ffc1fe89cf13b224d42e58ccb000a031c3638731010a12e2438c41b01961604409884908de15c4438887b920a076c49948718836032c2c08813109211bc2b884ed120a21b60ed8938909321244f04813819616044fa80cb0ae2204c482846f0dbe2842421c5cf019615c447f4813928a17ae0ed846e8197032c237c09113890cd6048841b136e0fe41fe81d71262174c062894310e212d2065c5eb0bf2106c1ff83fd245e076c0658619013a17042ed81d9066a066c23789071242245448f85f70efa46a4635446f89da254c4ec89dd18fe17dc1ea83ad10850cd643d8932819748bc2f583ff07fa032c0ec8903120e24840cd85d30bee1df442287f9198a0acc48440cba45e17ac2fc81d9093a244c40983351296032c50d4335893a204c1fc83ff07fa1df419a819b018a12d443b8881108a200c2fb853112c10cd63be841b07f20ffc1fd83fd11e624cc0ce85f7012a2114436846f066a15ec49e40cb87f20ff406548139026251c2e989ea92170ffc1fd890a91bf124c2ec90c30f8a451c29290d3139a493a3f9ccc9077e29ba048c09113ce237c2b8841b13ae246c4878a110dce1d7476d886513220e641dc8945018626ac1ad8131012a1fcc0cb490f921e1ecc48e490f8bb2237c2b8841b124e160449481a10926243c508892b077a10f42a987830f0a16c415280e70cce1c72495c7090f66285a493c8df0ae227fc47c895e921f124c2ec86e7233a4a3c3c888e780a6426246fc09111be17fc08c89e691bf0fa447345eb99a6279a1e1c8731285024604883c30bfa18642ee85eb013a106c4fa8963125117ae04883c3083617aa3edc57313a91f3e2bd857713e11d566b68f8d259917ae2fe87091eca1f3c30c92730d3a3eca048c3c3066a02420f8c57713fd024604885eb0786127420d83f907fe0ff40eb81f1121e172c495894909da02544a1886f10f20ccc25a85130a2a031c3988135124e24b43ed80a51cf917ae04883c307d2106c2f581d70af6277446f85db0f6627622f5c09103e3106c4e981d7127a252448a4091812217ac3aa89150836274c1e1894903e224f23aac75512a9258e2bd89d692ab106c4b185f712aa15ec49949638af6254a4aac39f0336172c3be83ff07fa21143fc92188bd70f0c2f5841b13a6245427689150836274c1fc83fb207e414c88d80951d2517ae2e580910786257c49485eb0f66284243dc4ed120502464fd87551296024420d857b13b91d562ee83c324b917ae2ee819d08360fe41ff83fd077e33243988a6f0a2636c444588450bd618621e1c57110f60f0c4aa8a010eaa23e44b2475592aa21ec3aa887b12aa106c4ee8949124125761e287bc92ab0f0c2b889ff11f2158c4af47758eea3ef24a4c4ed0131250e1fc83fb012a11ba1e1c87b142e16042b883c31251212627689d28787227c2b8841b07f20fec49d891b13ae28444d9809509da0e841e1835508de21241f5493b9992219433586d90d5a3d92494c929128924de2fb8844924b108c2108013256119c6210927f0ce21e42487c925120521ee43d890e926b106c4ec875d130124ae0488932921f106c4af89d7123613b404c890e90f71df42b885f70f6621ec4fa858111f227fa43dc19d0ae20fe41ff83fd0b96) (ReplayFast.packedGroup 6 0x1754159922f166e2f446018d4f01861fe484784ba8a0f14744724115812a045225ccc0309723122261cccf0fc2434a25dc0eb1e5e2e5404984c889730f3425d4419999e106486944b5812a13b471d44b3a10a04421d5c24f075511d604a922888370fec0ed8c5e883314943f043fb8832329c1fd841b18ba1ecc2b18ca888df0f14602441988de0fec20d8563083111be20d83fb18c21ed42b18cae86df0dbc14840ed9abe03b220fc7b119590fe61fc8cae88370fec0f144198f621edc63143ffa41241421fdc3fb245e32b21fec0eb07a2024c08a43fb994a0fe63d88caa810300b404080a087cf17a420643c3a372447a19ac4c70dd21bbc39e86490d461ad438e409989ba0c32007c70f0d75001e04c922f0132003c36f8007142e279c1e18803198a0acc4c8415d87661a32007ca110132003c3d883348133271404c800f0f6a432c50b4099801e0dec4e287b70f6a284450b8edb07ce0f844f3895f136617c404c861109d605744eb83f913fd0266003809912350fe63848f65086a1d9c2d1927306750f0e003800f0b92066c1ff83fd0efa17bc2d043758926448a1b8c6bf216d0bee38085a2845f35e427f860b045e0c32042c41d083e1abc04890c8800f02140038a0481ef10d424991e0803718140d084930ebe16fc20c85070c81006627f875f092603dc00d9122800f2514003801906e90bae06880d5005d00661b88a11000e0dc41e182fb0bde1df41fc83ff07fa0bac4f385c50f6a184443289c50d8e0754259895f003221da1e1c57513fd0bf624d82fc85f715d45088a1705f627fa17ec5e302d2058c09d82fc86eb15e44fa43718f620dc44af81d50f6e27121b8c1bf010a078c19ad22f142d001e003800f0f62001c0078945066a28440ea895f0dbe279c0ce85ef0efa0ffc1fe85c5108a22b430984ef12350cd6003800f0f6a271210ec4ff0bc608743a2915f02821cfc40f853a863b1db42cb430b89b615ba0f8c3430bd230fc4654007928a07c40038a111276285a17dc86519921b642cb825d8e0a1d9a117c4dd0add08762f484ff0e8a05042c18536800f001c4ff41f1942e003c3db922f138900660ce8844800f25140078007003207c410e40918122239210ec007003202140f1401982ae08ba003c00f000e00644a2821d045f07544af421d801e251404281e303e327143db87b503e20ce450b41f18ac6286a0e1c2fb06390246281864080330fec1ff85ed0a922274407819d11f20714415917b06ea242c2e085c50b8e02444a58931127200644a34091a2f602444de89fb13c227e400cc607003102460e283d122f6070c50b80e5012207c44ce89eb0c0e433a0f8c6070d7902464e489af132a26ec1df86ed045d003e0428a04800f0214048825d000e25044ac800f03e2282c04281d50f6627020f8c50b024a02141fc81d506e227044d383c906b604d40f8884d066611bc28c41f1810a2a0c1c9898a824b0efc2f481250686015c10e84290cda232a066c1970197470c28a400f810a001c4a0825d0a1614fc00780cd0196172c2e689e509ea282a065c08507f20ffc065888b0a2a04d41e140cd810a0fe41fd8daf1b4a335c23d8588801f0214003894104ba03342e5800e819b142c29f808507f2033448b80b9134e04d46a381b51b52043425a40cd8be61df41fc83ff0196242c44580cc801f001c04289e5128209742f9877d0a7e003c48b808507fa02e44d3813503e2219450585cd0e6a3b7a0f8c0850d8e1b9c47e8a0a801f021428583f9001d001e12e850b0a7e02141fc833503e2001c007c58b1b5d001e12e833503e20244285853f010a0fec00385891b82158467387b50f62003c04a841a801f26dc4e786df13b1001e12e833503e20c2c285853f0c4e188431583fb088a144c007847308ea37743d886a9118a233c3ec86d1000e378426184b4819b05ec28a400f87f612e46e04007801e001c08680cc8a27144c6e0848119b9144e239847719cd07c62e185f30efa142c29f862d07f20ffc31386210c560fec06581f11216222c28a8513026a05ec3d8879d0e6e238c47088d1118a1b442a38567088a1aa42b6847308ee11d474e456d8ada3a2423f8e8a8adb1204241905c8acf02141fd85890ace417c744804d0fc1159e2b08ea11d3e42ac00987e08ac301e4958856c8a8f02141fc83fb0a8e162482690351cfa01e4855454787f2189c31083fb088a1aa425c90351cfa11f482444b9810a162a185c25d0f6a0c2c4e2441b8836243219ac5c304ba17cc1fc83fd066a12e42b084b2897313bc12e809108361ed4486441b8836240a19ac33504b912d604283f907f6344c68d84b91a19106e0ea8906866b0cd427786c70f62240c432891e866b170c2f983f907fa0cd405d856109690cd63da830b1262170c2f983f907fe184c45783330a2a04ac1a187b10f6a2722185c5c30be60cd430985c307f20ffc1fd88ad115e225419985470a2a144c3ab812b026a1cc40ea892f061624b219ac5c30be602441fc83ff07f6184c45688af112a0ccc2a385150a261d5c09581350e620cd212ec09104ba252c048856312450976042825d1422159c50689650f6e106a2b3c563010a25643db922f12a112e623985888787269c1b8c0850172245a12ec3f907fe09742f685c306e20f0c289846f8e6233221e1c333115e184c1e184f513dd))) (q (q (ReplayFast.packedGroup 6 0x1d9c1bd837303c103e630680f905fb158c17640f98efe18140d186a90ed63cdc1df8865199219ac36c82fd07be05ac45f80f901fe3624185841b01dd0bf630682fd22010c2e2f4877f09fe04ec39c830b063a07c23b5c3391e6d1d161dc87430f2518460998c1485fb1cb43088bb90ed6031c30687450bde1eb45f682e716460794089c1a30b8a180466485e910ca19ac36386d90f5e315421a82fd0c2622bc08988790c9212dc248912e85fb0efc0d1857124de1ba417e82668f5f15f43c884748f5b1e6c3bac60d05d91d16396861117721dac30687750e8a31a23c8c5c50fce1fa443c88b1096e166c30947758c1a0bb45f6856305ce2c8a3b5c6a30421044e457811311611846396860d0d462f9c17687b50422314c6078bdb018e0d545418cbd109a184457847458b9a0792024d199008f011c02444f78c021ba427b422f82d61dac11747398f0a398239bc8c90a751cb615986a88e53303c3d88c0c80c7018c5cf471180ee43f237dcb6520a22aa21edc7b11921003e1ed800e8df30f5c20d45658c1a40c42b2814f0ae21b2a377c2530f6215e465046ed80f64332374c77f0bc223520f6c78103d907fe2e481fe83eb17140fa8afc8da33cd47f446c3a20a3da22b5c6010f5e1dac2b546bf886a23d235ec4ef09e231b211fc00d047e39ac11a9002847f08fc96b45b9809a4b022dbc5b90b6d06960e481de823f069408f408f8e523c3c37c82291ea6023a299c5f10a661cca0a5d1dd0a4a052a2dbc5b70e5a0e5a35dca6b0d5f1edc54446a98d521ba44328f368d53183417686a38ac60e2234dc2b90262486a230c46d08c239ea29ec5c90a791a1635b869a8cf3180c7c545a58b4a3542325c649087a0cfa31fc7530de10dc61b8863e8c5f171c2e48ad28c5b315c0628ad088df11bc53e462589a6154a2bbc1a5174d151e3df8a270262298a00dc5e7003514de7f6856e820f3c1c74d81071e9d144e2898739186d08361068b348a271ce4289452d82da0594017451386b6304a25ccc1918ce1cd462d446f95121cd4532440b8af229f21bfc2bf06950dbe85e92ae85573f9c09786252065099e8db86850d3a1a32024c0490685005600a814b0685094e2bc8ca284a331ec2058ca08447085c18c420d8e6a2c620feca8b03df1ec454441eb96861ec45a0416f8fee065a09cc059056204e2051c4970145054600f8013029504e602c81db194a004402c85e9081a04e436f8577150104e60ea80598022151c2ed875d00b21b9c27a8791086217ec209860b01d343bc073405980b207742a380110bf6176c30c80e915021d7402c836f01be317c0b78513190e07ac85b837b06fe04e4081870d03de054209ccc870a2611bc09c8cbd15c907ae008854715021d7402c80df01d217ec2ed861918be05bc36381fd110e1b84289836f03d6294c081870d09c623ec474820d06d602947278ef109da2dea0fec51306de16340f781eb190d07be081870d09c611ec1b58ef11d66042c70641eb83fa11bc09c83eb197a213455c88291fad05be2a380110eba17ec2ed8619077222943ca90b70b1a1d0c39e86370c9247cc08182b482a34af4155413997822abc5d78ba50ba62572074c65700b3317c2a380110eba332443286e10db217ec2ed86190c5e144c0b7857103ae1b1c1df81a10efe2a0431688870d1a1344296870709360d0c05d919101ba1c7c018867909722f441ce8a8310962134428908f10521fa41288fd70272099c0f582530c961a8c8a9917b23660394074815109c6145429b869311f6207446c87cd04461bec80981ef1cca016480746a3965211d4592464b991211d463a462d99922194370874f0a2612e439886c7077e06845e88a8310962134427908f0fea192c3168f2f22a646cc61386a30176041c59f83428d4720a43bf81391072093409a81f317f60f74621462d96522c543168b328c97322464c862d185118be3a281250c5616320b7c75d02dd18b60638135107118ae39e85ab0c9245248f98437234201cc26f834309361952313c35b02624612310c01f0885151e2a38ca48c2320a490f8fd68a8f151c0088edb07020e641bd85e50dce1e4427a83931502104c86580e70176014c8b7860b0c12184438684e3240a1c72308c6210f6a2b9c59c8c050b92184494f4621959a2c845f485c90362184690487328c17124c897864a8a8f07940088a8118be1ed430585470bd212bc2bb460b80220ce465641fd873e0e6c56141fb83f607f428c45eb81260d740ca45cd8672078a2d1c3a5036116262c48c2688df0f2423740858f02182c47580848b131cd464b45198a2a146213ac26d04ea0e5a2bbcc0317a22cdc1738c868adb488c8fe436f86de031c0628aae86df2f040618ad68333070c0e087531016423c0cc883510961bd41b741c3878e0d540aa81c1101620248478835107e212c0e14011802232aa2b3c48519e115860528e4e8a8f430c656451386b6309a20dc78321f10046008841b2186144a25cc3c9078e2ce2008c41b09720fea003c007002114de00387b88a33001c3174515800e1f0a25cc3e9097206a40ee85630a271ecc65644b98a2a2a0428983a10f662cdc65690cb07c214646e984b88a330d5462445158f66158c0eb8ae68a270f1c1e28b10897702ec667441b8836317c15884ba8a1723340b844bb87f607645408ae5075a) (ReplayFast.packedGroup 6 0x150a2b2ca27198a295a2a4c15902ae28d21e5c42b0a91044e1e58112852709b4149453d8d2e03b21e1c3e91e6d088e5dc8cf916e9044e1ab822281430f0c08980a10cf2084228bc09306ae0652205cadb09b23082089c51702250ff627781fc8227028420583c3022618340f2906f0e5a19e4176910107fe371443280c70d8e1e441fe4113881602841e185ef0f6a18340f2872d0cf20bb488083ff018e044a091c5c50246296228bc4ef0816028483792868647031c2778cf906461e4458c88a524e1102e30683c303c50ffe5ed87b517710ff667c8b9e87cf2f6c3d88bd887870ac4050437987ba4532173ca1d019228c20ffcb430f6a2c8a032c06506ba460207cc4d9198a2eca050c0f9245e02845fa80a10e521cb452e8ba909de031c1738abd10ca1b1c1bc8bdf114a2ffc2bc879103fd0de62778b590647031c67c90e905090b9e2778cc50ffe1fa40ffccf916b1028605080f903fe06b40ea860f03eb17142c98b2d07fa07d20ffc5c514f106b62e285c915b5048e3ad8bcd156213bc062813303fe06b42cd85990ffe1ff443e888f0245028607c922f0141048e25b81230a2d02860508c9301f202841bc83c305ce0c8c0ea8b42864703e4050832307862bc41bc824f063a1b1c78984ef198a1ffc3f492a301ca031c23a8cf90d7e2e0a1e1c0a115150de63968bda8647028464980f901420c8c3968bdb03d6093c1bc81d515e10de61d480f10d9e32da191c0a10e5a099e0fe82e717b5048e363876681e33314064898c8143048c39680f107a617bc3be80f914f22f1412780a11882099c59681d515b60ea418e821d0d8e0ae478992cf1842169c2f0873d0e86320c324853d23ce1af2133cc41049e3cbc075880b106a1de45c440a1978a093c1d9877f07a61df41eb80a1165a068c30281d5117e2b6c07283a9043a23bc15b84f1072e31b421a879681430f5c5e2824f07660f4c3be819d1e5e03ac403880b0fd620d47f8828d15b608540d085e910ca332436c86e104ce02843b682c484cf2f143bf8c2109ee1f0424d82b7064508760cd87ef1fe1048e3d88c9101e303e409181d502460f4c2f780f904ce0f9c43286c7043a03c41bc8b0d24e213bc063879119f22c0a1bcc4ef05ce1d6c29940f190ca1b8436c8cc90bd203e41f383b1034228ec2058379058a03c436583ff250d03c60a7815514d20f5c1b0876d01e10de653e84f70e9e299424d813504be4b7437c8a68843b219436c86c707ce1dfc300821d03e21c840ae849106f213bc1e18b0d1632093c06383a310e90f0e27782e707fa2d421bcc4ff147629941bc92450b064a1c2b243798ea61db41e18a6884cf1ec4396876b03dd048e1bc872d09c213bc2f780f90dae1eb4091826715c215e430988b10fd23fe4554426789de07fc5e6824f198a0c7495187ff0d8e03943f48f1308ea1afc638412387661dfc1ec81a3114a17843748793216e1e5439c8491072e1b1c2cb84b7087a21e445786130ae2099c09192448f5b1cb427084ef0f621e6c5778bd9198a1ffc3f48ff900c51dae5a082e717b1138606380c515610de61e985ef0f361df407c860d03fa1cb452c8a2b0efe0ecc1278cc50752066c3f5908b06f222bc15b876b1476068c1ec8605072e1e4c2058613250e10d43cb84e309c21c0c05b4797816641fc6c447938bc21ba439c80b68ed706fc0ef47678e624b3a3adc579179915f6063928884131d1c0a1820883e31dfc390849b0bc2068439c843d087e165c0f8449d893a03140638aac893b294451042538f2e28b40648a5a81f303e42be82530c5500662c1801881f3127407c4721834248aa007c00f1bf91a6e1d2869a810b068c042451b87ae146a2a0c78311d50dce1e7837288ef11dc88d4287869e0a1a1b9c15910ad0c761d48720861717d42a041e1877e0dca0e1c77f034648ac24d860102d622fc07f830a81f303e4275857d0c1a1ed43db81c318fa31ec2b181e083871d6c2be87b70c1a0c746068b4105da227c3848f65038631423adc0f909de158c87a46bb8256087a05bc0b704bd1aa61e283c914bd18ae3db8c908afb094c07c8c5709de1aea29bc60d05f910ee300853687ff219436c86e10bd212bc6648601043a0494315425384a6084418ec0f904a613bc87a42c5877216ac3ca42538ac60c7207cc253058a1edc60682c50f6a094c60780f906390b165f6825381f21834162825305da094c3db8b41113e0f143db8c9118a217140aa86cb0afa31ec3848f650387450c3a980e50385094e3da831d168617c41e287b50422171412988a518660d6c1cd83eb1096214c847887f038a184c0a7861f1b89094e2e287b50be20f1465182530d96184c0a788ad115e423c3f588790666071c90e80e515e217a41df8cc910ca0ffc39886c70eb631f21f1c35b07360faa162c3e318b203e43068b2305da0f4444f8c3702aa1b2c2be926f18aa1c2421a861f058a138a1f1c0f90d520f8c30682110ff617a42578bb905ce44021ffc601086a450c7f686ab0add0f8e62b86a907a217141ff81a10bd23324432866b0ece171444f83d10be230dc60c8155078613dc36587530ae20f8c21d4767913e0874937876687ff227c2f8876b24de30dc56888a5223e0ffc60c476b8b8a227c1e887678d96055461b46a981f22c8a0f8c13b03e10c7630681e18e120bec301843b24b6)) (q (ReplayFast.packedGroup 6 0xf0c10881ef1831084661987b1186107fe1c9809e83df1b7c04f40b38ac602cc0f783af013e3b6c0ea859a83df08443ba41af8eae29a208bc5bb131102ce04f918b022e07bc08b87b10bde17240d4860d05da0ebc24982b307ce162c1d4824f0186152c3fc87ff0fd602cc3638895105a22bc1fc82630aea07dc30984f100c2365c65084fd03fe31441b081ae822f462c0fe860d063a1cb41fd83e7016722dc3ff87e90186068c30682ed07b20ebc08b84f100c21d7c07b843501ca1c0c38380b30b3e043a08bc8b70ffe1fa406185c911de045c07280950ebe018218ec4930b9217b42ba867907ce093c45b831d0ffa1fac44788af0c2613c436380611b2e32dc2e48789241e328a00cc0190c3d168605d878e8b3f357c04486850c9116763da8c328b2f0d7c1f545378e0e124c2a08649077316c420e85de84230ee476d82110672027a1e1c53707860ce42cac4f5013d162e5ec88b715dd14de1f485368a97093c18e42dd8baa1ef2147c3a30ba60bec1bb82dc847b08f4793424984360a3c33d82488a87229c7b44535812e39421bec4610a6901f67c4822d00fa138a122c37d225908e62a18239047609147314239a02208e475144618a9611840c9454b88b6119c2348e7e8a8740b4738823d200d115674a928108aa3a1a29ad2c71d25015e02b84248817102c58544ef810605c2275c17b1ef913a607a8736898f2c2c2058b16823b04748a544b78d2e0a920ffc5f303fd127e1be87a8892f093c078c3a901e10c065b182b916dd06be2e782bf0a860c040958731035d124600f80132519102e0fc8b0083db186c0f643fd906e45ca1edc84b0b3a498a1e5cd250f3a34a21a9c71309c90cd630e884b078a0d4c1f54333892e18ca191c73d0c6d0c2e797919307550bee06492311989099e27284e3093610e432a4223857e0c1a0fac0c31d81064e820906508c63a52094c36b06f20da2017ccbb027604a401740a38422027c30681230b9a07d200ac8650dc245d42f482fb077e06843c083e10326028c00a41f5804a048c0fa42118422158c04f421182461fea0fac62b18ad06b60ac81571635064e17d82c50c621c143594123a45e027e012809f0326048c012860f042229e40fa813785622fd2091c123004a324a091c09f004a028430681230bd20efc3ca90b70db204dc09c88a50b56064c2ba81250b162cb41118a7909e231b435a8437090d04de04f8025026e064e0ea8210826f04dc2ba8025165a30840ab802914f220243fa85eb171104de04f80a10271048e0128122813f06b404f8025026e0844050860d004a048c452858b15b615d4641813314f20acc5c4908301be024c764920d1c2904de04f802515b615d42058c2114f21ff409887f50b2a2e22091c3db1925027e0508c87004b027c1f4860d064600942e6802504ce027a012c323004a219436385e9095e0c2c04f87b507d202843068cad07fe15d409183330bda1ed42e28613115a22bc44a882910f23f5c25b8c0f0922167c3048a530e1a040c0a783cb09d1048e0639100804b0c2c191809f0f6a0fa42e280a10c1a2bc465685ed0aea127c2758c7d026e0ffc0648cc50ffa1fac3fa884d032630cc4528ca30b1604cc0918d4d1a3a013c012419386b6064c1fe814f14a6303a09bc4af098e0cd42f08731186604dc651449f8c2614d44578c330fd6229490e8ca28617027c3da83e90b8a0284306830b066713bc880430b995a0c2c5a143238646158c050809f0f6e0ccc27786ae87fb0e741e283ea86671714655830b16810c8e3d1809e84cf158c2cb419386b6064a091c7f902461ff2111c15707aa1b2a04fc09f0ac6088a12fc3ad0d9e093c07842238c1a078c917809e82270ae4089408d8caa06f200ac6b30e0a0234346863708363b4c00a825e83ff05643ab854a8247223c0cd849e81f30d5c10b8ee6813f1cb40508267013e03e40ea83ff24da2194363860d220213bc0638791044503e604f80f918d2028409c85750b8a2d0c54584ef0a660ac460740f981421cb404f85c5024607fc9368c5f02ae0f5407c86ca82470284961826719921cc443286c70b8a04e42ba8123114a0c8c2ba877d0b8a28ec53e819d02ae0f5401484fd0d96201c40785a106662002091c57501424b0c13385c502460c8e2778613115a423c0148b0d06462c0a091ca3b14b2299401483a3100e20a41588a4d14ba07e4881409f81421cb404f8cad0bda15d42e28bdb15e22a2c66284ef25a1027e050872d0b8a17bc35e8575013e4a143f588af0c2603e62778a6a813f15d42f7877d0142099c2e2860d01be03e4452858b02460ff468d86d71456027c55446d78aea171466287f90ffa1fac44788af0c2613bc24f8a7c81f315d42f785c50dae03e484187ff0fd60ac441688af0c2613bc52c8a65149a29741d481f910411b5e2ba85ef0b8a2ac451584ef0c2622bc45887eb0fd233e437d46bd97a22b946628a810ffe13bc3f48cf917250ff60638d3684cf18341f382ed083e15d413385ed03aa0ff204fc4ef013e33e22cdcaef0f622bc21fec5c50b360ff4578459b8b8a1ec457783fd998a1fac45783fd0c25099e30682ed083e07ac2cd82670d79166e0ab85750b8a0f542cd46bd85621ca220fc41f07f119e630682b305d9166e1fe86ca81470bec05186e1216d16661da84be8b2f0fa43fd457986c2) (q (ReplayFast.packedGroup 6 0x1ee62ec80e687fb0f4407583fd1ac506260c48f5d1f3e061c726418983123dcc0bd8e70831306040be8e4080c30624030818d031638ca0c4ce431f3606247ab47b784a6030c56e43cd8722000417f431987ee3ca210bc2b902aa0f341a8911f101220fc18c857d042e1ed6158855c8f6316541ad87af86ee1eb605c82848f53055c33d45ed8bda085c3ac403390aa00ca3d3c0eb07a23fc483e9172804b00948ea4301804a0c02205c02508151bf601286fc8d83009436047a3804a2a623c9c0251ec11e4601290a08f1f00945044779804a299a3bac02518111db60128cb08ed700946464769804a2baa3b3c02519151d9601289e28ec7009453b4761804a2f8a3afc02515911d6e0128c388eb3009461a4743804a312a39ec02518991cde0128c4e8e670094622472d804a2ff2394c025179d1c960128b2a8e43009458b4705804a28e2381c02517611bee0128c1e8df3009461146ef804a305a36bc02518591b2e0128c2e8d7b00945ea46bb804a2c2a359c02517851abe0128bca8d5b00945e946a3804a2d8a34bc02516ad1a160128b4e8cf700945804679804a2dba328c02516e518ce0128b988c5f0094567462b804a2bb230ec02515b1186e0128ac48c27009456f4611804a2ba2307c025145118360128b9a8c1300945c74607804a2a9a301c025170d17ce0128b7c8be3009454345ef804a2aea2f6c02517d517ae0128b3c8bcb009464745df804a32d22e6c025196517260128c0a8b8f00945eb45c5804a31e22e1c02517e116ce0128bba83330d540aa83c701d606622d7c8a50b1916ae120823b1f85168e80a8fff046640ba041c08300ea122a2d0caef0f662bc22cfc5871e6916762e980c50991166e3c1878505490fee1fd8a9d018e2a8a1fdc0c3018a2d321bec4d50aa5064e1be83fb0b36064c22f90488b3711ac9524595804a3192263c025098d162e0128c768afb00945cb420d841a2d022aec025180d13c60128b3a885f17ec2df43ff821639421cdc0250f4d0dde0128c2a8173009405c42e18f66328a0d7c1af1515089e0128226850b00945424211878a374c6b141ff8e4a14220f7c4932469069e0498e50820b04d40988ae280c7069c0824025804a0e6c03181ef0b3a30620f7d22f03de00949178063042107f63af8008813f07e414282630d8e0ddc17092ce80c7018c1cd8595013d018e1cd860d05da0ac4031409f8736027c031860d222a077a031c1fd073607fc1cd860d00c60bb21a7c34f09e107f6031839b03fa303c3da8bec83fb0e6c031860d05da16541cd806307fe07f421785c91fe21fe48478733013e18341768edb114617942ae83810f6a2c8c3048575a32a182a2aec60d05da3b6c1c085e5114646543058609168510be56887b515e1018e1cd8063013d0f9e3be842e83d7093c918406387361b7c0f580630e5107ae06b855c80c715740ea855d03fa179c36f839b07ce018c0f583a3049e07e43998807105220842d082648acb460c19281bc8abb1b7c0fe839b0b360e9439490510ffe20b439683e7049e030c13181f900c507f61cd809f03fa183427a854b8dbe07920fec39b03f914fe84385a28a67093c10e451780ea05c21cdd22f0d450d661cd835907d513c61cd90de89cf2a440fc8a8e88c3184420fc131026a2b2a17dc3a905f50dc62d783708123182404843fb8ae211821fcd27721e50e261e3838886e3169c1b84091834602420f9c78303e50f0e39a8c9087130f541e88bee870f41a482084b11e010cd68758d368583094c53d425d8afa3614584421fa5321ae208fc529023d028e2b28a74804b028c8c582cd004a183410f90c305d9087e16682b1004907361d4898d2589048e12a9126823f10cc2958304822f047c0a3411588a64172059d2991fc102866f582c08103068c0e640618ca23922016c0131bfd00960308575022a0ebc1e180b30c1a00941e881570eb220243fa80a1057e0d8409180a3005a0acc03181fd03be024c6f586bb032100b605183af06c20f5c15f853f0c1a00b43b487650b620acc21881df022e179c40684cc805b0d8415f83d7075e1eac01680810b66095410f40a180c20f0c0598115004a0f443ac88090fea055c2ba825d245e02840fe851700c509760918114804b097436f8025165909d63c0860709cd087e17f800104ea087a0e3c70909c50456059838880c3071c0308123245e107a030c0610669028662987b118a101860e380a10dbe0f0c1e885f1245e0e1c00c81fd00c203ac08a4387814248bc36f81fd014248bc36f83870b8e170c65043878be2439c40588350e5a03ac05083d107ce1bbc8b985330dea03dc030411589e2045219ac1c701421b7c059825da45e07aa0e3c1c7004a09740e38c8684bb02840e3c1c704ba1edc8c58caa84bb317c0e3c3f907860fec8c5860d05da227c39681c70f6e2acc62887c51eca03943a983351739071e306918b05da0f442f8862f15a22ee43e287091eca432c12e80e50ec60e1c2d881c722fa1c7440386ad0fd6199c3b092c48a6713c429943fba316183417686030f02179c0d087c50e123d942ae833e87f302cc8c58b230f6e2d021e1c3c317bd048e36f812287870f0c09186df245e1ca216cc2d905e50f0e051918b17da1edc60640b38ac602cc1e1809f0dbe1ca21e1c0b307862fb218ec0c501862eb2059c5630166) (ReplayFast.packedGroup 6 0x1aec0ea8ab083e3058c06381d50e4906ae0d581e1062506ae0d481df0e860a1436f81ab0e061acc40287f9107a48bc00d85c706e61ca20d5c7af07521b7c0d4816301be0ecc15c8351026206ac3fe883b05be1cc43ca85e102920fdc76241e190c21eb40f085f70e86085c1bb41e1a45e173208ac4550fc204543fb8e88831f063c5ce41ad8f9206b461e41cf8c6a10020e1c14f06ed0696390835d0cf5063e5c8873516c905a62ec8493085d058e0b187630192183a0b1c0c70186187209dc2610f6e0b02092c6870b1d0446230841f157d03fe098813515c103de2eb88d4813f3154047cc7b0f6631f2045d0bf0971012680d9021089a39aa023c3bb2425006e02381a300921ba424d808b03e2070c1df877f0bc61ce400d87ad0c0a3324257868d0e761d04383862301fe040c3cb81cf02760e5c1a192ad1f99012604581d505f9011e2b1801b0116023c092804901ee027c21a808b0bd21dfc0d181c90aaa450c24d8163008e122c38a886481ef022c02484350036023c09280f7004e122a07bc0f70116023c02388b481ef022c0248435011e17a41df843b0d56450a04fc08b0bd20efc8b88047193e22d40b48f548093022c04785e9050a07543d887ad0c0a068c2c883f90b16332443280951fee072c37081e109ee09ac922816b00920d94736408f81160754176401b811607540d185e7013e023c00d87810efe0bb204fc49309fe1ba413a82ec811f022c0ea87ad011e0d942f387b10c0a068c2c883f91b3207bc282838d09260bb40fd809e811f124c04581d5117e05ac04785910ad60bb4373809f8fe64a3a047c08b03aa070c11782ec81170a143d6808b011e22fc0b580e505f203dc117861f013e0eb408886c10df6025419080c509da12ca088d0e30ffe1fa4088865d0b89044604a8767018a13b408840f78f5a0ddc07b814f86ba15f207bc7ad02920be40f2808b0f0e04c437e874d07ee3dd2047c1e5037e0c4c04787670f5e022c0478743050a438c3fe883b0d360d447db81e507b21e1c07b858b0ac61eb4837855d0dfa1e8c27f861f0b06053c8c487530d8903de06290e30ffe1fa42768095022236ac208408f8f5e022c88a809f1fe6023c2f7876110021cb2047c1a501ee079414287af0f5a027c91787a3222a022c0df83f7011e02940c785d50439063e3af91c909e103de0f283d91dca181410087af0f5a027c0a4818f222a022c3c381a3086a03dc3cb874d0e320fd49358677072e16dc324872b0add069630281a5052205a414281e50f5e1eb404f8149031e48bc3d1808b037e068c21a855f0e3e07bc2e0821d82921dec10e42918402079491787a3013e1ebc04582850f5a06fc20984cb0b820a4430281a5834a45fa148c1490ef611dc10ec21d05221a142788301084d0a46012835d01260fdc71b421d8c261abc399850d0c1108060f287af0f5a027c0a4818f222a18140d186db03f614140f782ef098a080410e87170a71087621a87ad029207946c481a507b20fd469680a50592016c32342018e2e0cfa0c7c6050f06063c0fdc6e30c9616c20c7c5a90c0a068c20980e700a645bc30583f705a9027e2498605034608042a08537067e10f41dc859a8117027c3b4808b0a96187204fc08b0ece027c1c9876c813f022c142809f0186063a04fc08b013e063e35e854b0d6502ae09986f8813f027c3d6854b0dae44541d4813103561ffc41681e50dbe1dd4127826303f218ca04fc3a901161eb43b586fb026206ac3ff87fd105a20ec0f2809f0c05022e3d782f91fe6022c3b68285074a0c843ff87e90ff2174c062819b0ac602ac23a853f01ca063c0f281fb0d7e450c38b8f1283f7170c2e285b30eb6093c1f340ab8156063e15881e481570a141d283210ffa1fd409881e507b202ac072810b1dca053c0c7835106ba19e2055c563050a0ecc055408b850a3fcc17c85d3018a04c41d29241117e079444f80e501160ecc29f80ab89da0c843fc88310ba603142ce80930d2e183434285f307a6093c14881b3086a1bd43639273216d022e1d283210ff220c43ff85d3018a04c43c787751006177c35e83d3049e06cc8b9859d11de087417d828d0d9a1a1c04584a1057a0aec05581fa85f30c6c17c862e90071df43bd85de884f0e940cd824f018621043fc842690030d4440d47fb82920dac7b8423d847a38ac79d82351e6508f611e8e25046e388a11ec24304791fde3f084511d391fbe0bc80a88fdb003480592571cbd1f8622a811508ce113c745411588d611a408a445588aa4a04236845720a90d561aa8b7484470ed411147c5860a10fe18382bf06d10aae295811c82bf402411b85a2825f1f14155812f02bd10e621f84390b191f6e2ab847322511f6672e8e7f046e394a3e9c35f06ae30da3e7c4ad094a3ba476b82331ddd1f3680f9029094e3bca2cfc59f04411f260d6815516510d561af835516e11f1615587c508be111c74547c59cfe114c81b406780ce37e236ec4ad094a3bea31ec6310c79189e1cf86268ae7176c36e440f8ae6103a1eac3d525910f6e8f581c4850f05541a783db050d103e1ad8135081d184635681f906ed13c630381d50cf50c4e27882f983aa18420d9c3a9036609a211cc2f91a5a0c4c69782388f87076458947bf83b61f52074c5d901d2333a24ec49d01862ada3ded2b521562402031c1a300c5))))) (q (q (q (ReplayFast.packedGroup 6 0x389c71182331c49025604a801484d712742708ba281670ebc05986650d721c6c665863c82ff3acc7588ebd1d720c4411d8b7080c305fc15c8060827704ec5e4421386fa110a01bc03704d502461098091244e3aca0c1c06d1c85012600a806506d60294024417f80c222ec0bf81831c6d0b26350869500f10b0602480148327064c247801483ff136c1be851f03fd04160828be0857305f40c281811c790ab61c492668547156403c428f88820a3c27142918a0614ea147c68f00f1063e2ed87ac82cf19b489e416181d60ea4049859c82ab328c39a8c32825f1d3402f818f1ee9049e07f90be82431b8c2d8859b24650456308857c815f2a2454587b314d5025e3e983548123042c0848e0c809301247f28e6708a64062046c097002902062468115002901d63e68eef094a3bc200fc78703360f7c03a801f0026059c3234079891604bc00a407580ea124c37383bf05d217a40d187ad0efe01e43028577225e0bac267874e80f31eb41df82e903963fdc3c3819b067248b41df82e907be17a40d1877f010201e40e985bf225e1424090812706863e0c1cb834b054602ba03cc5ad00f20bac0da910680f31b9c40b40758dce1e1c0cd807502ce0584175886680eb1e1c0cd83df1dca15a43bf809080e70054052853480bb0edc046403382aa01e403a807700e601740098f411e723cfc78d868108a20acc10582cb1e521ea4019415580f201d403b80730026408c7a1900502aa078c3da82b3204e0294147844501d61e42147c20b098e3f2a0aacf9d0172078c38282f302aa1de2143c51d0b490a0e1d480c31fe222a42c98331104d089e8ff90ac83634364853409f8eba1b9c21888a30bb617ec2ba408f81d2104c3de8cd8802b005463e809f011e315204fc58b05060a3c63d8a73002a31f42c5809f177a076459382ad17e63cbc2b68807044e31b204fca7301860a3c63d83ad0baa005463e858b0bf6027c63681d9164e06c43fc908f22a63cbc07290e117e5027e2c5809f051e31ec539801518fa15b4143428f85220a3c56a429183b6162a147c01518fa162c53981d9164e176c2068bbd0dbe31b466287f9211e3cbc143c2b117e5027e0ec8b26802b158c04f8b27002a48bc62a409f8b16334c86185d90bfa1e0438488df062e431c3ef8506811f162c04f8ad5011e075c593408f8f36023c04f8ad509ea005204fc58b0f36023c3ae8bbd0792027c6368cbd06be2dfa04fc58b0f36023c3ae8bbd14e6030c1e483e9013e189c60e4015802a29ca141c1db15a9027e8c5809e84d7288c2708ac0806f0c7401b425d84ba0b9c51b4269945e292c521840f148909361268afb02b22bfa126c15702aa2db2055c0ab06be0d7437740ab8ca20d6c3514025804a02ac30d4199896212b47bb40ef90ca4b3c27c81e4802b066463680ef04d62fcc56a801521aa023a00ac58b002a1d744328c7d177a1b1c797839d018e201c41488a881df03bc8618c7c81df06fc1f481dd0f36162c1f4809f0eba2ef463680c7073a1dfc1e383bf10ca332436386e101de09341348829109a165c5bf40ef83420f742c5841b06f203bc60e809d06b619f409c419983322fcc1f492f11876162c1e387bb18fa027c8d9875d211e235c5de4199987605541f492f10b160f1c07581c1211e212c0cc8a83013e1d745de426b878e0e7c2e980c522aa1fe43f5908f109a2fcc07583eb24221322117cf9110d5089e3f586eb097614c204dc09b014a01e42434211857e0f5c16c4151875e15e209ac08b0dfa04d40a8873503b62bbc1d292190ff2423c10882b118190846797922f196d054609a86fd044e076c57041358972022c37e8135194208442c4822f17fe1eec170413581161cd437e84b904d630343dd8cb7081e32ac09a83c7050e454c07281510e1a0a0c8a183c3014a12d463d4287a11e212c1ac8b9c84d70f1c07583e3050e212c628908f22a6435465b415181161cd425c840f195605441ad80e50e1a0a0c8a183c31ada46f463d836b04a20254733422f8f66328c143889f188d089e65082110b12022c11384b9045e0ac45ff422f84d6328c37e808b194208442c482270972175426c87f9211e3cbc117426b81163284108858904d6089e2ea84d90fd621343d98ca3113e0d3c6234211994208441138ca1051e2b842ea82111946022c37e81d907aa0832147c2110dfa0a3c0ed84b8851f0b8465042118dfa022c65083a70f762ffc147875103b6075c108428f8dfa1eec5ff808b19420a3c25c83c505b90a3e65085d501161bf40ec8511041909ae91784b8842312e4106835b042108be0ec820c844f0b8425c408b98621bf404581db03ae12e41068a65045e4252045cac718621e2c612808b243208343fc908f044e48bc6198a651e5e0ac45ef42279862309437e85fb0972425411390d50a260082045c6fd03b2158c045422fa18643545ef81991825089e1e483c518663e2c5ef42179daa0fc411c87891de9078635e87690ed618cc0fc828e833707840cd876d042e1c140f283392201085e3b6819b044e165410e81e30672085c3a142278336079210ec0b906ed085e00d8059044e11c20d5c069117204920b1c4e102c61aca0cdc1e103561cf42f5856307361b5c2f887b50bbe0f3c40182b903aa1da41d2813103360acc35e419b8336030c127912483571eb415981aa8403) (ReplayFast.packedGroup 6 0x4cc762805f02f60bfc0a886ed1d9d04ce0c08187031a3afc764858511b903e615891dd0a4a02e40fb82b30076013427080df07ea0fdc0a38e0d1c0a017c0be82ff02a21bb470340bd8562475c05c80a50566013401d84e1011203e405e810501d62a3c57a824f01e21b1c66586cf16090416159804d0076138404480f905622d74082847b086a081c1ec40bd8566013401d84e10172022407c80df1d6a02f41c940f98f6a181c342815d0cf502f615980df110e0ac43618eb1026e0fdc90687170e323acc7558ebb1d72395432d844a81730acc01d804d09c2037c04980c1245e00ec15882b3009a037c27080b9012602f409981630e2e332c07c91d7020a10d41ec8160820b041486b4163856204dc07cc3f701f104de8eb84e308f633c2099c093056600ec02684e101be0ac438d8719018204cc8eb8566826744646658e131c32386c2528e0f08fe38541fb8e0d181e06140c5879f0f422c4c55e92cb181903e670682411c2d02f604982b30076013427080df017a030605283931c2502f6158803b009a0acc06f84e10172024c1fb80bd1c1a09041198e171c161c642a140bd89c21c2c8eb80bd1d6609041198eb90e223ac205ec1f709c203ac05e84e7110e1b0c549815b02a203e454a40bd910e1b0c59a815b02663b141198ec281730acc01d804d0f6a02e426383d101d602f411a80c115621c0c40287f9245e423c79785c68183093c0fc828d0c364a0c41940bd8f6a0acc05c84c701d6013401d84e1021e1f943f3908f0fd63cbc917862b198a171a026c1db0f5a070c0ed87ad0566075405e84c703ee0ac401d83b10f6a0fdc0d0804d018243748eb922f1c1a024c34286a30c1a093c1d18f2f0616008c403863305a60b442f48f130d8e20e2060c0eb07a206743d68eb31a6623b40bb8f151c4e05ec04981c10d0a1a8c42e8806809b1ed407582b30562031c3428093245e171c2fb83950726129c25680c11e7a389c241804d0fa20b2a060d1d719aa39c438b871b0dfe39cc727879d234e0cdc73b40bd85620acc01d81a903aa076c3da83f70f5a02f407580c10d0a1c0c049922f06ba171c2fb8f2f072a202c3f48823021e092c12384ad0d4a085411c82cb23ae3ed2060c1db0f6a0acc0d481d50f5a0fdc05e80eb00760ac406380c12306082c69783250a4a380c75581871d65030601d80c703b61ed415981a903aa1eb41fb80bd01d60ac40e18f2921ba3b5205ec20103e213c40d2809324963b540bb8e50807704dc01d813705661acc3018765049e024c91785e50efa0f4c0b181d50e4a06740758f2f0f5a201c40586fb10521f043f48823106a0d740fc83a304ca0aec15e810f0492092c12391730c9e030405e82190789058e35981630c3a04ee1d4868b043900ee0ed8adb03b2076c91782b3007604ec5c68bc91662024c0aec3a901d6043c26487e50b260cc201dc3f707ea07640ed82b30396176c665925d0d8e1b6438d803b04be173c0ae8f2f04ba2c2412781cc82bb201c3f58a55178900ee66586c7000a176c3bf80df0bf62294443815d0a5222f40528095059200ec03c8e4f09a213541fd8afd01d6380a12fcb35177e3cbc90482828397076c15981d903962a5c55180eb1e5e024c40587e9066a043a0e5c1cb178e2cbc5c580c301d60aa479741cb8396030c5e241cb8a621fe48478f2f1659058609d812302c22e345988bf9192a2b7404982f682c3303c0aac15515362ac45558af301d60eac049882f0f96043a0aac15517422f740b08b4482ab14c43ff87e9105a0eac5878fc716a5048e53d8a5b145a297c12f8a8c820b1ed444381db07de0fd415982b104d6037c91786170b0a04148d3877302460f646074123a45e1ed42fd82b30562001466586d90e2e1c6c9538637016e46d41e58b5c816f44bc05b81f2820b0fdc1fa87b503b2076c15982b1020a0afc2488123042104161f783f707ea1ed415881cb07b204140aa8c1083970014665866b1fee072c3a7833b0e4e42c416341058f6a076c0a482b3056209ac06f83d90e9a041476543d980220ac43da87c307ab00a440387eb03b60acc15883cf01260f941ea8bab07b247e21eac8070fd629541ea43e58562076c55e43d9805204cc5d483d590161fa440387eb0186353c7f88cc5021e30042e08bf701ca221c66c8717011d0f3e5ad8a9f1a9e2d1a1e6c1d907921b7c2ec82b30562076c4808cd907ee32047c486f50e2e1c6407384331c9e2e745548b5116b22c0c2ea87a687930acc15887be85bf0b7c04683ec878f1a6495b43c58dee14621e1c723096d0ee65cf87b317390eb629e90d0874b1114344439d888a44da1cdc44522a100562318014872f119400a439389da00521c6c45f00290de622e801486e311a400a436188b200521adc45700290d66229801486ab114400a4351889e005219ec44d00290ce622480148643111c00a431d885a005218dc46d00290c5e235801484a7119c00a413b84a604ea108c361042101c62288070813f13d404f41fb8c0207ea162c3e50fdd04962de837080d301a4092418f831e0b12189c38307990c462b987ac80e308dc03842fd8b361b2217dcc930f66324217cc35f17110ba660787b3181906667be81991d8d0b9e02c833d00210b8622d801485bf15ec00a42dd80b23c4c00842d9810201e42c28581084101ee03d8fd48573)) (q (ReplayFast.packedGroup 6 0x149407480331e1e431c38d8dff110e047c2b080c280cf00ec36f801100be338c40487f510161fa440387eb02ae008c025801905660ac41eb806707ee035466980d1017a0e3c187834081ab02ec95a810f0422024c06140d180ce00ec36f801100be338c40487f5100e1fac0ab8023009600640ec85d905660fdc6698615017a03e40748033218e273438b871b110e047c28383bd012a030c67788ab05ad02f62b88f211d5a3c6c08681911c4204ac36980a50012054424280c304823c92033c03b0dbe004402f8ce3100e1fac011804b0032076415982b104aa02f41fa83f711ba2234680806701a2334a033c5bb092a146c033926b0186024c15c40d1807600641fb80230096176436f82b300aa133485d871b0556418c0a880c395422d246a78b66817b095495a850a8173320495a80839fa6393a02fc05f01ca00ec00c85fb21921c5c1e68cce80bf00640ed805e80c705bc087405f809600ec00c81d90bb21b7c15982b1245e497424983f700aa017c1e480e90066431c38b871b110e047c1de8af91f12158202fc49300aa17ec864805f0e2e1c6457a8ccf1902418a019c03b0032176492e81d905660ac41e4803301d2431c38b84730779017e24980550bf6432437a87170e32333c640906315ee2c145478b0707a6236a02ac43322ce0a0485d404b87ee0b3401d801903b21764158804b00aa0f2429291dd03b617ec92e8ccf218e051438b83bd00fe11cc031858d0a520b542834055809600ec00c85d90566076c2fd925d2192240438b80e708e6023a025c03b00320acc0ec86df0562076c025404d801a00241ff8f288097124c2ec925d059a02742c2874d02920b540198cd91fc61c5c21840338faa1062012ccc11fc5008e0ed80198f5e1ed401d82b3004a07542f383b1003206f405d8033081603ac011809303f2043c3f2908f22a648bc2e340238f6a00940ea82b30f5e00cc205804b074e00ec2f3801907de0ec40de80d101aa0fdc1588685049e008c917860c804703ac1668f2f0046202c18082cf05a220d41b68f150a5a2372019c2b30f6a1ebc02583a7004a075401d85e700320fbc1d881bd01760fdc166856503520ac4019868509e2093c0758263104e423c4ad91530c1900ce049835d1ca201cc8eb81fc803300940ea87af059a0ac400c814b249a0acc02683f7006501360a787ae806723b40484019856600941d887af059a00ec2f3856503aa1ed40e183f7003200cc0758115001a3944794810d05e23b52019c67b098e069a00cc025009a1ebc166803b05660ec42f3856503aa0ac48eb8033098e00640044033804a0754924804d07ee1ebc166803b03861ed407580330e3606d47fa404d8f5e0b340528095009a1c6c0e183f71cde39ac12983791cda14ac733404d804a00ec0da8866804b15f401287af03f20acc356402580961ebc1d382cd0f6a00ec159926b001a017c02a8c810e16029469f804d06ba3d7c1ba8024809b181c342804d03e9017e08680930c0e1a140f58d4e80ab1ebc15983f71ca20d7416686070d0a01340618e35104a3822026c1310c0d012e159803b0dbe0ac435e86330f6a024c02581d50bce0ec42f580eb0f5a159436b835d03f20e8c02680bb037a0fdc18c814b027e22d4728404d821e43a4410404b8ed2030c09d403b85660ac401d804d01be138402581bf00aa1ed41fa83f70f5a020c02f92510386045476a4083843a13842e880830c0e1a14098824f0d9e06ca041c21d01260d7410b8e0d03f21c2c69f87c70401017e31986d706ba078202ac1d900970acc01d804d09c2037c158805f0172020c02a80f9245e02943618887030204140048d2f0512095c0e8804b075e332c385815b07ee44843148155039e0adc3be83d302fe03ac5478af50ba60ea42994055810602e402f82b30076013427080df056202f40a680550726042c09984331d5e14948ee888702b904ce1fb8075031a03cc2c381610a4a47740a3813280ab332c0068f030866015410786730cfe3c1202ac0551d8e0fdc0c38074829b02f404180b900be0acc01d804d09c2037c158871b029a003478084331bfe3bdc2928397110e05820a6c4e101be0e4c44381610a4a47746ff815c817b02e402f82b30076013427080df1c12384c21983931c1e12941fb8e191c1a1c6c6ff857f0326005c0098e050b0a05c40be8e0681070acc01d804d09c2037c04980bd0866020c15883f71c1a383c70984a51c321c6c70b807904763e247054083856602f421980b90076013427080df056234bc14482570096029429387d101060fdc38e809b05e61bd430b858500ea0d5c16e8be5163e0ff45db40bd8126017c159803b009a138406f8e0901f202f40a640f98562475a05ec05f056600ec02684e101be02e40498e090566037c0528009013a161490687dd1db902e602681de80bf48bc05c804d00760acc02f87b50c0e1a1433d860d0ba6488c7f8405f817a0acc01d804d09c2037c02f8393012a384a02fc0b903ee0acc01d804d09c2037c158888701f205841fb8e0d0302058c702805f02fa05440b98e0682c705248cb81628303161421a90d682c745ac7038211049905861fb80910302061c0c6816302163ab475581611d6d058e7638ed11e9605868cb858522d503e605c81f7056600ec02684e101be0ac429291dd01f205761fa83f7028e) (ReplayFast.packedGroup 6 0xa841de40a78032029c057408b8efe1d3467d8cc701fe022a0bec7850efe10520b7d25d0031058e3a6817308de15247d14161835e15247d2415fa15e0e920aec8a1116633ba0a6d0d3003104f60ed801880ef01dc7e9401980320a1209cc8f7002644aa055c7470785006600c80ab03c500ee01d85ab0b4504d61b8835105c239e2089c46f026a0832063ca3f0192287a05bc58524b902ae004801b03c90136334813e8077057c7e7401f8bae161c295851d0a524a2a00dc56303aa006c0eb801f05d9006e01d814d0036075c3b3401b83aa0dac0eb8285016e024c00d80ab21aa0bb41bb85e9077e12bc35688bd03f2031c0268e5114fe3b5205bc1d70af9006e0ea81d7016e19443518679069e212c41e801b02720dcc238863f0c1902de0eb801b03ae075409c828506c602ac08980b7033605643ac856302b9044e1578a530206089409e8090816f0a1404983630156469c05b85ed1f26396a05bc19b0f0e02ac3c980b7109620f42b187b302c21b2c08985c8829b075c00d4147828e05320b0c75902bb1ecc39b4155a09e1a7c834415189d603520a7c14f207e39ec1ad9032829f053c00a833d20a5053e74383391d2505360a69042810f134c3128086829b415c19e8e96809f14ec2df804f028244420a3c14706420d647404147a0720e347464145862e03e46b59070827f10fc1b5413b9c0a12b472041339c7e0d5471c412f826604bc1c683791cdd04ce80d8e6b072e409a097ce67062e4072091cfad071a3ea208cce9f06b2417a038c07120b23a6419e9044822f073c3f14115a0d20e34751410586f20e5c74b40f9871a0dc4825407180e240ec1ac8e8280e30e3403840f18222052425c8f7481d70d7c16f40e9875a1eaa06ad06720ae03847d7404b80963a8a068c393015d030e17d8c56817b1374341830c817311ec23c8e4e816f0f8c1f583a10dad02ce0a4812e81470df4389409b87722dd2047ce8506423a42041d04720b60cf474d40719d1e0c8474c406f86460c42030c3330e0205e202acb710eae2e7a01dc1d70f5900b60da8226804707cc3a7400980120a140ec8009050a015438b8ccb005a00ec44381db245e0acc15880610b0a008a030c0550e32002414282b124ba018447a91d70101018615882b300120a1402a8717199600ec0ed922f005a221c21a80239502048c52c80230052201c3f580a300de28aa02ac009050a00b444381db0562009409b805524ba33c41fb85a724e601fc8ee852523ce051c0b8806080ab0ac40168009050a009409b80550e3a0acc0ed803b149a037c44385fb0b0a11fc23c84e3016a0fdc46e92590a4a465c0c4878d18e61f3c53c405580760024142802d110e0ac402a866d0852076400985fb016a14942398cf080ab1c6c0048285056201c402a8cf10326026c0ec852480e3002414282b109c601e40ec91d680ab002414281d9005a10dc23d82b11f120024142871b0d8e00ec2fd81db056601c4272849900aa34b4337818f0de501c6016847b05623e2400482850e361b1c01d81db056614946ff805587ee29647278a41143e125c524403b805a002414285fb03b60acc15881d90232124c01d8717077a0c7c23990d28077176407480e708e62402016c009050a076c15982b1005a029424983f700aa00ec0388717199e02e45264071850a124c02a83bd1f12393c526403b8bb21c6c38c80e90a72023a016c009050a076c15980df005a1c6c526803b006629e2012c009004900ce04680a50066019c73d84ad1d01019e25384b11d2d00ce04680a50066384c02fc4a51c1d00ee016871900120a142fd82b10cce109400981d9240a02d2019c0a5011a3862016c009149a002414285fb05660ac4019871d014a017c321863b03b20fdc01d8f89005a15846ff866f0a4a188a02fc03300120a1438e80a50d8e0b942fd82b30562176c1d9800503b21b6430c803b07ee0fbc7c480b70ac218dc928843d0b5d00ee05a807900264202016cf89088600b42b0403380120a1438b8ccb1512002453c80330075012e74a84ad1c2d00ee159800914b100ce38b82b300120a140ed80df0d9e029401983351e060c5c70c40338d9e0234751402583b20a12011c285146628f451b824f0d9e076c0788a1c8013012c019800901ca008c01d80190bb20acc15885fb24ba45fc1fb847b0049012e019805f001203ac072803b00321b7c158922f0302020c5ae403380be002407580e50046012c01d80190dbe0acc15880b300660f3c5aa922f00ce432448087f916ba4ad4855908f236601c45f240b38bf60062041c3d5002100ce1fb80a500120394011803b00320acc15880258926019c8648055256a1c6404140098032002401d85d90bf218642c280950032002401d85d90bf218642c280a5013a008c249803319860092038c019007617642fc86190b0a02941fb83f5013a008c36f82b305620afc248863d045e02cc10880e100f1019e8648717199d002601d86df0022008c02f801903b2055c671880b0fd2019c0b983f507ee0fbc00480bb0792043c6958f1b031a02540c38f230b0e3c440279221022d0026158803b0032076402f86df0022055c033817307ee338c40387eb0566334c05e8f211d5a043471086d3014a00246cd847b0902121478c8f1f1e3a01c479240bd8046012c01d801903b2176436f82b30562))) (q (q (ReplayFast.packedGroup 6 0x3e0c219803506d60edc09f4035803e14ac0008f830866068420e80350a3a14a40d981b5034e0c1403282750079000600f841d006a06d40d9800110320dac032803d010a077201ec0a50136019c2b04001803e14ac28e852900020da408f8313076a0c0c1c78168806f06940744001803e14ac28e8529057e00dc1838001007900de1c0838302d1007e295851d0a5206cc0d38221003e0dac1b4813f114a49f4111838107060edc06f806900e6021c0618369034a05e401b827e810f1384060407386d202bc05381a502f200de91f85bf03ba135c186401f8366029400f8065044200d40da852b0a3a14a40d380370e3a03bc03988fb00d200fa039c1b3014a1c240274037814a0194110881f0cda00dc0338e4f009e1e045268095012243c426d803e80cf23ec01f808d013606947c58061015100fe7358e6906aa39ba01bc0a5037e0d0c01f8561011a01cc47d808f1cea383416d8036807f00fc5218a1f14f2031c3e3403f812a0fec7064035836a14ac29481b3014a199c35c87e30d1e1a546cf8035044244ac01f804f0e3603ba027c0c3013602bc1c9823e807f0dac1b4813f24fa49e4111824504aa48f415a403da5b610cc39f826d0b32077201ac41d03661ae490281f680633cac3f140178316230a00ac74d00ca006c7218e75000f055c1064003800e000c0a380151ad64a5c02981c0802b005404a8031034e00541ac835b20ce06d400181470a52001c8fa8f7d0a3a375401a80ef02fe005c2df817b1f5e199c0e08499225609540ba802503ea02ba018c0150006051c82b8371023214a40018147000e005482b8371023247d47bd8dc70cce00d40bf80ef002e3bf40868187204a0fdc057806106d1005e029912b252e0a1c26040159d2e00540018147000e3a341a8811919e600d400b8053252e0a1c0bf84c0802f070400ac003028e001c7468e9706a204648fa8e410cce08848958d6b1cb2005c0188053034e14a40da8e1905ba3a9c18e865f05b605fc0778015072604247168cdf00123934061815702b243140308b1a802b29e400a8a2b027a074425180ae802b079c09680c9017e145440a8202800f000c0038e8d1d2e0d547514007800e0c5c1ac9060800f41a41b090568007000c01e81050229000e01e80070006005474b82e1031e3a7a00ac03d000e000c00a838d031e419a003ccf3071a3752001c03d02de23a42048019009e0624034800311f6398c0f488f7003a00d40518e2d1c9a3a5c0d480871d4a0a2c16e852302a6386401f8109000d013e00188f7006a00f40b780a311d2102400c8693087206a4004871906d603d48cf8369009e450439f81dc800701a474b803d02de23a420480190d2600d42a986250aae126c75280031b3e00243ce806706d61ae43a280d181a2030a033c1890a46324c0338e1880d3025407b403d806a0354034803d0386006424981a9030a141c2a98214807b035401e80699bda36dc33386a6807b054401e904300d213547a4810b01ef02345264069807a054482180f901aa413c4748fab035200d4034835301ee05ec0438f7881ef0544821818f01f101a601a8138807b06a40a880d5006a00f403480f71ad641a41b881450273063c2a94069806a249409c81a720d216fc1b8851d20e100f6110815101aa1354269819f11f6249409c906900560dc483885291e623fec7a89075202241dc7bf8069212e00f20cfc5a702a2035421e816f01c206d47988d6b1efe05ec7d8415181aa3a04751866702a2108421281a7002623dc0de81b5033505463338cf3006a07040b48053249e14740e140d581aa3a040a88e9f04a63a5a0a8ccf30d4a00d40a8818f0c4a1c720a8ccf30d4a00d410b88fb1cc633cc01a82211e62249472c802b1c82069c294851d0352136c75385bf1c5a00f4269881103563a9206ac31704260234112815111f608741108f31124a069c294851d1efa05ec18b831b085600d46ea900d001a41b406a84db007a1a647a6881120d622e40cf421d806a08720a8c317063610ac01a81b50a9a05446ea816882a33cc4210863102a1089618b831b20cd08766ea8217842a14740b44215838205a4029924f0c6a18c4310850884270c5c821413386d601943fd8f6d06aa3daa047c1331c75020e041808f071a0d6481e402998d200a4591421186d60dfc1b4420f834e06147c6420b80ca0dac09742079c8e39141bc8e4a829f01fc10941358e3249cc0b740d9829e04d40a780d91cfa0c8474441f78d1e076a06cc14f06b20e3481a40b181b2037c05881f684033c3470d82431dc507f63f6823d0212042c70b8e09046e382a00cc7b9003107e685c8018816f02dc00c401f803e0062030c061003104de09b80188303060400c409f813e00620fbd167003107d6199801883e30b6400c41eb85ce00620f2d145003103de07b801882d305a400c41e38b3e00620f0c4c30031077e3aa801883b70ef400c41d99202006208dc11b0031075e44c8018813b027400c41d5910e0062002c005003107469668018839b336400c41cb99e200620e1ccd3003107066678018837f1d7400c41bd8bf200620dac581003106ce2c38018835f161400c41a98bf600620d3c5d7003106962fe8018833b17fc00c419b8c3200620c7c617003106362ee80188317176c00c41858bb200620bfc615003103fe00c85fb22fe) (ReplayFast.packedGroup 6 0xf7c8ec84170f060bf2045c1c30002021c24981a9030a10e40458019218e01bc13e808d086e02e41fb8f1706d20dac2d8911507ba43843c181dd052e02b4050408d830a124c04381c3000210e404580190352163421e81208117000490284730fb616340028f910aa615841c583f70421021e0438f8903520a72043c1d9054e076a042c48901b101fe004801c8063069c000819a803b030c2b18031018600740e3800b2186149489590cb21aa3d941c2837b0d220da410f80488063030c0d28563230e0074061800b21aa3d942ab8030803b030c03f8083003a0264071401d818601fc0418085034a461c00590d51eca0d242ab81ad003902160d2800b0e123d942b1871d230e420400987da8107020c2b190c30016071c384852521021c72041d0c3001601e40e38563062901fe0d2800b0ac6461c03f90d502e501fe04e889f231e108c89982a280e7064c492808080df0064140814c80db1414280858c80c32d0402f8b22807742fc09885a080730e0c2018306800f06bc032870b0a2e06cc926805908f61204242800b03ba0d0c0e8874d07320eec697809b000e475c14d806f0075001e3a6800b00d601cc003902b1dea0424057400f8c76190c3b7400b807248bc00590d506c9002e3848039245e01942b1800f034a046c86190d102f20b141bd871b056a09e43eb81bf0dca002c0f58163026e393c04880b30296074202dc369255d00e67b290c321aa48bc1b481a5007206bc02d90cb001e046c15a8279037e0dba01cd22f034a066c0c68656801f158c0d28d670d6e0184007922f012d003e0d28d670d6e01840058173218601b491783691f3e3e640ee818d033611fc2428f951c86196401c84a5073a1c6415a885b1f4209848ef400b816e003c005406d80da02dc004800a80db07ac0d28d670d6e0184036406b9f2a3b3c7cc8f9700d63c6a039c1131e8901be25c867d04190116330815f008901a611b8e0880ab393c1a3805480bf1ecc5a1405b839e4354795403f820e04240868e30807b12b402f403780de07e2017c02f06b20c5c6e1402f99de0d546704005800200bc7c88231000a00f401a85590aa205b40b2806900b606840c687f3027a01cc01f80af0726030c175803680e70004017805b027a1fcc01e809a80b700d4002816b00cd00fe74a800d0fda0904197803e809b384474381091c5100f6002889f006900160178001009a00140ba803c800b05fc0c7804d005e08c400085590aa2156c02d807f00e61fcc1558083004a00148c7909881071fcc3bf81dd06d2025c0d181c901220bbc0fc8547026501fe2ad800123a61bc47e481dd06d20e141bd81d1045e0d12039c001005e08c40c7855b00b60134039918f03c101ce01281c9015e0da404b809080b73e4421184210ce2004c8c7863123f600943788369009d0136000802f00a6493c31a84071f1a12f410780350ab607b4000802f1f22083c4738f8d097a014c927863101c2479440f80ef006a0134118805b0aaa01c60d080678012077202dc39107060c1c1b382d5217e016c09e8a65012a022a02dc367012e12e46d1404d8392079201ec1e1084500de0f781c10f0607ea017d10b005d00d6000858c805f000403c85590b1900761038123072e0c5c7d3400180120074017836b006a077439f92d9000206cc0528037005e0dac01a81dd0e7e02ec1db814106d20afc452834d003a06d402c817f0ae20c1c3a3919f0fc601843478083015e026c19f806901860e4c74385450f4900de017836b006a07741db8141003a06cc3498fb9233e013201ac02f06d200740da81b3006a23a43899140806b00748628035036600bc1b483df06d600740da811706fe07242794035805e0da41ef801d02fe23c40e9810324b100be00e8001036602940da802f11f60b24160919f0d72019404b807111a6198c104909f057e000c0a091cd0f1202c46338b9d099600cc17c402f8366007400080a5036a00bc1608065012e0afc01b803503b900de39f8141076e4b6417f403587be43dc8628116805f06cc00e8001014a06d40d386930d7218d446986630cd2039c463804e803b00040d980a5036a01e4105801d025e025c15f802f06f60f7c0ee873f028238bc13b82fe805f0afc47d8ea923dd00760d980a50002082c45281b500f223ec01a801d00d200da00ec1b3014a0004105807906d200741ef801b036a23ec0bf802f06fe07241e381cd09ca126c326814309d20bd402d91770e3900be1b483df034605fc0d981a7247e1a740a781d2803b00d40d980a50002082c03c81b5034e07740d08141003a00bc34e92f9245a053c274402f803a06cc00081dd006a06d40bf80a500f223ec10588a500d200dc161873f03420da401782b507ba0dfc277850302d24ab201bc15d013500be0a0873f03420afc03c81a7008e033c01b8747055e0c7c2dd84d509320a94147802f0656476201bc1a709d20a4403f80fd22c500760d980a50002082c0ee83b702821cfc0d0803506d20afc0da807911f605fc0d390ab078e1a64269801d002600dc1a5838b09a216fc09f8281050e09dc06e4037839e0cb4076922d0ca609643cc403586d206cc0528001041601e40bf81b521860f840bc827f0c8a1c3c05580bd03ba068439f8141076e04fc01b82051da5007e1af8a6a80030024294801f1146007c29585290002)) (q (ReplayFast.packedGroup 6 0x4c092863719921c9c86c81b100aa060c0b0810b1e8d004e1b580010016430c04d80570029000e006800100161c3486183090026138c23c8693240a1ae48cf80170cc6002402480028027003400581030012004c08080fb2186007c00e80ae803f0024878800b020607740068013020203ec000836906d60f7415f8655076e004404383070cca1d2414b841a803b077400e8065012e0afc32a83b70022096c314401d8612002c861809b00fe024c735871b01a239c423f84a51ccd004e01381dc8023063402e400d835200340049186801b002c38681030395002e0058563001a002c0ce80310022004c0df80ae80270044009800d0016006c5268a6b145629f494a80ea80270034008800b0036067408d8a6b149a28ac53e86a9003e0082006c01100ee004400680830ac6002a006c00b0ac6002c00d801100fe007404d8093033a0ad401280c10236004c385815b001a00a4015874d0b720ed4189829300ea12fc04b402b80fe0044005801b00560ed46a188591e6a025c03a402980220ad4005801b0dca09e40148305005701940298ec480533f643a6400d8016067408d801b0e16056c00882b504c2026c0d1836906d60f7c15f82cd076a0b8c18392750b724b5400686e504e2166c25f400d80fe00a477b81991dd600340218045046e143c038848501e500a603f802900e200ac11b80851dc100ae77684a51dd100a623e84850269004e005819d00fe006c008801d0136024c01280c102360ad4130806f0346384c65f8029059a0ed4015836907be12fc15f82e304e2382401e8e190cb612a4016813b027e010493a927b0e464b041018013102208b489a8e0b0696086c10c823703920e6c02581bb009900b6297811d1c3a45043c480e515de319c1cf84c88057004415a8029076a32fc0058e0d012e12fc14982710da200f2014c36b00ca3832012c011056a026c049807f0016006c8df80db04f609dc137827d005200941b58065005a39ac71b80d100760754088402980de026c1b48229238e4b9a012c00b003646fc0ce82bf097e16a46728cf3033612940008cdb0daa00e200ec0c50b4218b2008c0250017017c00580d700cd002e004805f24be0004005870900d600a438b87190022026c00e80af012600bc0f18e4f00561fb425680331c1601a4025403383ba0eec91c80d3258204fa017c03d04ee00ac3f684a50fb1004602f81dd0776497c000857100161c24023806b005208ac84e8f89045a01e4009840903c64b040ef81af0022026c017834d027e04ac1568b3514762cb427e85cb01260332017c0af0126222400a400b835200248c380090066002c035809b0052011c03e804f005e01ac01981af002200042b880090016017c0d490f103ba1c743eb83bb03a218e413882790256393c3f6874b06d20dac91d832d0a5e0074057826707821cbc04980e524ce13ec0318197166a129c25580ca809f00cc23c84e3009e02ec072806b035e0044004800b0136015c057810f0fca423c6718060809f00cc23f806b0012002c014871b0136013c02bc093015d013e03f803da52600f41f940338012497c02b804700be01ac0148001233e00d435c91ed0dca000c01985571eca0024024c01d015e034404a8e991cf61e24128403380be011c02b86b90dca19a431a91ed006a467c2a1806b005206a426f84e3016a16d403d80090352137c2de8d75006a0124019889f00b6432a019c01d0ee2026c02783270065015e014806d0102015c03c406d80be01ac0148f89013200d42ab8f6500121c7404d80d104f21fb202bc00124fe1c72023c05f005218c4383808900da0024046843d006a01cc0c981a7084a015c02381dc811b02040f8803481131c1c318802923e61ad48a484370a4a10a4000808080db06a4348869309be138c05a85b50a4a01ec895806c80ef06fc15a406b837e017e00482b4805306a405291d7013211ec8bf84e30e0e002401481bf006e05dc1b580068053029400591d70352026423d917f0012023c04680590112121427181e509361c1c03b802923a205dc03583bb0ae2017c02c83890bea027402c85f5038a20243fa8191032a04ac032809710b248b41a3409d869a0f6a014d1d7014a023c046800900b2026423d84e300ee06a48bf84850ae2002c0ee809d025600a41a682ad00bd00a604c91d7011e029423d84e300ee002424081a922fe077404e800b011a04ac02c84850ae20224014806b82ae017a014c059032201ac04d87f106be00a204ec0a503a2075c04e8521000d02760e881d706d6127a04cc00924bd023e38580a50302145a046c1af1ea9022e5cf835f18d1021e1398f66810b129476b40838032026a038c3870dba0552037c2e917d9017e5918b410106017a036c0350109014e09380f08053423c014403f820e00fc75e810b1c3d00be0ae840510c608d46c340198032068c038401983860004043808b03b601bc00c8715011a059c3368f910fda00bc0b4806d0c9100660e1800100de163404581d9010e124c0d48185082600640298a7f00124a847c888e7000a393c3f6836b005e05a42bb854f0c82084491c927c811b07640c290c714fe01e2037c08b03b6061407f808d011e01bc33a83291aba104a047c1db03b2021c0c287170e32104c53f8e4e811b06141fb836906d60ad415f80d70dd61c1c0ee841301ce) (q (ReplayFast.packedGroup 4 0x1c34004800d21860d0c04d871d053634b42b080071c9d004e007818d0342002c00280fb000600240068a7f0eee48dc7b1805100f2004c105843714fe06340d0800b0e1a0024861871d03720a7c14b829b1c9e026c0f9863680274ab418981ff2535003e0d0800b000a040407d870d000600241b580110caa0edc3bb871d00a20a5c09f817d02510016005870d00060024006800103521394271849b0872230438e800f006a001493f843d14a6082c0ee8037002219541db91bb05021f12007c1a900161c3400684e31182000c38e84e50012430c21b801303ba294c00a8037110a19bc0079215015e037c00590c303fa026a007c00300161c3400684e311821c740d484e5086e00240d78013002a00dc442866f2186003c06f8017012200fc19a808b01361e7410040178016430c057401581be00041b580650292024452c8a791456151c932401380161c340018009001a06bc02c84e3086e230438e8001087206a4272849b0b7a2324861801b002600441b580651a5a02441348e4f015e0a6414a8637077e07ca009c01b00161c342718437001a06bc001871d0352000421c84e50936002491c81b9255a03741408171002600dc8dd813f0d61004e00d800b0e1a002400681af00b2138c21b871d118206a427285bd2576430c1b580650f1a) (ReplayFast.packedGroup 2 0x590c30002006404f82b10135000600582af00160024002810303ba002c002810101f6000c00780130022001c192800b020249240c681a10e1a0024006800121861c740db829f052e0a6c727809b0dc2008c66440078016040407d80110206)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32230 : (runProg 6 (evenMask 217) (s32230,get4 s32230 0) p32230).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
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
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [12] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [12] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 51] [12] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h60 h64 h72 h76 h80 h84 h88 h103 h104 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32230 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3456,Z7559,(R u1 Z3 1)⟩,⟨Z907,Z4691,Z907,Z907⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5570,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6704,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u65 Z128 65),Z3679,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1140,(R (R (R Z4891 u60 60) u72 72) u124 124),Z1140,Z1140⟩,⟨Z1859,Z5797,Z1859,Z1859⟩,⟨(R u49 Z2579 49),Z6843,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3881,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1355,(R Z5203 u84 84),Z1355,Z1355⟩,⟨(R u109 Z2115 109),Z6030,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 Z2815 120),(R Z7010 u104 104),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u12 Z573 12),Z4331,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1487 93),(R Z5380 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2269,(R Z6420 u104 104),Z2269,Z2269⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7285,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3508,(R Z7697 u104 104),(R u65 Z26 65)⟩,⟨Z960,(R Z4754 u72 72),Z960,Z960⟩,⟨Z1759,(R (R Z5622 u60 60) u124 124),Z1759,Z1759⟩,⟨(R u49 Z2493 49),Z6732,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3733,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 Z1184 88),(R Z5075 u84 84),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1927,(R (R Z5850 u60 60) u124 124),Z1927,Z1927⟩,⟨(R u113 Z2617 113),Z6865,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4047 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1385,Z5262,Z1385,Z1385⟩,⟨Z2166,Z6082,Z2166,Z2166⟩,⟨(R u49 Z2895 49),(R Z7060 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4422,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1504 29),(R Z5417 u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2312 45),Z6516,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 Z3220 64),Z7349,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3589,(R Z7742 u104 104),(R u1 Z43 1)⟩,⟨Z1004,(R (R Z4785 u72 72) u84 84),Z1004,Z1004⟩,⟨(R u103 Z1810 103),(R (R Z5677 u60 60) u124 124),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2514 113),Z6759,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z259,Z3774,Z259,Z259⟩,⟨(R u93 Z1286 93),Z5118,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1968,Z5958,Z1968,Z1968⟩,⟨(R u113 Z2714 113),Z6903,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z504,Z4171,Z504,Z504⟩,⟨Z1407,(R (R Z5310 u60 60) u124 124),Z1407,Z1407⟩,⟨Z2197,Z6180,Z2197,Z2197⟩,⟨Z2989,(R Z7120 u104 104),Z2989,Z2989⟩⟩,⟨⟨(R Z745 u16 16),Z4535,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1553,Z5475,Z1553,Z1553⟩,⟨Z2329,Z6573,Z2329,Z2329⟩,⟨Z3321,Z7496,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3642,Z7782,(R u1 Z90 1)⟩,⟨Z1095,(R Z4829 u72 72),Z1095,Z1095⟩,⟨Z1832,Z5741,Z1832,Z1832⟩,⟨(R u49 Z2532 49),Z6812,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z298,Z3843,Z298,Z298⟩,⟨Z1332,(R (R Z5175 u60 60) u124 124),Z1332,Z1332⟩,⟨(R (R u103 Z2025 103) u104 104),Z5996,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u120 Z2771 120),Z6954,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z550,Z4247,Z550,Z550⟩,⟨Z1440,(R Z5345 u84 84),Z1440,Z1440⟩,⟨Z2233,Z6276,Z2233,Z2233⟩,⟨(R Z3024 u60 60),Z7205,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4595,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1592 93),Z5520,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2361 109),Z6633,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3385,Z7533,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3463,Z7585,(R u1 Z8 1)⟩,⟨Z929,Z4701,Z929,Z929⟩,⟨Z1712,Z5579,Z1712,Z1712⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6717,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z141,Z3696,Z141,Z141⟩,⟨Z1165,(R (R (R Z4901 u60 60) u72 72) u124 124),Z1165,Z1165⟩,⟨(R Z1866 u104 104),Z5806,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u49 Z2589 49),Z6849,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z357,(R Z3991 u72 72),Z357,Z357⟩,⟨Z1359,Z5213,Z1359,Z1359⟩,⟨Z2133,Z6052,Z2133,Z2133⟩,⟨(R u120 (R u103 Z2821 103) 120),Z7017,(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩⟩,⟨⟨(R u12 Z580 12),Z4350,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1491 93),(R (R (R Z5387 u60 60) u84 84) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2290 u76 76),Z6430,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u64 Z3169 64),Z7313,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3528,(R Z7707 u104 104),(R u65 Z30 65)⟩,⟨(R Z983 u84 84),(R Z4763 u72 72),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1763,Z5642,Z1763,Z1763⟩,⟨(R u49 Z2499 49),Z6739,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3741,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1194,(R (R (R Z5085 u60 60) u84 84) u124 124),Z1194,Z1194⟩,⟨Z1938,Z5856,Z1938,Z1938⟩,⟨(R (R Z2649 u56 56) u60 60),Z6876,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z455,Z4132,Z455,Z455⟩,⟨Z1391,Z5279,Z1391,Z1391⟩,⟨Z2176,Z6094,Z2176,Z2176⟩,⟨(R u113 Z2933 113),Z7084,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z671,(R (R Z4458 u60 60) u124 124),Z671,Z671⟩,⟨(R u29 Z1508 29),(R (R Z5428 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2316 109),(R Z6537 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3259 u128 128),Z7356,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3613,Z7748,(R u65 Z63 65)⟩,⟨(R Z1011 u24 24),(R (R Z4790 u72 72) u84 84),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1820,(R (R Z5695 u60 60) u124 124),Z1820,Z1820⟩,⟨(R u113 Z2519 113),Z6772,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z267,Z3797,Z267,Z267⟩,⟨(R u93 Z1299 93),Z5133,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z1972 u104 104),Z5966,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2742,Z6910,Z2742,Z2742⟩⟩,⟨⟨(R Z508 u76 76),Z4184,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1411,(R Z5314 u84 84),Z1411,Z1411⟩,⟨Z2211,Z6196,Z2211,Z2211⟩,⟨(R Z2993 u124 124),Z7132,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u80 Z755 80),Z4547,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1557 29),Z5480,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2333 45),Z6588,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3333,(R Z7514 u104 104),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3649,(R Z7803 u104 104),(R u1 Z100 1)⟩,⟨(R Z1119 u24 24),(R (R (R Z4846 u60 60) u72 72) u124 124),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1836,(R (R Z5751 u60 60) u124 124),Z1836,Z1836⟩,⟨(R u113 Z2552 113),Z6830,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z305,Z3853,Z305,Z305⟩,⟨Z1342,(R (R Z5184 u60 60) u124 124),Z1342,Z1342⟩,⟨(R u103 Z2029 103),Z6002,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u120 Z2775 120),Z6961,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z556,(R Z4254 u84 84),Z556,Z556⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R Z5353 u84 84),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨Z2238,Z6360,Z2238,Z2238⟩,⟨Z3043,Z7210,Z3043,Z3043⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4612 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1606,Z5536,Z1606,Z1606⟩,⟨(R u109 Z2365 109),Z6648,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3395,(R Z7540 u104 104),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3488,Z7618,(R u1 Z18 1)⟩,⟨(R Z933 u84 84),(R (R Z4723 u60 60) u124 124),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1735,Z5586,Z1735,Z1735⟩,⟨(R u64 Z2452 64),Z6722,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨(R u12 Z155 12),Z3712,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R Z1172 u24 24),Z5058,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1871,(R (R Z5814 u60 60) u124 124),Z1871,Z1871⟩,⟨(R u113 Z2603 113),Z6854,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4015 u72 72),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1369,Z5229,Z1369,Z1369⟩,⟨Z2156,Z6064,Z2156,Z2156⟩,⟨(R u103 Z2830 103),Z7037,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z4359 u60 60) u124 124),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1495 93),(R (R (R Z5400 u60 60) u84 84) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6496,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R Z3205 u128 128),Z7318,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3536,Z7725,Z35⟩,⟨Z988,(R Z4769 u72 72),Z988,Z988⟩,⟨Z1789,(R (R Z5650 u60 60) u124 124),Z1789,Z1789⟩,⟨(R u113 Z2506 113),Z6746,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3761,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u120 (R u88 Z1236 88) 120),(R (R Z5099 u60 60) u124 124),(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z1943,(R (R Z5866 u60 60) u124 124),Z1943,Z1943⟩,⟨(R (R Z2653 u56 56) u60 60),Z6888,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨(R u12 Z471 12),Z4147,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1395,Z5284,Z1395,Z1395⟩,⟨Z2182,Z6120,Z2182,Z2182⟩,⟨Z2946,Z7088,Z2946,Z2946⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4502 u60 60) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1529 93),Z5438,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2320 109),Z6543,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 Z3267 64),Z7383,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3617,Z7761,(R u65 Z67 65)⟩,⟨(R u29 Z1050 29),(R Z4799 u72 72),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1824,(R (R Z5705 u60 60) u124 124),Z1824,Z1824⟩,⟨(R u49 Z2524 49),Z6795,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z282,Z3813,Z282,Z282⟩,⟨Z1315,(R (R Z5145 u60 60) u124 124),Z1315,Z1315⟩,⟨(R Z1976 u104 104),Z5980,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2755 u56 56),(R Z6924 u104 104),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u12 Z513 12),Z4211,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u12 Z1416 12),(R (R (R Z5324 u60 60) u84 84) u124 124),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2219,Z6214,Z2219,Z2219⟩,⟨(R Z2998 u124 124),Z7158,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z767,Z4556,Z767,Z767⟩,⟨(R u29 Z1567 29),(R (R Z5496 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2337 45),(R Z6608 u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3357,Z7522,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3654,Z7818,(R u1 Z104 1)⟩,⟨(R u88 Z1125 88),(R Z4863 u72 72),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1843,(R (R Z5771 u60 60) u124 124),Z1843,Z1843⟩,⟨(R u113 Z2556 113),Z6834,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3857,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1346,(R (R Z5191 u60 60) u124 124),Z1346,Z1346⟩,⟨Z2048,Z6010,Z2048,Z2048⟩,⟨Z2780,(R Z6984 u104 104),Z2780,Z2780⟩⟩,⟨⟨(R Z560 u76 76),(R Z4278 u84 84),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1472 29),(R (R (R Z5360 u60 60) u84 84) u124 124),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2242,Z6378,Z2242,Z2242⟩,⟨(R Z3047 u124 124),Z7242,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4651,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u88 Z1643 88),Z5546,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u45 Z2386 45),Z6664,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3432,(R Z7544 u104 104),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3500,Z7688,(R u65 Z22 65)⟩,⟨Z942,(R (R Z4728 u60 60) u124 124),Z942,Z942⟩,⟨Z1751,(R (R Z5605 u60 60) u124 124),Z1751,Z1751⟩,⟨(R (R Z2482 u104 104) u128 128),Z6726,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩⟩,⟨⟨Z164,Z3719,Z164,Z164⟩,⟨(R u88 Z1179 88),Z5068,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5842,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2613 113),(R Z6860 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z406,(R (R (R Z4038 u60 60) u72 72) u124 124),Z406,Z406⟩,⟨Z1381,(R (R Z5244 u60 60) u124 124),Z1381,Z1381⟩,⟨Z2160,(R Z6072 u104 104),Z2160,Z2160⟩,⟨(R u120 (R u88 Z2873 88) 120),Z7055,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨Z618,(R (R Z4410 u60 60) u124 124),Z618,Z618⟩,⟨Z1500,(R Z5410 u84 84),Z1500,Z1500⟩,⟨(R u45 Z2302 45),Z6508,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3209,(R Z7345 u104 104),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3564,Z7736,(R u1 Z39 1)⟩,⟨Z997,(R Z4779 u72 72),Z997,Z997⟩,⟨(R u103 Z1798 103),Z5667,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2510 113),Z6755,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z244,Z3765,Z244,Z244⟩,⟨(R u29 Z1255 29),Z5109,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1949,(R Z5922 u104 104),Z1949,Z1949⟩,⟨(R (R Z2678 u84 84) u124 124),Z6895,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z491,Z4155,Z491,Z491⟩,⟨Z1402,Z5302,Z1402,Z1402⟩,⟨Z2186,Z6148,Z2186,Z2186⟩,⟨(R Z2970 u60 60),Z7096,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u80 Z711 80),Z4516,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1533 93),(R (R Z5461 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2324 109),Z6556,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3317,Z7492,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3633,(R Z7773 u104 104),(R u65 Z71 65)⟩,⟨(R u93 Z1077 93),(R (R (R Z4810 u60 60) u72 72) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1828,Z5723,Z1828,Z1828⟩,⟨(R u49 Z2528 49),Z6801,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3824,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1323,Z5160,Z1323,Z1323⟩,⟨(R u103 Z2020 103),Z5990,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u120 Z2762 120),Z6950,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u12 Z522 12),Z4235,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1424,(R (R (R Z5337 u60 60) u84 84) u124 124),Z1424,Z1424⟩,⟨Z2224,Z6256,Z2224,Z2224⟩,⟨(R Z3020 u60 60),(R Z7180 u104 104),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u80 Z813 80),Z4583,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1582 93),(R (R Z5506 u60 60) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2357 109),(R Z6620 u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3373,Z7526,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3672,Z7835,(R u65 Z118 65)⟩,⟨(R u88 Z1134 88),(R (R (R Z4873 u60 60) u72 72) u124 124),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1852,Z5782,Z1852,Z1852⟩,⟨Z2575,Z6839,Z2575,Z2575⟩⟩,⟨⟨(R u103 Z341 103),Z3874,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1350,(R Z5195 u84 84),Z1350,Z1350⟩,⟨(R (R Z2055 u39 39) u56 56),Z6018,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R (R Z2808 u39 39) u56 56),Z6994,(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩⟩,⟨⟨Z564,(R (R (R Z4302 u60 60) u84 84) u124 124),Z564,Z564⟩,⟨(R u29 Z1483 29),(R Z5375 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u12 Z2255 12),Z6406,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3105,Z7252,Z3105,Z3105⟩⟩,⟨⟨Z894,Z4667,Z894,Z894⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5558,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2409 109),Z6681,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3451,Z7550,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3458,(R Z7580 u104 104),(R u1 Z4 1)⟩,⟨Z908,(R (R Z4698 u60 60) u124 124),Z908,Z908⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5574 u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2420 109),Z6713,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u65 Z129 65),Z3689,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1146,(R Z4893 u72 72),Z1146,Z1146⟩,⟨Z1860,(R (R Z5799 u60 60) u124 124),Z1860,Z1860⟩,⟨(R u49 Z2586 49),Z6845,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u103 Z346 103),(R Z3979 u72 72),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1356,(R (R (R Z5205 u60 60) u84 84) u124 124),Z1356,Z1356⟩,⟨(R u109 Z2116 109),Z6032,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 (R u103 Z2816 103) 120),(R Z7011 u104 104),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨(R u12 Z574 12),Z4332,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1488 93),(R Z5381 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2270,Z6424,Z2270,Z2270⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7310,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3512,Z7699,(R u65 Z27 65)⟩,⟨Z962,(R Z4755 u72 72),Z962,Z962⟩,⟨Z1760,Z5633,Z1760,Z1760⟩,⟨(R u49 Z2494 49),Z6734,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3735,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1186,(R Z5079 u84 84),Z1186,Z1186⟩,⟨Z1930,(R (R Z5851 u60 60) u124 124),Z1930,Z1930⟩,⟨Z2626,Z6869,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z446 65),Z4123,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1388,(R (R Z5265 u60 60) u124 124),Z1388,Z1388⟩,⟨Z2171,Z6084,Z2171,Z2171⟩,⟨(R u113 Z2921 113),Z7061,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4426,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1505 29),Z5422,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2313 109),Z6524,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3228,Z7350,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3591,(R Z7743 u104 104),(R u1 Z44 1)⟩,⟨Z1005,(R (R Z4786 u72 72) u84 84),Z1005,Z1005⟩,⟨Z1815,Z5687,Z1815,Z1815⟩,⟨(R u113 Z2515 113),Z6768,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z261,Z3793,Z261,Z261⟩,⟨(R u93 Z1287 93),Z5121,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1969,Z5960,Z1969,Z1969⟩,⟨(R u113 Z2720 113),Z6904,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z505,(R (R Z4178 u60 60) u124 124),Z505,Z505⟩,⟨Z1408,(R (R Z5311 u60 60) u124 124),Z1408,Z1408⟩,⟨Z2198,Z6190,Z2198,Z2198⟩,⟨Z2990,Z7122,Z2990,Z2990⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4542 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1554 29),Z5476,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2330 45),Z6580,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3325,Z7498,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3644,Z7789,(R u1 Z91 1)⟩,⟨(R Z1116 u24 24),(R Z4831 u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1833,Z5742,Z1833,Z1833⟩,⟨(R u113 Z2549 113),Z6813,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3845,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1335,Z5177,Z1335,Z1335⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z5998 u104 104),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u120 Z2772 120),Z6955,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z551,Z4250,Z551,Z551⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5347 u84 84),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2235,Z6350,Z2235,Z2235⟩,⟨Z3037,Z7206,Z3037,Z3037⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4601,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1593 93),Z5527,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2362 109),Z6634,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3390,Z7534,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3464,(R Z7606 u104 104),(R u1 Z11 1)⟩,⟨(R Z930 u84 84),Z4703,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1723,Z5580,Z1723,Z1723⟩,⟨(R u109 Z2424 109),Z6718,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u12 Z146 12),Z3707,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1167,(R (R (R Z4902 u60 60) u72 72) u124 124),Z1167,Z1167⟩,⟨(R Z1867 u104 104),(R (R Z5808 u60 60) u124 124),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u49 Z2590 49),Z6850,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z360,(R Z3992 u72 72),Z360,Z360⟩,⟨Z1360,Z5217,Z1360,Z1360⟩,⟨Z2136,Z6060,Z2136,Z2136⟩,⟨(R u120 Z2822 120),Z7022,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u12 Z581 12),Z4351,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1492 93),(R Z5388 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6432,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u64 Z3171 64),Z7314,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3530,(R Z7709 u104 104),(R u65 Z31 65)⟩,⟨(R Z984 u84 84),(R (R (R Z4765 u60 60) u72 72) u124 124),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1765,(R (R Z5644 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u49 Z2500 49),Z6742,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z218,Z3756,Z218,Z218⟩,⟨Z1200,(R Z5087 u84 84),Z1200,Z1200⟩,⟨Z1939,(R (R Z5860 u60 60) u124 124),Z1939,Z1939⟩,⟨(R (R Z2650 u56 56) u60 60),Z6884,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z459,Z4138,Z459,Z459⟩,⟨Z1392,Z5280,Z1392,Z1392⟩,⟨Z2177,Z6108,Z2177,Z2177⟩,⟨(R u113 Z2934 113),Z7085,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4459 u60 60) u124 124),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1509 29),Z5429,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2317 109),(R Z6538 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3260 u128 128),Z7357,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3614,Z7749,(R u65 Z64 65)⟩,⟨(R Z1015 u24 24),(R (R Z4792 u72 72) u84 84),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1821,(R (R Z5699 u60 60) u124 124),Z1821,Z1821⟩,⟨(R u113 Z2521 113),Z6773,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z268,Z3799,Z268,Z268⟩,⟨Z1304,Z5141,Z1304,Z1304⟩,⟨(R Z1973 u104 104),Z5974,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2743,Z6914,Z2743,Z2743⟩⟩,⟨⟨(R Z509 u76 76),Z4187,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1412,(R Z5317 u84 84),Z1412,Z1412⟩,⟨Z2212,(R Z6204 u104 104),Z2212,Z2212⟩,⟨(R Z2994 u124 124),(R Z7145 u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u80 Z756 80),Z4551,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1564 29),Z5489,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2334 45),Z6592,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3337,Z7516,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3651,(R Z7808 u104 104),(R u1 Z101 1)⟩,⟨(R Z1121 u24 24),(R (R (R Z4856 u60 60) u72 72) u124 124),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1837,Z5754,Z1837,Z1837⟩,⟨(R u113 Z2553 113),(R Z6831 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z308,Z3854,Z308,Z308⟩,⟨Z1343,Z5185,Z1343,Z1343⟩,⟨Z2041,Z6004,Z2041,Z2041⟩,⟨(R u120 Z2776 120),(R Z6963 u104 104),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z557,(R Z4270 u84 84),Z557,Z557⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R Z5354 u84 84),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨Z2239,(R Z6370 u104 104),Z2239,Z2239⟩,⟨Z3044,Z7239,Z3044,Z3044⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4615,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5537,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2382,Z6654,Z2382,Z2382⟩,⟨Z3397,(R Z7541 u104 104),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3489,Z7619,(R u65 Z19 65)⟩,⟨Z934,(R (R Z4724 u60 60) u124 124),Z934,Z934⟩,⟨Z1736,(R (R Z5595 u60 60) u124 124),Z1736,Z1736⟩,⟨(R Z2457 u16 16),(R Z6723 u104 104),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u12 Z158 12),Z3715,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R Z1173 u24 24),Z5060,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5815 u60 60) u124 124),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2604 113),(R Z6856 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4016 u72 72),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1370,(R (R Z5232 u60 60) u124 124),Z1370,Z1370⟩,⟨Z2157,Z6065,Z2157,Z2157⟩,⟨(R u103 Z2833 103),Z7039,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4366,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1496 93),(R (R (R Z5405 u60 60) u84 84) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2297 45),Z6500,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3206 u128 128),Z7321,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3538,(R Z7733 u104 104),(R u1 Z36 1)⟩,⟨Z991,(R Z4770 u72 72),Z991,Z991⟩,⟨(R Z1791 u39 39),(R (R Z5651 u60 60) u124 124),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2507 113),Z6748,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3762,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u120 (R u88 Z1242 88) 120),Z5100,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z1945,(R (R Z5867 u60 60) u124 124),Z1945,Z1945⟩,⟨(R (R Z2654 u56 56) u60 60),Z6890,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨(R u12 Z472 12),Z4151,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1396,Z5292,Z1396,Z1396⟩,⟨Z2183,Z6127,Z2183,Z2183⟩,⟨Z2952,Z7089,Z2952,Z2952⟩⟩,⟨⟨Z696,(R (R Z4503 u60 60) u124 124),Z696,Z696⟩,⟨(R u93 Z1530 93),(R (R Z5440 u60 60) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2321 109),Z6548,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 Z3268 64),Z7390,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3618,(R Z7769 u104 104),(R u65 Z68 65)⟩,⟨(R u29 Z1051 29),(R Z4800 u72 72),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1825,(R (R Z5706 u60 60) u124 124),Z1825,Z1825⟩,⟨(R u49 Z2525 49),Z6796,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z290,Z3818,Z290,Z290⟩,⟨Z1316,Z5146,Z1316,Z1316⟩,⟨(R u103 Z2015 103),Z5986,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2756 u56 56),Z6946,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u12 Z516 12),Z4215,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1418,(R Z5326 u84 84),Z1418,Z1418⟩,⟨Z2220,Z6216,Z2220,Z2220⟩,⟨Z2999,Z7165,Z2999,Z2999⟩⟩,⟨⟨Z776,Z4563,Z776,Z776⟩,⟨(R u29 Z1568 29),(R (R Z5500 u60 60) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2338 45),(R Z6610 u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3359,(R Z7523 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3656,Z7825,(R u65 Z115 65)⟩,⟨Z1127,(R (R (R Z4865 u60 60) u72 72) u124 124),Z1127,Z1127⟩,⟨Z1846,(R (R Z5776 u60 60) u124 124),Z1846,Z1846⟩,⟨(R u113 Z2557 113),Z6835,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z324 u39 39),Z3861,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1347,Z5192,Z1347,Z1347⟩,⟨(R Z2052 u39 39),Z6012,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2785,Z6987,Z2785,Z2785⟩⟩,⟨⟨(R Z561 u76 76),(R Z4280 u84 84),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1473 29),(R Z5368 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u12 Z2246 12),Z6380,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z3048 u124 124),Z7243,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4662 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u80 Z1644 80),(R (R Z5548 u60 60) u124 124),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u45 Z2394 45),Z6674,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3433,Z7546,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3501,(R Z7689 u104 104),(R u65 Z23 65)⟩,⟨Z943,Z4731,Z943,Z943⟩,⟨Z1753,Z5612,Z1753,Z1753⟩,⟨(R u49 Z2490 49),Z6727,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3721,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u88 Z1180 88),Z5072,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5844 u60 60) u124 124),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2614 113),(R Z6861 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4039 u60 60) u72 72) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1382,Z5249,Z1382,Z1382⟩,⟨Z2162,Z6073,Z2162,Z2162⟩,⟨(R u120 (R u88 Z2879 88) 120),Z7057,(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4411 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1501 29),(R Z5411 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2303 45),Z6510,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3211,Z7346,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3566,Z7738,(R u1 Z40 1)⟩,⟨Z998,(R (R (R Z4781 u60 60) u72 72) u124 124),Z998,Z998⟩,⟨Z1799,(R (R Z5669 u60 60) u124 124),Z1799,Z1799⟩,⟨(R u113 Z2511 113),(R Z6756 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z247,Z3767,Z247,Z247⟩,⟨(R u29 Z1260 29),Z5110,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1956,Z5935,Z1956,Z1956⟩,⟨(R u49 Z2682 49),Z6896,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z492,Z4162,Z492,Z492⟩,⟨Z1403,(R (R Z5304 u60 60) u124 124),Z1403,Z1403⟩,⟨Z2187,Z6150,Z2187,Z2187⟩,⟨Z2978,Z7101,Z2978,Z2978⟩⟩,⟨⟨Z714,Z4519,Z714,Z714⟩,⟨(R u93 Z1534 93),Z5468,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2325 109),Z6560,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3318,(R Z7493 u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z87,Z3635,(R Z7774 u104 104),Z87⟩,⟨(R u93 Z1082 93),(R Z4812 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1829,(R (R Z5735 u60 60) u124 124),Z1829,Z1829⟩,⟨(R u49 Z2529 49),Z6807,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3825,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1327,(R (R Z5162 u60 60) u124 124),Z1327,Z1327⟩,⟨(R u103 Z2021 103),Z5992,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u120 Z2763 120),(R Z6951 u104 104),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z528,Z4236,Z528,Z528⟩,⟨(R u12 Z1425 12),(R Z5338 u84 84),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2225,(R Z6264 u104 104),Z2225,Z2225⟩,⟨(R Z3021 u60 60),Z7181,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u80 Z819 80),Z4584,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1583 93),(R (R Z5507 u60 60) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2358 109),(R Z6624 u104 104),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3375,Z7527,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3674,Z7844,(R u65 Z125 65)⟩,⟨(R u88 Z1135 88),(R Z4875 u72 72),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1853,(R (R Z5786 u60 60) u124 124),Z1853,Z1853⟩,⟨(R u49 Z2576 49),(R Z6840 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3875,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1351,(R Z5196 u84 84),Z1351,Z1351⟩,⟨Z2083,Z6020,Z2083,Z2083⟩,⟨(R (R Z2810 u39 39) u56 56),Z6995,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u12 Z567 12),(R (R (R Z4304 u60 60) u84 84) u124 124),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1484 93),(R Z5376 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u12 Z2257 12),Z6408,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7260,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z900,Z4671,Z900,Z900⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5566,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6682,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3452,Z7552,Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3460,Z7582,(R u1 Z6 1)⟩,⟨Z927,(R (R Z4699 u60 60) u124 124),Z927,Z927⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5576,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2421 109),Z6714,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u65 Z130 65),Z3690,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1148,(R (R (R Z4895 u60 60) u72 72) u124 124),Z1148,Z1148⟩,⟨Z1864,Z5800,Z1864,Z1864⟩,⟨(R u49 Z2587 49),Z6846,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z347 u72 72),(R Z3980 u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1357,(R Z5206 u84 84),Z1357,Z1357⟩,⟨(R u109 Z2121 109),Z6036,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2818 120),(R Z7013 u104 104),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u12 Z575 12),Z4334,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1489 93),(R Z5383 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2273,Z6426,Z2273,Z2273⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7311,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3514,Z7700,(R u65 Z28 65)⟩,⟨Z980,(R Z4758 u72 72),Z980,Z980⟩,⟨Z1761,(R (R Z5635 u60 60) u124 124),Z1761,Z1761⟩,⟨(R u49 Z2496 49),Z6735,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3737,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1190,(R Z5081 u84 84),Z1190,Z1190⟩,⟨Z1936,(R (R Z5854 u60 60) u124 124),Z1936,Z1936⟩,⟨Z2628,Z6874,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z447 65),Z4130,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1389,Z5271,Z1389,Z1389⟩,⟨Z2174,Z6086,Z2174,Z2174⟩,⟨(R u113 Z2927 113),Z7062,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4442,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1506 29),Z5425,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2314 109),Z6533,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3229,Z7351,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3594,(R Z7745 u104 104),(R u1 Z45 1)⟩,⟨Z1009,(R (R Z4788 u72 72) u84 84),Z1009,Z1009⟩,⟨Z1818,Z5688,Z1818,Z1818⟩,⟨(R u113 Z2516 113),Z6769,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z262,Z3794,Z262,Z262⟩,⟨(R u93 Z1292 93),Z5122,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1970,Z5962,Z1970,Z1970⟩,⟨Z2731,Z6906,Z2731,Z2731⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4179 u60 60) u124 124),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1409,Z5312,Z1409,Z1409⟩,⟨Z2209,Z6192,Z2209,Z2209⟩,⟨Z2991,Z7125,Z2991,Z2991⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4543 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1555 29),(R (R Z5478 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2331 45),Z6582,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3326,Z7512,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3645,(R Z7797 u104 104),(R u1 Z92 1)⟩,⟨(R Z1117 u24 24),(R (R (R Z4835 u60 60) u72 72) u124 124),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1834,(R (R Z5744 u60 60) u124 124),Z1834,Z1834⟩,⟨(R u113 Z2550 113),Z6814,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z300,Z3848,Z300,Z300⟩,⟨Z1336,(R (R Z5180 u60 60) u124 124),Z1336,Z1336⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6000 u104 104),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u120 Z2773 120),Z6956,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z554,Z4251,Z554,Z554⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R (R Z5349 u60 60) u84 84) u124 124),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2236,Z6352,Z2236,Z2236⟩,⟨Z3038,(R Z7207 u104 104),Z3038,Z3038⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4603,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1594 93),(R (R Z5529 u60 60) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2363 109),Z6636,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3392,Z7536,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3465,(R Z7607 u104 104),(R u1 Z12 1)⟩,⟨(R Z931 u84 84),Z4707,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1733,(R (R Z5584 u60 60) u124 124),Z1733,Z1733⟩,⟨Z2435,Z6720,Z2435,Z2435⟩⟩,⟨⟨(R u12 Z149 12),Z3708,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R Z1169 u24 24),(R Z4903 u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z1869 u104 104),Z5809,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u49 Z2591 49),Z6851,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z366,(R Z4007 u72 72),Z366,Z366⟩,⟨Z1362,(R (R Z5219 u60 60) u124 124),Z1362,Z1362⟩,⟨Z2150,Z6061,Z2150,Z2150⟩,⟨(R u120 (R u103 Z2823 103) 120),Z7023,(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨(R u12 Z585 12),Z4352,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1493 93),(R Z5389 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2292 u76 76) u124 124),Z6440,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3176,Z7315,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3531,Z7718,(R u65 Z32 65)⟩,⟨(R Z985 u84 84),(R Z4767 u72 72),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1774,Z5645,Z1774,Z1774⟩,⟨(R u49 Z2502 49),Z6743,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3758,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1229 88),Z5088,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1940,(R (R Z5861 u60 60) u124 124),Z1940,Z1940⟩,⟨(R Z2651 u56 56),Z6885,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u12 Z460 12),Z4139,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1393,(R (R Z5282 u60 60) u124 124),Z1393,Z1393⟩,⟨Z2178,Z6114,Z2178,Z2178⟩,⟨(R u113 Z2939 113),Z7086,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z693 u16 16),Z4470,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1510 29),Z5434,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2318 109),(R Z6540 u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3261 u128 128),(R Z7371 u104 104),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3615,Z7750,(R u65 Z65 65)⟩,⟨Z1042,(R (R (R (R Z4796 u60 60) u72 72) u84 84) u124 124),Z1042,Z1042⟩,⟨Z1822,Z5700,Z1822,Z1822⟩,⟨Z2522,Z6774,Z2522,Z2522⟩⟩,⟨⟨Z269,Z3800,Z269,Z269⟩,⟨Z1307,Z5142,Z1307,Z1307⟩,⟨(R Z1974 u104 104),Z5976,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2744,Z6918,Z2744,Z2744⟩⟩,⟨⟨(R Z511 u76 76),Z4203,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1413,(R Z5318 u84 84),Z1413,Z1413⟩,⟨Z2217,Z6207,Z2217,Z2217⟩,⟨(R Z2995 u124 124),(R Z7147 u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u80 Z757 80),Z4554,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1565 29),(R (R Z5491 u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2335 45),Z6596,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3351,Z7517,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3652,(R Z7809 u104 104),(R u1 Z102 1)⟩,⟨(R u88 Z1122 88),(R Z4859 u72 72),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1838,(R (R Z5758 u60 60) u124 124),Z1838,Z1838⟩,⟨(R u113 Z2554 113),Z6832,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z314,Z3855,Z314,Z314⟩,⟨Z1344,Z5186,Z1344,Z1344⟩,⟨Z2043,Z6006,Z2043,Z2043⟩,⟨Z2777,Z6966,Z2777,Z2777⟩⟩,⟨⟨Z558,(R Z4276 u84 84),Z558,Z558⟩,⟨(R u29 Z1469 29),(R Z5357 u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2240,(R Z6372 u104 104),Z2240,Z2240⟩,⟨Z3045,(R Z7240 u104 104),Z3045,Z3045⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4618,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u88 Z1637 88),(R (R Z5539 u60 60) u124 124),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u45 Z2383 45),Z6656,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3399,(R Z7542 u104 104),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3495,Z7620,(R u65 Z20 65)⟩,⟨Z936,(R (R Z4726 u60 60) u124 124),Z936,Z936⟩,⟨Z1749,Z5601,Z1749,Z1749⟩,⟨(R u80 Z2468 80),Z6724,(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨(R u12 Z159 12),Z3716,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u88 Z1175 88),Z5061,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u109 Z1905 109),Z5816,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2605 113),(R Z6857 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4023 u72 72),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1374,Z5241,Z1374,Z1374⟩,⟨Z2158,Z6068,Z2158,Z2158⟩,⟨(R u120 Z2867 120),Z7042,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4379,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1498 93),(R Z5407 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2298 45),(R Z6504 u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3207 u128 128),Z7343,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3540,Z7734,(R u1 Z37 1)⟩,⟨Z992,(R Z4772 u72 72),Z992,Z992⟩,⟨(R u103 Z1796 103),Z5658,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2508 113),Z6750,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3763,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),Z5101,(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,⟨Z1946,Z5868,Z1946,Z1946⟩,⟨(R u120 Z2660 120),(R Z6893 u104 104),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u12 Z475 12),Z4152,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1400,(R (R Z5295 u60 60) u124 124),Z1400,Z1400⟩,⟨Z2184,Z6132,Z2184,Z2184⟩,⟨Z2965,Z7090,Z2965,Z2965⟩⟩,⟨⟨(R u80 Z708 80),Z4510,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1531 93),Z5449,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2322 109),Z6550,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 Z3274 64),Z7490,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3620,(R Z7770 u104 104),(R u65 Z69 65)⟩,⟨(R u93 Z1070 93),(R Z4803 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1826,(R (R Z5714 u60 60) u124 124),Z1826,Z1826⟩,⟨(R u49 Z2526 49),(R Z6798 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z291,Z3821,Z291,Z291⟩,⟨Z1321,(R (R Z5154 u60 60) u124 124),Z1321,Z1321⟩,⟨(R u103 Z2016 103),Z5988,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2757 u56 56),Z6948,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u12 Z518 12),Z4216,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u12 Z1419 12),(R Z5327 u84 84),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2222,Z6224,Z2222,Z2222⟩,⟨Z3015,Z7174,Z3015,Z3015⟩⟩,⟨⟨(R u80 Z806 80),Z4567,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1569 29),Z5501,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2339 45),(R Z6612 u104 104),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3366,Z7524,Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3658,Z7833,(R u65 Z116 65)⟩,⟨(R u88 Z1132 88),(R Z4869 u72 72),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1847,Z5778,Z1847,Z1847⟩,⟨(R u113 Z2558 113),Z6836,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z325 u39 39),Z3866,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1348,(R Z5193 u84 84),Z1348,Z1348⟩,⟨(R (R Z2053 u39 39) u56 56),Z6014,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨Z2787,Z6989,Z2787,Z2787⟩⟩,⟨⟨(R Z562 u76 76),(R Z4288 u84 84),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1476 29),(R (R (R Z5370 u60 60) u84 84) u124 124),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u12 Z2249 12),Z6382,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z3049 u124 124),Z7245,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4663 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u88 (R u80 Z1646 80) 88),(R (R Z5556 u60 60) u124 124),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u45 Z2395 45),Z6676,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3434,Z7547,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3505,Z7691,(R u65 Z24 65)⟩,⟨Z958,(R Z4751 u72 72),Z958,Z958⟩,⟨Z1755,(R (R Z5614 u60 60) u124 124),Z1755,Z1755⟩,⟨(R u49 Z2491 49),Z6728,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3724,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u88 Z1181 88),(R Z5073 u84 84),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1924,Z5845,Z1924,Z1924⟩,⟨(R u113 Z2615 113),Z6863,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4040 u60 60) u72 72) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1383,Z5253,Z1383,Z1383⟩,⟨Z2164,Z6075,Z2164,Z2164⟩,⟨(R (R u120 (R Z2887 u104 104) 120) u128 128),Z7058,(R (R u120 (R Z2887 u104 104) 120) u128 128),(R (R u120 (R Z2887 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4415,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1502 29),(R (R (R Z5415 u60 60) u84 84) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2304 45),Z6512,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u64 Z3216 64),Z7347,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3572,Z7739,(R u1 Z41 1)⟩,⟨Z999,(R Z4782 u72 72),Z999,Z999⟩,⟨(R u103 Z1808 103),Z5674,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2512 113),Z6757,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z250,Z3769,Z250,Z250⟩,⟨(R u29 Z1261 29),(R (R Z5112 u60 60) u124 124),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1957,Z5954,Z1957,Z1957⟩,⟨(R u113 Z2708 113),Z6899,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z502,Z4163,Z502,Z502⟩,⟨Z1404,Z5305,Z1404,Z1404⟩,⟨Z2188,Z6152,Z2188,Z2188⟩,⟨Z2979,Z7118,Z2979,Z2979⟩⟩,⟨⟨Z722,Z4527,Z722,Z722⟩,⟨(R u93 Z1535 93),(R (R Z5470 u60 60) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2326 109),Z6564,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3319,Z7494,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z88,Z3639,Z7776,Z88⟩,⟨(R u93 Z1083 93),(R (R (R Z4823 u60 60) u72 72) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1830,Z5738,Z1830,Z1830⟩,⟨(R u49 Z2530 49),Z6808,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3830,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1328,Z5164,Z1328,Z1328⟩,⟨(R u103 Z2022 103),Z5993,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u120 Z2764 120),Z6952,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z531,(R (R Z4242 u60 60) u124 124),Z531,Z531⟩,⟨(R u12 Z1427 12),(R Z5339 u84 84),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2229,Z6270,Z2229,Z2229⟩,⟨(R Z3022 u60 60),Z7183,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4587,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1590 93),Z5508,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2359 109),Z6629,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3382,(R Z7531 u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3675,Z7846,(R u65 Z126 65)⟩,⟨(R u88 Z1137 88),(R (R (R Z4886 u60 60) u72 72) u124 124),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1854,(R (R Z5787 u60 60) u124 124),Z1854,Z1854⟩,⟨(R u49 Z2577 49),Z6841,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z343,Z3876,Z343,Z343⟩,⟨Z1353,(R Z5199 u84 84),Z1353,Z1353⟩,⟨(R u45 Z2084 45),Z6022,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2812 u39 39) u56 56),Z7004,(R (R Z2812 u39 39) u56 56),(R (R Z2812 u39 39) u56 56)⟩⟩,⟨⟨(R u12 Z568 12),(R Z4306 u84 84),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1485 93),(R Z5377 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u12 Z2260 12),Z6412,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7267 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z901,(R (R Z4682 u60 60) u124 124),Z901,Z901⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5567,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2411 109),Z6683,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3454,Z7553,Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3462,Z7583,(R u1 Z7 1)⟩,⟨Z928,(R (R Z4700 u60 60) u124 124),Z928,Z928⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5578 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6715,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z139,Z3691,Z139,Z139⟩,⟨Z1160,(R Z4896 u72 72),Z1160,Z1160⟩,⟨(R Z1865 u104 104),(R (R Z5804 u60 60) u124 124),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u49 Z2588 49),(R Z6848 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z354,(R Z3983 u72 72),Z354,Z354⟩,⟨Z1358,(R Z5207 u84 84),Z1358,Z1358⟩,⟨(R u109 Z2122 109),Z6048,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 (R u103 Z2819 103) 120),(R Z7014 u104 104),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨(R u12 Z579 12),Z4335,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1490 93),(R Z5385 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2279,Z6428,Z2279,Z2279⟩,⟨Z3158,(R Z7312 u104 104),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3527,(R Z7706 u104 104),(R u65 Z29 65)⟩,⟨Z982,(R Z4761 u72 72),Z982,Z982⟩,⟨Z1762,(R (R Z5640 u60 60) u124 124),Z1762,Z1762⟩,⟨(R u49 Z2497 49),Z6737,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z194,Z3739,Z194,Z194⟩,⟨Z1193,(R Z5083 u84 84),Z1193,Z1193⟩,⟨Z1937,Z5855,Z1937,Z1937⟩,⟨Z2644,Z6875,Z2644,Z2644⟩⟩,⟨⟨(R u65 Z452 65),Z4131,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1390,(R (R Z5274 u60 60) u124 124),Z1390,Z1390⟩,⟨Z2175,Z6092,Z2175,Z2175⟩,⟨(R u113 Z2928 113),Z7082,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4451,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1507 29),Z5426,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2315 109),Z6536,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3258 u128 128),(R Z7354 u104 104),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3595,(R Z7746 u104 104),(R u65 Z62 65)⟩,⟨(R Z1010 u24 24),(R (R Z4789 u72 72) u84 84),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1819,(R (R Z5690 u60 60) u124 124),Z1819,Z1819⟩,⟨(R u113 Z2517 113),(R Z6771 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z263,Z3795,Z263,Z263⟩,⟨(R u93 Z1293 93),(R (R Z5124 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z1971 u104 104),Z5964,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2734,(R Z6909 u104 104),Z2734,Z2734⟩⟩,⟨⟨(R Z507 u76 76),Z4183,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1410,(R Z5313 u84 84),Z1410,Z1410⟩,⟨Z2210,Z6193,Z2210,Z2210⟩,⟨Z2992,Z7126,Z2992,Z2992⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4544 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1556 29),Z5479,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2332 45),Z6584,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3327,Z7513,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3647,(R Z7798 u104 104),(R u1 Z99 1)⟩,⟨(R Z1118 u24 24),(R Z4844 u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1835,(R (R Z5750 u60 60) u124 124),Z1835,Z1835⟩,⟨(R u113 Z2551 113),Z6829,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z303,Z3850,Z303,Z303⟩,⟨Z1341,Z5182,Z1341,Z1341⟩,⟨(R (R u103 Z2028 103) u104 104),Z6001,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u120 Z2774 120),Z6960,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z555,(R Z4253 u84 84),Z555,Z555⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R Z5350 u84 84),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨Z2237,Z6358,Z2237,Z2237⟩,⟨Z3042,Z7209,Z3042,Z3042⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4611 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1595 93),Z5531,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2364 109),Z6644,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3393,(R Z7539 u104 104),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3467,(R Z7608 u104 104),(R u1 Z14 1)⟩,⟨(R Z932 u84 84),(R (R Z4722 u60 60) u124 124),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1734,(R (R Z5585 u60 60) u124 124),Z1734,Z1734⟩,⟨(R u64 Z2449 64),Z6721,(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨(R u12 Z152 12),Z3710,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R Z1170 u24 24),(R Z5057 u84 84),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z1870 u104 104),Z5810,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2602 113),Z6853,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4012 u72 72),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1368,Z5221,Z1368,Z1368⟩,⟨Z2151,Z6062,Z2151,Z2151⟩,⟨(R u103 Z2827 103),Z7029,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z4358 u60 60) u124 124),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1494 93),(R Z5398 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6444,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3183,Z7316,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3533,Z7720,(R u65 Z34 65)⟩,⟨(R Z986 u84 84),(R (R Z4768 u72 72) u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1788 u39 39),Z5646,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2505 49),Z6745,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3759,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u120 (R u88 Z1231 88) 120),Z5096,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z1941,Z5862,Z1941,Z1941⟩,⟨(R Z2652 u60 60),Z6887,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u12 Z463 12),Z4143,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1394,Z5283,Z1394,Z1394⟩,⟨Z2180,Z6116,Z2180,Z2180⟩,⟨Z2942,(R Z7087 u104 104),Z2942,Z2942⟩⟩,⟨⟨(R Z694 u16 16),Z4471,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1527 93),Z5437,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2319 109),Z6541,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3263,(R Z7372 u104 104),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3616,Z7754,(R u65 Z66 65)⟩,⟨(R u29 Z1044 29),(R (R Z4797 u72 72) u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1823,Z5701,Z1823,Z1823⟩,⟨(R u49 Z2523 49),Z6793,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z281,Z3811,Z281,Z281⟩,⟨Z1309,Z5143,Z1309,Z1309⟩,⟨Z1975,Z5978,Z1975,Z1975⟩,⟨Z2754,Z6921,Z2754,Z2754⟩⟩,⟨⟨Z512,Z4207,Z512,Z512⟩,⟨Z1414,(R Z5322 u84 84),Z1414,Z1414⟩,⟨Z2218,Z6210,Z2218,Z2218⟩,⟨(R Z2996 u124 124),(R Z7150 u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u80 Z758 80),Z4555,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1566 29),Z5494,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2336 45),(R Z6604 u104 104),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3352,Z7519,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3653,(R Z7810 u104 104),(R u1 Z103 1)⟩,⟨(R u88 Z1124 88),(R Z4862 u72 72),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1840,Z5760,Z1840,Z1840⟩,⟨(R u113 Z2555 113),Z6833,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3856,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1345,(R (R Z5190 u60 60) u124 124),Z1345,Z1345⟩,⟨Z2045,Z6008,Z2045,Z2045⟩,⟨Z2778,Z6982,Z2778,Z2778⟩⟩,⟨⟨(R Z559 u76 76),(R Z4277 u84 84),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1470 29),(R Z5358 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2241,Z6374,Z2241,Z2241⟩,⟨(R Z3046 u124 124),Z7241,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4619,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u88 (R u80 Z1640 80) 88),Z5541,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u45 Z2385 45),Z6660,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3427,(R Z7543 u104 104),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3498,Z7625,(R u65 Z21 65)⟩,⟨Z941,(R (R Z4727 u60 60) u124 124),Z941,Z941⟩,⟨Z1750,Z5603,Z1750,Z1750⟩,⟨(R u80 Z2474 80),Z6725,(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨(R u12 Z161 12),Z3718,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u88 Z1177 88),Z5064,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u109 Z1906 109),(R (R Z5840 u60 60) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2612 113),(R Z6858 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4031 u72 72),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1380,Z5242,Z1380,Z1380⟩,⟨Z2159,(R Z6070 u104 104),Z2159,Z2159⟩,⟨(R u120 (R u88 Z2870 88) 120),Z7054,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4384,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1499 93),(R (R (R Z5409 u60 60) u84 84) u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2299 45),Z6506,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3208 u128 128),Z7344,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3542,Z7735,(R u1 Z38 1)⟩,⟨Z993,(R Z4775 u72 72),Z993,Z993⟩,⟨(R u103 Z1797 103),(R (R Z5660 u60 60) u124 124),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2509 113),Z6753,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3764,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1254,Z5106,Z1254,Z1254⟩,⟨Z1948,(R (R Z5872 u60 60) u124 124),Z1948,Z1948⟩,⟨(R u120 Z2666 120),Z6894,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z478,Z4154,Z478,Z478⟩,⟨Z1401,(R (R Z5300 u60 60) u124 124),Z1401,Z1401⟩,⟨Z2185,(R Z6138 u104 104),Z2185,Z2185⟩,⟨(R Z2968 u60 60),Z7093,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u80 Z709 80),Z4515,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1532 93),(R (R Z5451 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2323 109),Z6552,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 Z3280 64),Z7491,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3632,(R Z7771 u104 104),(R u65 Z70 65)⟩,⟨(R u93 Z1076 93),(R Z4806 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1827,(R (R Z5722 u60 60) u124 124),Z1827,Z1827⟩,⟨(R u49 Z2527 49),Z6800,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z293,Z3823,Z293,Z293⟩,⟨Z1322,Z5159,Z1322,Z1322⟩,⟨(R u103 Z2019 103),Z5989,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2760 u56 56),Z6949,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R u12 Z519 12),Z4231,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u12 Z1421 12),(R Z5335 u84 84),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2223,Z6250,Z2223,Z2223⟩,⟨Z3018,Z7177,Z3018,Z3018⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4579 u60 60) u124 124),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1580 93),Z5502,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2356 109),(R Z6616 u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3372,Z7525,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3671,Z7834,(R u65 Z117 65)⟩,⟨(R u88 Z1133 88),(R Z4871 u72 72),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1848,(R (R Z5780 u60 60) u124 124),Z1848,Z1848⟩,⟨Z2574,Z6837,Z2574,Z2574⟩⟩,⟨⟨Z340,Z3868,Z340,Z340⟩,⟨Z1349,(R Z5194 u84 84),Z1349,Z1349⟩,⟨(R (R Z2054 u39 39) u56 56),Z6016,(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨Z2802,(R Z6993 u104 104),Z2802,Z2802⟩⟩,⟨⟨(R Z563 u76 76),(R Z4294 u84 84),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1477 29),(R Z5373 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u12 Z2251 12),Z6392,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z3050 u124 124),(R Z7249 u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z883,Z4666,Z883,Z883⟩,⟨(R u88 (R u80 Z1649 80) 88),Z5557,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u45 Z2398 45),Z6680,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3436,Z7548,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3506,Z7692,(R u65 Z25 65)⟩,⟨Z959,(R (R Z4752 u72 72) u84 84),Z959,Z959⟩,⟨Z1756,Z5620,Z1756,Z1756⟩,⟨(R u49 Z2492 49),Z6729,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3729,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u88 Z1182 88),(R Z5074 u84 84),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1925,Z5846,Z1925,Z1925⟩,⟨(R u113 Z2616 113),Z6864,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4043 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1384,(R (R Z5255 u60 60) u124 124),Z1384,Z1384⟩,⟨Z2165,Z6080,Z2165,Z2165⟩,⟨Z2893,Z7059,Z2893,Z2893⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4419,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1503 29),(R (R (R Z5416 u60 60) u84 84) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2306 45),Z6514,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u64 Z3219 64),Z7348,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3575,(R Z7741 u104 104),(R u1 Z42 1)⟩,⟨Z1003,(R (R Z4784 u72 72) u84 84),Z1003,Z1003⟩,⟨(R u103 Z1809 103),Z5675,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2513 113),Z6758,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z256,Z3773,Z256,Z256⟩,⟨(R u93 Z1281 93),Z5116,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1967,Z5956,Z1967,Z1967⟩,⟨(R u113 Z2713 113),Z6901,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z503,Z4167,Z503,Z503⟩,⟨Z1406,Z5306,Z1406,Z1406⟩,⟨Z2189,Z6178,Z2189,Z2189⟩,⟨Z2982,Z7119,Z2982,Z2982⟩⟩,⟨⟨Z724,Z4531,Z724,Z724⟩,⟨(R u93 Z1536 93),Z5474,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2328 109),(R Z6572 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3320,Z7495,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3641,Z7777,(R u1 Z89 1)⟩,⟨Z1091,(R Z4825 u72 72),Z1091,Z1091⟩,⟨Z1831,(R (R Z5740 u60 60) u124 124),Z1831,Z1831⟩,⟨(R u49 Z2531 49),(R Z6810 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3842,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1330,Z5173,Z1330,Z1330⟩,⟨(R (R u103 Z2024 103) u104 104),Z5994,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2768,Z6953,Z2768,Z2768⟩⟩,⟨⟨Z538,(R (R Z4243 u60 60) u124 124),Z538,Z538⟩,⟨(R u12 Z1430 12),(R Z5342 u84 84),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨Z2230,Z6274,Z2230,Z2230⟩,⟨(R Z3023 u60 60),Z7204,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4588,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1591 93),(R (R Z5518 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2360 109),Z6632,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3384,Z7532,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3677,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1138,(R Z4889 u72 72),Z1138,Z1138⟩,⟨Z1858,Z5788,Z1858,Z1858⟩,⟨(R u49 Z2578 49),Z6842,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3877,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1354,(R Z5202 u84 84),Z1354,Z1354⟩,⟨(R u109 Z2110 109),Z6024,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2813 u39 39),(R Z7009 u104 104),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u12 Z569 12),(R Z4310 u84 84),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1486 93),(R (R (R Z5379 u60 60) u84 84) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2263 u60 60),Z6416,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7278,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z906,(R (R Z4683 u60 60) u124 124),Z906,Z906⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5569 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2412 109),Z6684,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3455,Z7554,Z3455,Z3455⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32230 ok32230)
