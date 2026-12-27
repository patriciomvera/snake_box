import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s35574 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 972868784883105830) (lf 57349)) (node (lf 57727649128485) (lf 1080976068271767619) (lf 57727649128485) (lf 57727649128485)) (node (lf 15369674957) (lf 7822320301741961707564) (lf 15369674957) (lf 15369674957)) (node (lf 1876069) (lf 138001057775664) (lf 1876069) (lf 1876069))) (node (node (lf 1188989886728839172) (lf 3473723) (lf 1099008059235991632) (lf 1188989886728839172)) (node (lf 34637770711055) (lf 109962437656616) (lf 34637770711055) (lf 34637770711055)) (node (lf 14832738445) (lf 9298113881832055013440) (lf 14832738445) (lf 14832738445)) (node (lf 68726792478797) (lf 1130533263338471512) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 46732801187861) (lf 3187075) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424759972) (lf 116561655005256) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426781003799) (lf 698139315498287116) (lf 65426781003799) (lf 65426781003799)) (node (lf 7584194641) (lf 1062924286098538504) (lf 7584194641) (lf 7584194641))) (node (node (lf 15101075615) (lf 819744752982736926) (lf 15101075615) (lf 15101075615)) (node (lf 1564843) (lf 7896071241543333707806) (lf 1564843) (lf 1564843)) (node (lf 2056395) (lf 747682760361295894) (lf 2056395) (lf 2056395)) (node (lf 7986815065) (lf 6789140491931134230550) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 1335435) (lf 3277079) (lf 1071957873766367280) (lf 1335435)) (node (lf 128104447385737) (lf 1135024762163740739) (lf 128104447385737) (lf 128104447385737)) (node (lf 98531217821732469624815622) (lf 7379517380278345973806) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876133) (lf 135250333057072) (lf 1876133) (lf 1876133))) (node (node (lf 1155085) (lf 3457357) (lf 1155085) (lf 1155085)) (node (lf 35737416622125) (lf 117659287601196) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750412361) (lf 9371954907919625748556) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057823917) (lf 1099008061853302892) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 47832446984211) (lf 11543273516) (lf 47832446984211) (lf 47832446984211)) (node (lf 93696104730989123407757334) (lf 16107044942) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804250415255) (lf 1130531059214909452) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577896691) (lf 828739301008605196) (lf 16577896691) (lf 16577896691))) (node (node (lf 88255274378863047984037892) (lf 900814494413422636) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8389107765) (lf 8264916056523206393896) (lf 8389107765) (lf 8389107765)) (node (lf 16980386013) (lf 1130534358420930582) (lf 16980386013) (lf 16980386013)) (node (lf 2089211) (lf 9003083047152732979222) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1155205) (lf 3260709) (lf 8781541992974418231352) (lf 1155205)) (node (lf 8633859947400709554314) (lf 98966515908636) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259986953) (lf 1144009971320078382) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577847527) (lf 1130538758749208632) (lf 16577847527) (lf 16577847527))) (node (node (lf 13758734477) (lf 3424599) (lf 13758734477) (lf 13758734477)) (node (lf 16308953267) (lf 139649654702126) (lf 16308953267) (lf 16308953267)) (node (lf 16309199059) (lf 127553751703656) (lf 16309199059) (lf 16309199059)) (node (lf 69826572574799) (lf 8707529810309797806088) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 963870386419851398) (lf 1335374) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 9076653869361651925142) (lf 139654083887216) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973401673) (lf 828747553117241358) (lf 5973401673) (lf 5973401673)) (node (lf 1135041812513980628) (lf 738668407435853838) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 30239724199943) (lf 864790088998453300) (lf 30239724199943) (lf 30239724199943)) (node (lf 4362592311) (lf 8265042157312772997160) (lf 4362592311) (lf 4362592311)) (node (lf 15101321431) (lf 972867689868099620) (lf 15101321431) (lf 15101321431)) (node (lf 1148555360443678942) (lf 1098968476816900132) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 10134560903) (lf 3211569) (lf 8560262136579375169606) (lf 10134560903)) (node (lf 130304812884133) (lf 100066161770526) (lf 130304812884133) (lf 130304812884133)) (node (lf 1663051) (lf 8855301946572114755638) (lf 1663051) (lf 1663051)) (node (lf 132506789159081) (lf 1130538759688732742) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 11745353871) (lf 3178857) (lf 11745353871) (lf 11745353871)) (node (lf 93091568025198314593222676) (lf 116560447045686) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16443416787) (lf 1130512367248523272) (lf 16443416787) (lf 16443416787)) (node (lf 1080995317913796782) (lf 8707610875103090622472) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12684861581) (lf 774708756574732316) (lf 12684861581) (lf 12684861581)) (node (lf 106115288719529) (lf 9298077833243826683932) (lf 106115288719529) (lf 106115288719529)) (node (lf 1007709) (lf 747682760227078164) (lf 1007709) (lf 1007709)) (node (lf 140204310323383) (lf 8781623034677966864398) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 8486285992611741450374) (lf 1008911880586788928) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17114325151) (lf 9372026945722454507560) (lf 17114325151) (lf 17114325151)) (node (lf 827427) (lf 137999850012710) (lf 827427) (lf 827427)) (node (lf 1024065) (lf 1062939679261327396) (lf 1024065) (lf 1024065))))) (node (node (node (node (lf 548869) (lf 3260681) (lf 8560118003799113007142) (lf 548869)) (node (lf 31339370061833) (lf 117653516173379) (lf 31339370061833) (lf 31339370061833)) (node (lf 116561924391044) (lf 9298077842039919706156) (lf 116561924391044) (lf 116561924391044)) (node (lf 7852630117) (lf 16844980272) (lf 7852630117) (lf 7852630117))) (node (node (lf 13490004101) (lf 3350935) (lf 9076843038133824847960) (lf 13490004101)) (node (lf 96218744414351) (lf 123156577386536) (lf 96218744414351) (lf 96218744414351)) (node (lf 52232238784583) (lf 9298167925027583557696) (lf 52232238784583) (lf 52232238784583)) (node (lf 68726792233005) (lf 1108004265991782488) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117110136283283) (lf 3539325) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424645268) (lf 138551887888456) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103366625961301253300994070) (lf 747682759690207244) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7584161841) (lf 9003074032256896827400) (lf 7584161841) (lf 7584161841))) (node (node (lf 123158188507292) (lf 954849988058832926) (lf 123158188507292) (lf 123158188507292)) (node (lf 1466523) (lf 963857187447881758) (lf 1466523) (lf 1466523)) (node (lf 6510321749) (lf 828747553654112278) (lf 6510321749) (lf 6510321749)) (node (lf 958553) (lf 8560027923010472411158) (lf 958553) (lf 958553)))) (node (node (node (lf 872488965) (lf 3473693) (lf 127550328799280) (lf 872488965)) (node (lf 1044928033423917192) (lf 1135030259721961539) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 127007083520135) (lf 8855256906177794457646) (lf 127007083520135) (lf 127007083520135)) (node (lf 7047274567) (lf 101165472284728) (lf 7047274567) (lf 7047274567))) (node (node (lf 9887797112474035109892) (lf 3457359) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 35737416605737) (lf 139649520484396) (lf 35737416605737) (lf 35737416605737)) (node (lf 62127843418185) (lf 1135024762163740750) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104127590605) (lf 1108015258960576620) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10256777044238822162438) (lf 12080021539) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105015777091735) (lf 123159530176596) (lf 105015777091735) (lf 105015777091735)) (node (lf 122609976533143) (lf 1098963530625744908) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577880243) (lf 7305739392490930634764) (lf 16577880243) (lf 16577880243))) (node (node (lf 125905692598437) (lf 1008900880973979692) (lf 125905692598437) (lf 125905692598437)) (node (lf 95509714830349899516968988) (lf 783718699374067752) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 16980353229) (lf 1130538756467507222) (lf 16980353229) (lf 16980353229)) (node (lf 8389566525) (lf 747687703466000420) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 1105927) (lf 3227943) (lf 1062950674377605176) (lf 1105927)) (node (lf 26941055082509) (lf 112160655638556) (lf 26941055082509) (lf 26941055082509)) (node (lf 57730333745161) (lf 9371954891426951331886) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577781927) (lf 1130522267014070342) (lf 16577781927) (lf 16577781927))) (node (node (lf 1171471) (lf 3391835) (lf 1171471) (lf 1171471)) (node (lf 31339638579237) (lf 112162266251316) (lf 31339638579237) (lf 31339638579237)) (node (lf 16309182611) (lf 698136016694919176) (lf 16309182611) (lf 16309182611)) (node (lf 69826438094895) (lf 6125057697579801018376) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 253979) (lf 14362632278) (lf 253979) (lf 253979)) (node (lf 1515577) (lf 8855148809891132719132) (lf 1515577) (lf 1515577)) (node (lf 123709622509781) (lf 85221681266702) (lf 123709622509781) (lf 123709622509781)) (node (lf 1135041811574325428) (lf 7969732108252646506510) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 88859811120682653817520134) (lf 1135006070465912884) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4228309023) (lf 9371864816135868874792) (lf 4228309023) (lf 4228309023)) (node (lf 14967038111) (lf 1130531060825522212) (lf 14967038111) (lf 14967038111)) (node (lf 9408965512754617893054) (lf 7969822192339821985828) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11208351879) (lf 3391797) (lf 8707908146763358076998) (lf 11208351879)) (node (lf 1062944631225090188) (lf 10603839518) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15772246155) (lf 1080963973643878454) (lf 15772246155) (lf 15772246155)) (node (lf 1080992019110232232) (lf 138004279394384) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1171593) (lf 3342697) (lf 1171593) (lf 1171593)) (node (lf 99517816152213) (lf 138550679928886) (lf 99517816152213) (lf 99517816152213)) (node (lf 16443449557) (lf 1130522262853320712) (lf 16443449557) (lf 16443449557)) (node (lf 1974385) (lf 1044909887320358920) (lf 1974385) (lf 1974385))) (node (node (lf 10551960982613777399830) (lf 864776894858919964) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 105565532897448) (lf 1144000075715428380) (lf 105565532897448) (lf 105565532897448)) (node (lf 1827037) (lf 891797948303196180) (lf 1827037) (lf 1827037)) (node (lf 1144050111280365750) (lf 6789140490831622602772) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 26940786663461) (lf 1135012667535679552) (lf 26940786663461) (lf 26940786663461)) (node (lf 11806208975238779568176) (lf 783720898397323308) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 106994141370981130044981282) (lf 1130531060959739942) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 794689) (lf 8560262117887677497380) (lf 794689) (lf 794689))))) (node (node (node (node (lf 1106053) (lf 3244301) (lf 8560262118987189125158) (lf 1106053)) (node (lf 101716168335525) (lf 139646433083459) (lf 101716168335525) (lf 101716168335525)) (node (lf 1630279) (lf 1080958476085739564) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 127553751547952) (lf 16443580645) (lf 16443580645))) (node (node (lf 1006739467) (lf 3547567) (lf 9076861061328427384936) (lf 1006739467)) (node (lf 131403384938639) (lf 95669054717996) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028197523471) (lf 9372081002112122585152) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104396091627) (lf 1130533264412213352) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 954848892909928580) (lf 3473791) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 65424767508503) (lf 117661435084876) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038389123694614) (lf 828747552983023628) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 132507124990184) (lf 6125057699778824273932) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 417827) (lf 1144001175226966046) (lf 417827) (lf 417827)) (node (lf 2056347) (lf 9371954882630858309662) (lf 2056347) (lf 2056347)) (node (lf 6241820749) (lf 1130512368188047382) (lf 6241820749) (lf 6241820749)) (node (lf 7852466233) (lf 972859988790083606) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 2483134469) (lf 3408159) (lf 1062968266563715120) (lf 2483134469)) (node (lf 3154485291) (lf 1144046257687216240) (lf 3154485291) (lf 3154485291)) (node (lf 1035945575462789254) (lf 7896107279136445759534) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7449927719) (lf 1044936279022436408) (lf 7449927719) (lf 7449927719))) (node (node (lf 11610988683) (lf 3244369) (lf 11610988683) (lf 11610988683)) (node (lf 11216124826914795126824) (lf 109962840309806) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 12396716473473078771788) (lf 1144052852273938510) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 9298240007368016167116) (lf 1108016360619688046) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 100615985488007) (lf 12214362166) (lf 100615985488007) (lf 100615985488007)) (node (lf 135802102669463) (lf 123159664394326) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061571222) (lf 698140415144149006) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389566517) (lf 972854491232206860) (lf 8389566517) (lf 8389566517))) (node (node (lf 125906229502117) (lf 819750794189783086) (lf 125906229502117) (lf 125906229502117)) (node (lf 12685058221) (lf 7822230227550390878248) (lf 12685058221) (lf 12685058221)) (node (lf 6510338127) (lf 137999715532836) (lf 6510338127) (lf 6510338127)) (node (lf 1139548161054572732) (lf 9002758795676143108132) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 4764803079) (lf 3375405) (lf 9076770962947600744504) (lf 4764803079)) (node (lf 33538124849165) (lf 123155772080156) (lf 33538124849165) (lf 33538124849165)) (node (lf 128107668906183) (lf 7822284277342989189172) (lf 128107668906183) (lf 128107668906183)) (node (lf 7584161865) (lf 1062958374113345606) (lf 7584161865) (lf 7584161865))) (node (node (lf 9961448981879698046982) (lf 3318163) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 64324987412501) (lf 123157382692916) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327403610133) (lf 1130493675550572552) (lf 64327403610133) (lf 64327403610133)) (node (lf 140203907735787) (lf 738665111048454152) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1269899) (lf 15033172035) (lf 1269899) (lf 1269899)) (node (lf 3825655849) (lf 7379481341585722294300) (lf 3825655849) (lf 3825655849)) (node (lf 1008925627905638600) (lf 1130531059349127182) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 7986667575) (lf 9002749776382260445198) (lf 7986667575) (lf 7986667575))) (node (node (lf 127005338443943) (lf 1008906378532118582) (lf 127005338443943) (lf 127005338443943)) (node (lf 12953575607) (lf 1144006672785195048) (lf 12953575607) (lf 12953575607)) (node (lf 6510288977) (lf 1107975678689460260) (lf 6510288977) (lf 6510288977)) (node (lf 8523849793) (lf 7969885242734605287460) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 13356032135) (lf 3408183) (lf 9076861042636729712710) (lf 13356032135)) (node (lf 26941189349415) (lf 131951999451166) (lf 26941189349415) (lf 26941189349415)) (node (lf 12249124504285802504266) (lf 9298059838636526469184) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 109412288176133265261412394) (lf 138004682096720) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1543675923) (lf 3162479) (lf 1543675923) (lf 1543675923)) (node (lf 134702859493557) (lf 12885540928) (lf 134702859493557) (lf 134702859493557)) (node (lf 14832803989) (lf 1130533257969762312) (lf 14832803989) (lf 14832803989)) (node (lf 7584211049) (lf 8560117987306438590472) (lf 7584211049) (lf 7584211049))) (node (node (lf 12819095703) (lf 954848888547205148) (lf 12819095703) (lf 12819095703)) (node (lf 417835) (lf 7527028273677414498334) (lf 417835) (lf 417835)) (node (lf 1810587) (lf 1130531059751780372) (lf 1810587) (lf 1810587)) (node (lf 9372058511608756486326) (lf 7969822183543728963604) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 31339370061863) (lf 109962102161480) (lf 31339370061863) (lf 31339370061863)) (node (lf 581699) (lf 810742496161595436) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 1130534359494672422) (lf 1876131) (lf 1876131)) (node (lf 3219847) (lf 8707908128071660404772) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138823) (lf 3326223) (lf 891813885987192880) (lf 1138823)) (node (lf 128105521160359) (lf 1135023662652096579) (lf 128105521160359) (lf 128105521160359)) (node (lf 56630687948871) (lf 9371909854331165917228) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941733) (lf 130852286480432) (lf 1941733) (lf 1941733))) (node (node (lf 13624254603) (lf 3260743) (lf 9076897092324469669996) (lf 13624254603)) (node (lf 1071952929991475342) (lf 109962706092076) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100949364644899552838074382) (lf 9298239987019668127816) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104127639725) (lf 1130537662458789992) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 954862087519248516) (lf 10940039198) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 93694038668630720082395158) (lf 139651667968076) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804653084887) (lf 85221547048972) (lf 135804653084887) (lf 135804653084887)) (node (lf 16175186152) (lf 738667310071709708) (lf 16175186152) (lf 16175186152))) (node (node (lf 1466531) (lf 783720904101576748) (lf 1466531) (lf 1466531)) (node (lf 4362575917) (lf 7379472340983537303592) (lf 4362575917) (lf 4362575917)) (node (lf 6241755165) (lf 1044920335768289302) (lf 6241755165) (lf 6241755165)) (node (lf 7047159865) (lf 1062931982679932950) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 11074084997) (lf 3522847) (lf 1108016358136594480) (lf 11074084997)) (node (lf 15772000427) (lf 86871887822876) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874311) (lf 963865983540903982) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040927463) (lf 1071957876786708536) (lf 16040927463) (lf 16040927463))) (node (node (lf 11610988677) (lf 3424597) (lf 11610988677) (lf 11610988677)) (node (lf 12282405043) (lf 117659421818926) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 9372081019704308629600) (lf 5839167571) (lf 5839167571)) (node (lf 9298226494919463764140) (lf 6051162634893771505672) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 819742003734659206) (lf 13423108168) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135802505322663) (lf 131956428636256) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777753) (lf 747682759824424974) (lf 1777753) (lf 1777753)) (node (lf 134706483601589) (lf 9076861010750892507148) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 8412526037914533249156) (lf 954858784151855150) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 16980091053) (lf 9298023796645367906344) (lf 16980091053) (lf 16980091053)) (node (lf 8523604055) (lf 90165322481691) (lf 8523604055) (lf 8523604055)) (node (lf 8523800687) (lf 972867685371478052) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 2617434119) (lf 3457327) (lf 9076897063737167347768) (lf 2617434119)) (node (lf 90673421238057828838834188) (lf 92369580261406) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14564270217) (lf 7527172400960118521908) (lf 14564270217) (lf 14564270217)) (node (lf 132506789404841) (lf 1098987171132375110) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10671480971) (lf 3514795) (lf 10671480971) (lf 10671480971)) (node (lf 64325524299797) (lf 105565330604086) (lf 64325524299797) (lf 64325524299797)) (node (lf 12544308436063486623764) (lf 137997836484616) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 140203907735727) (lf 6789149491433807593480) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10478164998020038606868) (lf 16912449603) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362543145) (lf 7822284264148849655836) (lf 4362543145) (lf 4362543145)) (node (lf 123159866671304) (lf 1098963530759962638) (lf 123159866671304) (lf 123159866671304)) (node (lf 140204310421719) (lf 828740400520232974) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 127005875364007) (lf 918839882200670272) (lf 127005875364007) (lf 127005875364007)) (node (lf 12819292319) (lf 8855401018067335692328) (lf 12819292319) (lf 12819292319)) (node (lf 123709958095064) (lf 1130504672680280102) (lf 123709958095064) (lf 123709958095064)) (node (lf 8523751489) (lf 9002902910864219226148) (lf 8523751489) (lf 8523751489)))) (node (node (node (lf 1188989884648439812) (lf 3277113) (lf 1062977062656868432) (lf 1188989884648439812)) (node (lf 61026184060967) (lf 95668786282536) (lf 61026184060967) (lf 61026184060967)) (node (lf 15906480331) (lf 1080969471202017344) (lf 15906480331) (lf 15906480331)) (node (lf 16040943819) (lf 138005219033168) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013723795) (lf 3482023) (lf 12013723795) (lf 12013723795)) (node (lf 103915996881045) (lf 131954281152576) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426915254343) (lf 1130537656016338952) (lf 65426915254343) (lf 65426915254343)) (node (lf 7584210993) (lf 8560181037701221892104) (lf 7584210993) (lf 7584210993))) (node (node (lf 1302685) (lf 1080949679992627228) (lf 1302685) (lf 1302685)) (node (lf 1548459) (lf 783713201815928862) (lf 1548459) (lf 1548459)) (node (lf 1826971) (lf 1130534358286712852) (lf 1826971) (lf 1826971)) (node (lf 7986913337) (lf 8707908119275567382548) (lf 7986913337) (lf 7986913337))) (node (node (lf 57728185999399) (lf 954875276826345539) (lf 57728185999399) (lf 57728185999399)) (node (lf 15369609417) (lf 7896071249239915102252) (lf 15369609417) (lf 15369609417)) (node (lf 1990891) (lf 1130538757541249062) (lf 1990891) (lf 1990891)) (node (lf 3326211) (lf 9076861023945032040484) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 90117) (lf 3178761) (lf 1044926379994775590) (lf 90117)) (node (lf 31338833158153) (lf 1135019264605519939) (lf 31338833158153) (lf 31338833158153)) (node (lf 14295867525) (lf 8855337969871575646252) (lf 14295867525) (lf 14295867525)) (node (lf 7315726437) (lf 108862053597232) (lf 7315726437) (lf 7315726437))) (node (node (lf 11342520455) (lf 3506491) (lf 1108015258624950352) (lf 11342520455)) (node (lf 61026049777679) (lf 11274928168) (lf 61026049777679) (lf 61026049777679)) (node (lf 15906480269) (lf 9298122889031309770816) (lf 15906480269) (lf 15906480269)) (node (lf 62129722662989) (lf 1071975468972752984) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 10182836931262867980292) (lf 3219847) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9002857885867424759956) (lf 117661166649416) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65427317907527) (lf 1130484879725854732) (lf 65427317907527) (lf 65427317907527)) (node (lf 7584194609) (lf 8560262102494514708488) (lf 7584194609) (lf 7584194609))) (node (node (lf 1581213) (lf 864777994370547742) (lf 1581213) (lf 1581213)) (node (lf 1564827) (lf 8265006123018195828766) (lf 1564827) (lf 1564827)) (node (lf 1663131) (lf 1130494776001740822) (lf 1663131) (lf 1663131)) (node (lf 7986815033) (lf 7305649325995941199894) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 1335443) (lf 3375389) (lf 1107986671322202160) (lf 1335443)) (node (lf 128105521160329) (lf 1080987066810892384) (lf 128105521160329) (lf 128105521160329)) (node (lf 98531217821735768159698950) (lf 819750794927980590) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892455) (lf 138005219033136) (lf 1892455) (lf 1892455))) (node (node (lf 42333143932939) (lf 3359055) (lf 42333143932939) (lf 42333143932939)) (node (lf 62125695688749) (lf 123156845821996) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843434569) (lf 963886874261880910) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104396091597) (lf 1130537662727225452) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 47832447049751) (lf 11677319203) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107957927) (lf 16912449614) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116164807) (lf 1062934733606715404) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443662547) (lf 891789696731316236) (lf 16443662547) (lf 16443662547))) (node (node (lf 88255274414891845003001860) (lf 918828892922937388) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4094009373) (lf 8855211866882985787432) (lf 4094009373) (lf 4094009373)) (node (lf 14832804045) (lf 1098963531296833558) (lf 14832804045) (lf 14832804045)) (node (lf 2056435) (lf 747687701318516772) (lf 2056435) (lf 2056435)))) (node (node (node (lf 11074183301) (lf 3309861) (lf 9002902921859335503928) (lf 11074183301)) (node (lf 1417261) (lf 100066027552796) (lf 1417261) (lf 1417261)) (node (lf 57730333810761) (lf 8855392014166615818286) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040911047) (lf 108862053679174) (lf 16040911047) (lf 16040911047))) (node (node (lf 112710479093893) (lf 3490135) (lf 112710479093893) (lf 112710479093893)) (node (lf 16308920467) (lf 100067638165556) (lf 16308920467) (lf 16308920467)) (node (lf 14295916691) (lf 129752774959212) (lf 14295916691) (lf 14295916691)) (node (lf 62129856700463) (lf 6124994647185017716744) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7896026205551422750854) (lf 639043) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076626847213796245654) (lf 139654889193596) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288981) (lf 1130504671069667342) (lf 6510288981) (lf 6510288981)) (node (lf 1135041812513980596) (lf 6789140487533087719438) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 88858040197222780681601030) (lf 918833285130903604) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4362592303) (lf 8855337967672552390696) (lf 4362592303) (lf 4362592303)) (node (lf 17114603743) (lf 1044925280483049499) (lf 17114603743) (lf 17114603743)) (node (lf 1148555360443678910) (lf 1107975676205858852) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 11208302727) (lf 3244337) (lf 8707836089169320017990) (lf 11208302727)) (node (lf 130303739076749) (lf 105563719991326) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302231115) (lf 900819986267308086) (lf 5302231115) (lf 5302231115)) (node (lf 1080992019110461640) (lf 118757658394704) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 783713206178758790) (lf 3211625) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101716973740197) (lf 117659958689846) (lf 101716973740197) (lf 101716973740197)) (node (lf 14295916693) (lf 85221278613512) (lf 14295916693) (lf 14295916693)) (node (lf 1144046262788374702) (lf 828737101985349640) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 121506572181645) (lf 774704902311346204) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115288703145) (lf 9371864809538799108124) (lf 106115288703145) (lf 106115288703145)) (node (lf 778323) (lf 1130494775867523092) (lf 778323) (lf 778323)) (node (lf 140204310192311) (lf 9076861011850404134926) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 8486322021408760414342) (lf 1008911876090257472) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1581121) (lf 9372080988917983051816) (lf 1581121) (lf 1581121)) (node (lf 876647) (lf 972868789379727398) (lf 876647) (lf 876647)) (node (lf 8389402689) (lf 1071946878650286116) (lf 8389402689) (lf 8389402689))))) (node (node (node (node (lf 90119) (lf 3293449) (lf 8707691956389057855526) (lf 90119)) (node (lf 57728186064937) (lf 131948912164899) (lf 57728186064937) (lf 57728186064937)) (node (lf 125358017413252) (lf 954857684640317484) (lf 125358017413252) (lf 125358017413252)) (node (lf 7315693605) (lf 118757658394672) (lf 7315693605) (lf 7315693605))) (node (node (lf 13490266249) (lf 3375425) (lf 9076861052532334362712) (lf 13490266249)) (node (lf 131403384971431) (lf 131952670539816) (lf 131403384971431) (lf 131403384971431)) (node (lf 61028331806791) (lf 9371954901322555981888) (lf 61028331806791) (lf 61028331806791)) (node (lf 110016824881924623630630988) (lf 1108004263844298840) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 99516339626117) (lf 3359103) (lf 99516339626117) (lf 99516339626117)) (node (lf 1499191) (lf 139651399532616) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 1130494775330652172) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 62129454063665) (lf 9076861008551869251592) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 303139) (lf 1008893184392585246) (lf 303139) (lf 303139)) (node (lf 2056371) (lf 8855392005370522796062) (lf 2056371) (lf 2056371)) (node (lf 6510321741) (lf 828744803063103510) (lf 6510321741) (lf 6510321741)) (node (lf 958521) (lf 747680004737122326) (lf 958521) (lf 958521)))) (node (node (node (lf 1409359877) (lf 3490077) (lf 129749620490288) (lf 1409359877)) (node (lf 1044936279962468488) (lf 1144037461594194016) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 126458200129735) (lf 9371765740242601426990) (lf 126458200129735) (lf 126458200129735)) (node (lf 7047274535) (lf 138001057972280) (lf 7047274535) (lf 7047274535))) (node (node (lf 9887797121270128132100) (lf 3539279) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 62125695672361) (lf 98967723868206) (lf 62125695672361) (lf 62125695672361)) (node (lf 62128917192781) (lf 1144031961552699470) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127590573) (lf 1130538762238869612) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 100615985488019) (lf 12080930868) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802505339063) (lf 131955623329876) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804116066455) (lf 1130537656284774412) (lf 135804116066455) (lf 135804116066455)) (node (lf 9224480056519836713138) (lf 828739302619283468) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 125906229469349) (lf 1080958479508570156) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953559221) (lf 7895990182247599030312) (lf 12953559221) (lf 12953559221)) (node (lf 14832738461) (lf 747687708499165220) (lf 14832738461) (lf 14832738461)) (node (lf 114852565098911132447113276) (lf 7969741127546529169444) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1006706695) (lf 3260711) (lf 1107986671322398776) (lf 1006706695)) (node (lf 59926672416805) (lf 10469621788) (lf 59926672416805) (lf 59926672416805)) (node (lf 14564270279) (lf 9372080992216517935150) (lf 14564270279) (lf 14564270279)) (node (lf 15503777959) (lf 1044943975603830854) (lf 15503777959) (lf 15503777959))) (node (node (lf 25840603750411) (lf 3440987) (lf 25840603750411) (lf 25840603750411)) (node (lf 31339638579221) (lf 12080234548) (lf 31339638579221) (lf 31339638579221)) (node (lf 1089988771796639890) (lf 698139315229851656) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 110620845065368920025317422) (lf 738665108900970504) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1286299) (lf 14362001475) (lf 1286299) (lf 1286299)) (node (lf 35737953558581) (lf 8264898035527627112476) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311441764553) (lf 137998239399950) (lf 119311441764553) (lf 119311441764553)) (node (lf 2023543) (lf 8560027918612425900046) (lf 2023543) (lf 2023543))) (node (node (lf 88859811120685952352403462) (lf 1144013269854871604) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4228243487) (lf 963862685006020648) (lf 4228243487) (lf 4228243487)) (node (lf 17114587295) (lf 1062939682415673380) (lf 17114587295) (lf 17114587295)) (node (lf 1040509) (lf 8560118002699601379364) (lf 1040509) (lf 1040509)))) (node (node (node (lf 13355835527) (lf 3424565) (lf 9003056051943247773766) (lf 13355835527)) (node (lf 1062952877763674252) (lf 116558836432926) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 128656552321162) (lf 9371954895824997842998) (lf 128656552321162) (lf 128656552321162)) (node (lf 1080992018976014504) (lf 129752774836304) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1155209) (lf 3539307) (lf 1155209) (lf 1155209)) (node (lf 134702322573477) (lf 139650191573046) (lf 134702322573477) (lf 134702322573477)) (node (lf 14564368533) (lf 1044920334828765192) (lf 14564368533) (lf 14564368533)) (node (lf 62129856946281) (lf 1062924286098276360) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10551960982613777399822) (lf 900805692213190684) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 105565532881064) (lf 9371954881531346681884) (lf 105565532881064) (lf 105565532881064)) (node (lf 1810643) (lf 1130512368053829652) (lf 1810643) (lf 1810643)) (node (lf 1144050111280234678) (lf 7305649324896429572116) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 31338833174565) (lf 1144019869408149568) (lf 31338833174565) (lf 31338833174565)) (node (lf 12953575609) (lf 8264925065921484406828) (lf 12953575609) (lf 12953575609)) (node (lf 1892581) (lf 1062940781927301158) (lf 1892581) (lf 1892581)) (node (lf 3162371) (lf 8707836070477622345764) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138821) (lf 3162383) (lf 8781623047872106397734) (lf 1138821)) (node (lf 92919941079177) (lf 963886874261880899) (lf 92919941079177) (lf 92919941079177)) (node (lf 47834058006599) (lf 1144008871808450604) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908965) (lf 138004279394352) (lf 1908965) (lf 1908965))) (node (node (lf 5033271307) (lf 3162439) (lf 9076870068527682142312) (lf 5033271307)) (node (lf 131404458745999) (lf 98967589650476) (lf 131404458745999) (lf 131404458745999)) (node (lf 100949364644900102929465414) (lf 7822338331533634011208) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057873101) (lf 1071984265065775208) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 954862087519248530) (lf 3506559) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 30239992635415) (lf 123158993305676) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441748167) (lf 1130504670935449612) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507124990184) (lf 738667307924226060) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1351843) (lf 774711505823563816) (lf 1351843) (lf 1351843)) (node (lf 9224227824150015983770) (lf 9372080983420424912926) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369941) (lf 85222218137622) (lf 8389369941) (lf 8389369941)) (node (lf 860249) (lf 1107967979624464406) (lf 860249) (lf 860249)))) (node (node (node (lf 2483200005) (lf 3440927) (lf 1071975465952673840) (lf 2483200005)) (node (lf 3154468875) (lf 1144046255204073539) (lf 3154468875) (lf 3154468875)) (node (lf 126458200121478) (lf 8855337970971087274030) (lf 126458200121478) (lf 126458200121478)) (node (lf 7986798663) (lf 1130531062167699512) (lf 7986798663) (lf 7986798663))) (node (node (lf 13758472331) (lf 3342673) (lf 13758472331) (lf 13758472331)) (node (lf 11216124835161333678120) (lf 112161863598126) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 12396716473473078771784) (lf 8855401042256591503444) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 9298240007368016167084) (lf 1130538762373087342) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 118208171532423) (lf 12886237248) (lf 118208171532423) (lf 118208171532423)) (node (lf 100617327796375) (lf 131955757547606) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076770979996205891734) (lf 1130485979371716622) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7852433461) (lf 1062926485121794060) (lf 7852433461) (lf 7852433461))) (node (node (lf 6641602578041397330052) (lf 864786790463569966) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12685058205) (lf 8264952085320225423400) (lf 12685058205) (lf 12685058205)) (node (lf 8523620447) (lf 828752501791981604) (lf 8523620447) (lf 8523620447)) (node (lf 1139548160517701820) (lf 828752495148138532) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1543626759) (lf 3391789) (lf 9003056044246666379320) (lf 1543626759)) (node (lf 59926403915789) (lf 131951865233436) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502125705) (lf 7896071253637961613364) (lf 119310502125705) (lf 119310502125705)) (node (lf 7047028777) (lf 1130533262130511942) (lf 7047028777) (lf 7047028777))) (node (node (lf 9961593097067773902854) (lf 3375457) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 31339638464533) (lf 131953475846196) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327672045589) (lf 747682759421771784) (lf 64327672045589) (lf 64327672045589)) (node (lf 132507192090799) (lf 8560027915313891016712) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1286173) (lf 16107462768) (lf 1286173) (lf 1286173)) (node (lf 35737953542185) (lf 783712102304301084) (lf 35737953542185) (lf 35737953542185)) (node (lf 123159866687700) (lf 1062934733740933134) (lf 123159866687700) (lf 123159866687700)) (node (lf 65428660084791) (lf 9076536752677232869390) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 100616656707719) (lf 1080963973643788342) (lf 100616656707719) (lf 100616656707719)) (node (lf 12953575599) (lf 8265096200508301541416) (lf 12953575599) (lf 12953575599)) (node (lf 12986944728738600517712) (lf 91269867372582) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1040497) (lf 8560181053094384680996) (lf 1040497) (lf 1040497)))) (node (node (node (lf 7305658333200028598407) (lf 3424567) (lf 1044953867785797712) (lf 7305658333200028598407)) (node (lf 26941189349391) (lf 138549069316126) (lf 26941189349391) (lf 26941189349391)) (node (lf 12249052440094493458444) (lf 9371846814931498893376) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16040960235) (lf 134150821412944) (lf 16040960235) (lf 16040960235))) (node (node (lf 10134659219) (lf 3244399) (lf 10134659219) (lf 10134659219)) (node (lf 101716973625493) (lf 116561118134336) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443416725) (lf 1071941932593037320) (lf 16443416725) (lf 16443416725)) (node (lf 62129856913489) (lf 8707691939896383438856) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12819095695) (lf 963856087936163868) (lf 12819095695) (lf 12819095695)) (node (lf 94905178124558540946620442) (lf 7527046288075924013086) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827027) (lf 1062934734143586324) (lf 1827027) (lf 1827027)) (node (lf 974965) (lf 9002839851673342902292) (lf 974965) (lf 974965))) (node (node (lf 26940786663433) (lf 963880277192015907) (lf 26940786663433) (lf 26940786663433)) (node (lf 614467) (lf 8264952087519248678956) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 1098969578946330662) (lf 1925351) (lf 1925351)) (node (lf 3227907) (lf 8781695104366632828964) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1204359) (lf 3195157) (lf 101160438923312) (lf 1204359)) (node (lf 128104447402121) (lf 1144030862041055299) (lf 128104447402121) (lf 128104447402121)) (node (lf 47834057990151) (lf 9371954890327439704108) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906676901) (lf 138004682096688) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476787339) (lf 3293511) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664260750) (lf 112161729380396) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 44535523156041) (lf 9372026963314640552008) (lf 44535523156041) (lf 44535523156041)) (node (lf 130307900154029) (lf 1108013062084804712) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1237015) (lf 10603749406) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 14227767374) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122610110881943) (lf 137998105182220) (lf 122610110881943) (lf 122610110881943)) (node (lf 16175169768) (lf 7969732107153134878732) (lf 16175169768) (lf 16175169768))) (node (node (lf 1351717) (lf 810742501865848876) (lf 1351717) (lf 1351717)) (node (lf 4362575901) (lf 7527046293573482151976) (lf 4362575901) (lf 4362575901)) (node (lf 8389369885) (lf 1130531059885998102) (lf 8389369885) (lf 8389369885)) (node (lf 1024123) (lf 1098960780235767830) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1122437) (lf 3178789) (lf 891813886658396216) (lf 1122437)) (node (lf 11745452171) (lf 92369446043676) (lf 11745452171) (lf 11745452171)) (node (lf 44535120453641) (lf 1008901980485697582) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577798375) (lf 1130534360702631992) (lf 16577798375) (lf 16577798375))) (node (node (lf 13758472325) (lf 3539285) (lf 13758472325) (lf 13758472325)) (node (lf 12148170899) (lf 123156980039726) (lf 12148170899) (lf 12148170899)) (node (lf 7718232147) (lf 9372081028500401651824) (lf 7718232147) (lf 7718232147)) (node (lf 9298240007367613317292) (lf 630578717843881992) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 963857191810515078) (lf 13422362691) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 135801968320663) (lf 138553498501216) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348821) (lf 1130494775464869902) (lf 53332287348821) (lf 53332287348821)) (node (lf 139104664461525) (lf 6051198666989325418510) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 8412526040113556504708) (lf 1008901980485607470) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16980091037) (lf 9371810772940340330536) (lf 16980091037) (lf 16980091037)) (node (lf 6376054815) (lf 90170356006948) (lf 6376054815) (lf 6376054815)) (node (lf 115457101795695841518534718) (lf 1044925280483147812) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4764917767) (lf 3506479) (lf 972886377069412422) (lf 4764917767)) (node (lf 95119232770189) (lf 94568603549726) (lf 95119232770189) (lf 95119232770189)) (node (lf 15638012041) (lf 8265105214304626065460) (lf 15638012041) (lf 15638012041)) (node (lf 128108608430249) (lf 1130537660177088582) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 11745222795) (lf 3162467) (lf 11745222795) (lf 11745222795)) (node (lf 64324987297813) (lf 109963377180726) (lf 64324987297813) (lf 64324987297813)) (node (lf 12544308438262711230484) (lf 828747552714588168) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 140203773485231) (lf 7305658325498614562824) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10478164998020038606860) (lf 17046986878) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 11511056563710617616424) (lf 7896071240443822080028) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 778333) (lf 1107970730014720014) (lf 778333) (lf 778333)) (node (lf 140204310421687) (lf 972855590743572494) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 127005338427527) (lf 105558351306816) (lf 127005338427527) (lf 127005338427527)) (node (lf 17114325175) (lf 8855446054063609479208) (lf 17114325175) (lf 17114325175)) (node (lf 843877) (lf 891803996086911014) (lf 843877) (lf 843877)) (node (lf 8523620417) (lf 9076689887159191650340) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 9740205152082650513412) (lf 3309881) (lf 1071984262045827152) (lf 9740205152082650513412)) (node (lf 34637904994319) (lf 98967321215016) (lf 34637904994319) (lf 34637904994319)) (node (lf 13758980237) (lf 1144019866924728384) (lf 13758980237) (lf 13758980237)) (node (lf 16040943787) (lf 1044953871208480856) (lf 16040943787) (lf 16040943787))) (node (node (lf 14161207443) (lf 3252619) (lf 14161207443) (lf 14161207443)) (node (lf 134702859460773) (lf 138551351017536) (lf 134702859460773) (lf 134702859460773)) (node (lf 48934106488855) (lf 1107970729612066824) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129856716849) (lf 8707754990291166740488) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12953313437) (lf 1134992876326379548) (lf 12953313437) (lf 12953313437)) (node (lf 1548443) (lf 7084360459103108497438) (lf 1548443) (lf 1548443)) (node (lf 1728715) (lf 1130537656821645332) (lf 1728715) (lf 1728715)) (node (lf 974953) (lf 9076861015148939018260) (lf 974953) (lf 974953))) (node (node (lf 57727112241161) (lf 963882476215304259) (lf 57727112241161) (lf 57727112241161)) (node (lf 13758963845) (lf 8855301941074556616748) (lf 13758963845) (lf 13758963845)) (node (lf 1925283) (lf 101158828245019) (lf 1925283) (lf 1925283)) (node (lf 3449251) (lf 9076870031144286797860) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 155653) (lf 3211529) (lf 1107976775717486630) (lf 155653)) (node (lf 57728185999397) (lf 1144026463994478659) (lf 57728185999397) (lf 57728185999397)) (node (lf 15369609349) (lf 8265060173910305767468) (lf 15369609349) (lf 15369609349)) (node (lf 7852597349) (lf 138001997414448) (lf 7852597349) (lf 7852597349))) (node (node (lf 13490004103) (lf 3522875) (lf 1108016358136594512) (lf 13490004103)) (node (lf 91277957943850287122169870) (lf 116559507521576) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1062970472097464460) (lf 9371909865326282195008) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129722466349) (lf 1130534362850115672) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10182981059645083369476) (lf 3391869) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9002839869819446395028) (lf 123158724870216) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426780905495) (lf 698140415009931276) (lf 65426780905495) (lf 65426780905495)) (node (lf 62129722499121) (lf 8707836055084459556872) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1843357) (lf 918821190502998046) (lf 1843357) (lf 1843357)) (node (lf 2056383) (lf 900806792127774750) (lf 2056383) (lf 2056383)) (node (lf 9224371956932425629850) (lf 85222217875478) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 7986683961) (lf 738672807629848598) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 729663413244969092) (lf 3391773) (lf 1062958370958917680) (lf 729663413244969092)) (node (lf 828755251310133384) (lf 1080987063388209219) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 127008023060679) (lf 7896026214343152943150) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449944167) (lf 891813891691561016) (lf 7449944167) (lf 7449944167))) (node (node (lf 42333143932933) (lf 3408207) (lf 42333143932933) (lf 42333143932933)) (node (lf 35737416622121) (lf 131952938975276) (lf 35737416622121) (lf 35737416622121)) (node (lf 62128917192783) (lf 1080980466318344270) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104396091565) (lf 1108015258624950299) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10256632915856606773254) (lf 11678277678) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135802102669491) (lf 17046683726) (lf 135802102669491) (lf 135802102669491)) (node (lf 118211661586583) (lf 1071941932861472780) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443662515) (lf 76971183046668) (lf 16443662515) (lf 16443662515))) (node (node (lf 88255274414894044026257412) (lf 94568939372588) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8389107757) (lf 6715398561528040243240) (lf 8389107757) (lf 8389107757)) (node (lf 16980353237) (lf 1130537656955863062) (lf 16980353237) (lf 16980353237)) (node (lf 2056427) (lf 6789149506826970382372) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1220741) (lf 3162407) (lf 972878680488017976) (lf 1220741)) (node (lf 26941055131685) (lf 105563585773596) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933703852041) (lf 9298122879135705120814) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911015) (lf 138001997496390) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552966797) (lf 3539287) (lf 112711552966797) (lf 112711552966797)) (node (lf 8929043885775664726162) (lf 105565196386356) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309215443) (lf 134150821470324) (lf 16309215443) (lf 16309215443)) (node (lf 61030076637231) (lf 7305586267904576503816) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 1269787) (lf 14228414548) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651826838) (lf 6198817663272125448220) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973385289) (lf 891797947900542990) (lf 5973385289) (lf 5973385289)) (node (lf 1135041812513849524) (lf 7305649321597894688782) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 88859811120685952419553314) (lf 98961281540148) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4362592287) (lf 9371846801737359360040) (lf 4362592287) (lf 4362592287)) (node (lf 15101321375) (lf 1044925283906158628) (lf 15101321375) (lf 15101321375)) (node (lf 1148555360443547838) (lf 7305739405685070168100) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 13355786375) (lf 3309873) (lf 8781623065464292442182) (lf 13355786375)) (node (lf 846771849111306380) (lf 109961766567966) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15772262603) (lf 8855337975369133785142) (lf 15772262603) (lf 15772262603)) (node (lf 1080992019110461608) (lf 138003205521488) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 9597722761) (lf 3228009) (lf 9597722761) (lf 9597722761)) (node (lf 101716973740181) (lf 123157516910646) (lf 101716973740181) (lf 101716973740181)) (node (lf 14832836821) (lf 137997836746760) (lf 14832836821) (lf 14832836821)) (node (lf 1144046262788341934) (lf 891787497708060680) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 8117414155484147122316) (lf 783712101566103580) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 105565532897460) (lf 1008892084881047580) (lf 105565532897460) (lf 105565532897460)) (node (lf 1007699) (lf 85222083657748) (lf 1007699) (lf 1007699)) (node (lf 135805189939383) (lf 6125057704176870785044) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 8486322024707295297670) (lf 1080969474624847936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4362575921) (lf 6641611587432091074604) (lf 4362575921) (lf 4362575921)) (node (lf 843843) (lf 1130522264866586662) (lf 843843) (lf 843843)) (node (lf 925793) (lf 1098968476817162276) (lf 925793) (lf 925793))))) (node (node (node (node (lf 155655) (lf 3326217) (lf 8560181054193896308774) (lf 155655)) (node (lf 57727649128457) (lf 131948912164931) (lf 57727649128457) (lf 57727649128457)) (node (lf 125358554284164) (lf 963864884029276204) (lf 125358554284164) (lf 125358554284164)) (node (lf 7852564517) (lf 118755510911024) (lf 7852564517) (lf 7852564517))) (node (node (lf 900812293645844612) (lf 3408193) (lf 9076897081329353392216) (lf 900812293645844612)) (node (lf 105015105872015) (lf 138549740404776) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535523106831) (lf 9298239982621621616704) (lf 44535523106831) (lf 44535523106831)) (node (lf 110016382146554406048989228) (lf 1130538760896692312) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 117110136283269) (lf 3383707) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339772698647) (lf 13690847308) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511405016791359471638) (lf 85221546786828) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7583965233) (lf 6051171644292049518604) (lf 7583965233) (lf 7583965233))) (node (node (lf 319523) (lf 1080950779504255006) (lf 319523) (lf 319523)) (node (lf 1400987) (lf 9298122870339612098590) (lf 1400987) (lf 1400987)) (node (lf 8389402717) (lf 1130504671606538262) (lf 8389402717) (lf 8389402717)) (node (lf 7852597337) (lf 7305658333195195957270) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 2483101701) (lf 3522845) (lf 130849266335792) (lf 2483101701)) (node (lf 1044936279962452104) (lf 1144037459110920259) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 117661167575174) (lf 7896071250339426730030) (lf 117661167575174) (lf 117661167575174)) (node (lf 7986864231) (lf 972878684984377400) (lf 7986864231) (lf 7986864231))) (node (node (lf 9887797121271134789636) (lf 3178833) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 62126769446957) (lf 100067235512366) (lf 62126769446957) (lf 62126769446957)) (node (lf 12396644407632502292552) (lf 1144037459110920270) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 130307497500845) (lf 1099009161364930670) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 118208171532435) (lf 12080144436) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107859607) (lf 138552693194836) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571270) (lf 1107970729880502284) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007157) (lf 8707691942095406694412) (lf 2007157) (lf 2007157))) (node (node (lf 125905424130181) (lf 1080958476085649452) (lf 125905424130181) (lf 125905424130181)) (node (lf 12953559213) (lf 8855220874082240544808) (lf 12953559213) (lf 12953559213)) (node (lf 16980353181) (lf 1130494776941264932) (lf 16980353181) (lf 16980353181)) (node (lf 1139548161054703836) (lf 8560036937906308562980) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1543577607) (lf 3309863) (lf 8560262128882793775160) (lf 1543577607)) (node (lf 33538393350157) (lf 116558702215196) (lf 33538393350157) (lf 33538393350157)) (node (lf 15638012103) (lf 8855256909476329340980) (lf 15638012103) (lf 15638012103)) (node (lf 9076870068535266164902) (lf 1044943973456347206) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 43432789794827) (lf 3490139) (lf 43432789794827) (lf 43432789794827)) (node (lf 29140480991253) (lf 116560312827956) (lf 29140480991253) (lf 29140480991253)) (node (lf 1744981) (lf 698140414741495816) (lf 1744981) (lf 1744981)) (node (lf 110621361578709332567638062) (lf 6789140484234552836104) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1302683) (lf 15033172003) (lf 1302683) (lf 1302683)) (node (lf 3825655861) (lf 7379472334386467536924) (lf 3825655861) (lf 3825655861)) (node (lf 123709622509769) (lf 972862741193359374) (lf 123709622509769) (lf 123709622509769)) (node (lf 8523800663) (lf 8707601871202370748430) (lf 8523800663) (lf 8523800663))) (node (node (lf 100617059377319) (lf 864791188510081078) (lf 100617059377319) (lf 100617059377319)) (node (lf 8523341871) (lf 1080956277062484008) (lf 8523341871) (lf 8523341871)) (node (lf 1843297) (lf 1071946881670430756) (lf 1843297) (lf 1843297)) (node (lf 8523849841) (lf 8707691955289546227748) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 11208417415) (lf 3522869) (lf 9076843028238220197958) (lf 11208417415)) (node (lf 1062952877763625100) (lf 117658348077086) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1679437) (lf 900825483825446976) (lf 1679437) (lf 1679437)) (node (lf 1925227) (lf 138004547862608) (lf 1925227) (lf 1925227))) (node (node (lf 9530605704) (lf 3195245) (lf 9530605704) (lf 9530605704)) (node (lf 103916265447589) (lf 109964048269376) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704738771093) (lf 1130531058946473992) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129856946257) (lf 7305739390291907379208) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 86441664369572064459407374) (lf 918820090991370268) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 516147) (lf 6420223629252828135454) (lf 516147) (lf 516147)) (node (lf 1810635) (lf 85222083919892) (lf 1810635) (lf 1810635)) (node (lf 1112522164304265398) (lf 738671708118220820) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 22542605918217) (lf 1144019866924638272) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953559225) (lf 7084360466799689891884) (lf 12953559225) (lf 12953559225)) (node (lf 1925349) (lf 1130533259983028262) (lf 1925349) (lf 1925349)) (node (lf 3187075) (lf 8781623046772594769956) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204357) (lf 3211535) (lf 8707908129171172032550) (lf 1204357)) (node (lf 128104447402149) (lf 1008922871206674499) (lf 128104447402149) (lf 128104447402149)) (node (lf 56630151028807) (lf 8265096202707324796972) (lf 56630151028807) (lf 56630151028807)) (node (lf 15638241445) (lf 129752774836272) (lf 15638241445) (lf 15638241445))) (node (node (lf 9597722763) (lf 3211591) (lf 9076897090125446414440) (lf 9597722763)) (node (lf 855780147877691534) (lf 100067101294636) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100948774286038799349235726) (lf 963880277192065096) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057873069) (lf 1130534363923857512) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 954862087049461892) (lf 10940022812) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 34638307581975) (lf 131955086458956) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441748119) (lf 891797947766325260) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507124990184) (lf 6789140486433576091660) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1368227) (lf 783718705078321192) (lf 1368227) (lf 1368227)) (node (lf 1548349) (lf 6420241649148895789096) (lf 1548349) (lf 1548349)) (node (lf 6241820701) (lf 137998776270870) (lf 6241820701) (lf 6241820701)) (node (lf 860217) (lf 9002839852772854530070) (lf 860217) (lf 860217)))) (node (node (node (lf 9463472261) (lf 3473695) (lf 1062977062656868400) (lf 9463472261)) (node (lf 11745468587) (lf 1144052854756982908) (lf 11745468587) (lf 11745468587)) (node (lf 1646665) (lf 9371846805035894243374) (lf 1646665) (lf 1646665)) (node (lf 7986798631) (lf 1062950677531951160) (lf 7986798631) (lf 7986798631))) (node (node (lf 112710479093899) (lf 3375445) (lf 112710479093899) (lf 112710479093899)) (node (lf 11216124835161333661736) (lf 11677581358) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 12396716473473078755400) (lf 9372081014206750490710) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 8855504637150434525356) (lf 1108019659154571380) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 118209782210711) (lf 12885450816) (lf 118209782210711) (lf 118209782210711)) (node (lf 135801968418983) (lf 138552827412566) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061472918) (lf 738675560569667598) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664576213) (lf 8707836057283482812428) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 8412526040113757855906) (lf 900815593925050414) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 16980091061) (lf 9297969753449839362088) (lf 16980091061) (lf 16980091061)) (node (lf 6510338079) (lf 891802896575283236) (lf 6510338079) (lf 6510338079)) (node (lf 9335178535360133824700) (lf 891802890870849572) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2617368583) (lf 3457325) (lf 9076843020541638803512) (lf 2617368583)) (node (lf 90671650296583557193433100) (lf 138548935098396) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128106595147913) (lf 8855301945472603127860) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807456308923179341512744) (lf 1071965573368102982) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9961593105863866925062) (lf 3408225) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 64325255864357) (lf 138550545711156) (lf 64325255864357) (lf 64325255864357)) (node (lf 12544308438262711230546) (lf 1130494775062216712) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 140203907735783) (lf 8707601867903835865096) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 33537050976269) (lf 16107044931) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362543157) (lf 8264925057125391384604) (lf 4362543157) (lf 4362543157)) (node (lf 119311374647496) (lf 1071941932995690510) (lf 119311374647496) (lf 119311374647496)) (node (lf 69826975031351) (lf 6789149494732342476814) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 127005875314855) (lf 1135007169977540662) (lf 127005875314855) (lf 127005875314855)) (node (lf 17114341567) (lf 8855392010868080934952) (lf 17114341567) (lf 17114341567)) (node (lf 15101321433) (lf 137999849750566) (lf 15101321433) (lf 15101321433)) (node (lf 1040481) (lf 8707755005684329529380) (lf 1040481) (lf 1040481)))) (node (node (node (lf 1122313) (lf 3506487) (lf 1062968266563715152) (lf 1122313)) (node (lf 34637904994343) (lf 139648580960286) (lf 34637904994343) (lf 34637904994343)) (node (lf 100344827939109294114947084) (lf 7896125303430559924288) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726091) (lf 138005084799056) (lf 15906726091) (lf 15906726091))) (node (node (lf 12013707411) (lf 3285391) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025317) (lf 117660629778496) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002018649834406036) (lf 1130534357481406472) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856913457) (lf 891787498379329544) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 105014031999119) (lf 1008895937198424092) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564861) (lf 7379481342685233922078) (lf 1564861) (lf 1564861)) (node (lf 1827019) (lf 1130533258775068692) (lf 1827019) (lf 1827019)) (node (lf 7986913385) (lf 8707754996888236507156) (lf 7986913385) (lf 7986913385))) (node (node (lf 57727649128487) (lf 1080973869248479299) (lf 57727649128487) (lf 57727649128487)) (node (lf 680003) (lf 9371756731943835041836) (lf 680003) (lf 680003)) (node (lf 1990887) (lf 1130537658029604902) (lf 1990887) (lf 1990887)) (node (lf 3260675) (lf 9003056033251550101540) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1335431) (lf 3277077) (lf 1044936275599491120) (lf 1335431)) (node (lf 101716168319113) (lf 1008923970718318659) (lf 101716168319113) (lf 101716168319113)) (node (lf 98530627489893313900199942) (lf 9372026947921477763116) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2007269) (lf 134150821412912) (lf 2007269) (lf 2007269))) (node (node (lf 13624270987) (lf 3342663) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176664227982) (lf 11543363628) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750412365) (lf 1080976068271784012) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104396091621) (lf 1130538761970434152) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 30238650327059) (lf 11275624488) (lf 30238650327059) (lf 30238650327059)) (node (lf 93696104730989123407855638) (lf 14362001486) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415303) (lf 972862741059141644) (lf 135804250415303) (lf 135804250415303)) (node (lf 1990771) (lf 8560027917512914272268) (lf 1990771) (lf 1990771))) (node (node (lf 29140078370853) (lf 810742495423397932) (lf 29140078370853) (lf 29140078370853)) (node (lf 4094074925) (lf 774711500119310376) (lf 4094074925) (lf 4094074925)) (node (lf 15101305045) (lf 1062934734277804054) (lf 15101305045) (lf 15101305045)) (node (lf 1040507) (lf 8707908120375079010326) (lf 1040507) (lf 1040507)))) (node (node (node (lf 10000375941) (lf 3195173) (lf 8560181064089500958776) (lf 10000375941)) (node (lf 15772016811) (lf 94568469331996) (lf 15772016811) (lf 15772016811)) (node (lf 57730333745223) (lf 1080959575597367342) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257863) (lf 1130537659237564472) (lf 15638257863) (lf 15638257863))) (node (node (lf 11611119757) (lf 3359063) (lf 11611119757) (lf 11611119757)) (node (lf 16308936883) (lf 131953073193006) (lf 16308936883) (lf 16308936883)) (node (lf 5839151123) (lf 85221278965768) (lf 5839151123) (lf 5839151123)) (node (lf 1957999) (lf 8707493781512778776584) (lf 1957999) (lf 1957999))) (node (node (lf 963870386419851410) (lf 13691543628) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 7010591510958326464662) (lf 139653010145376) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973401685) (lf 85221681004558) (lf 5973401685) (lf 5973401685)) (node (lf 139104664461493) (lf 6051207674188580175886) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1368103) (lf 1080959575597277230) (lf 1368103) (lf 1368103)) (node (lf 9298023808193998979228) (lf 900812289685913640) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6375989279) (lf 90168208523300) (lf 6375989279) (lf 6375989279)) (node (lf 140204310388959) (lf 1062939679261065252) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 4765048839) (lf 3522863) (lf 1044943972181082182) (lf 4765048839)) (node (lf 130303739125925) (lf 95668115193886) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668906121) (lf 9371954894725486215220) (lf 128107668906121) (lf 128107668906121)) (node (lf 132506789388489) (lf 1107994370387132486) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10671480967) (lf 3195235) (lf 10671480967) (lf 10671480967)) (node (lf 93091568025198314593337380) (lf 112162400469046) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564368595) (lf 1130504670667014152) (lf 14564368595) (lf 14564368595)) (node (lf 140203773452463) (lf 747672310303211528) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 85837127663780156267462668) (lf 17046683715) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 106115288719541) (lf 8855301932278463594524) (lf 106115288719541) (lf 106115288719541)) (node (lf 761939) (lf 1130538755930636302) (lf 761939) (lf 761939)) (node (lf 135805995245751) (lf 7305739393590442262542) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 6715398561535624495238) (lf 954868679756505152) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12819226783) (lf 9298167911833444024360) (lf 12819226783) (lf 12819226783)) (node (lf 876645) (lf 1130512369261789222) (lf 876645) (lf 876645)) (node (lf 1024113) (lf 972867685371740196) (lf 1024113) (lf 1024113)))) (node (node (node (lf 9740205152082650513412) (lf 3359035) (lf 1108013059601662032) (lf 9740205152082650513412)) (node (lf 61026184060943) (lf 100066832859176) (lf 61026184060943) (lf 61026184060943)) (node (lf 130305886871693) (lf 7896161332227578953792) (lf 130305886871693) (lf 130305886871693)) (node (lf 9224444023324234301610) (lf 1130531064315183192) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7748434236364146507923) (lf 3342711) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322458773) (lf 139650862661696) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426915254295) (lf 1130538755527983112) (lf 65426915254295) (lf 65426915254295)) (node (lf 62129722695761) (lf 972852292208951304) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1581215) (lf 1144000075715338268) (lf 1581215) (lf 1581215)) (node (lf 2056381) (lf 8855247890182446678046) (lf 2056381) (lf 2056381)) (node (lf 2056403) (lf 1130538756333289492) (lf 2056403) (lf 2056403)) (node (lf 974937) (lf 6125057705276382412822) (lf 974937) (lf 974937))) (node (node (lf 31339370061861) (lf 1008918477656555596) (lf 31339370061861) (lf 31339370061861)) (node (lf 14295834757) (lf 7527172396562072010796) (lf 14295834757) (lf 14295834757)) (node (lf 1990819) (lf 101165472088112) (lf 1990819) (lf 1990819)) (node (lf 3482023) (lf 828753594659766310) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 286725) (lf 3227913) (lf 828753596270444582) (lf 286725)) (node (lf 57727112224777) (lf 116553870327875) (lf 57727112224777) (lf 57727112224777)) (node (lf 125358554317000) (lf 8855355984270085161004) (lf 125358554317000) (lf 125358554317000)) (node (lf 7047258149) (lf 10402529328) (lf 7047258149) (lf 7047258149))) (node (node (lf 11342520453) (lf 3244349) (lf 9003056061838852423768) (lf 11342520453)) (node (lf 91277957943849737030778894) (lf 117659019165736) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 44535523139655) (lf 8855446067257749012544) (lf 44535523139655) (lf 44535523139655)) (node (lf 68726792429645) (lf 1130537661385048152) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 99516339626131) (lf 3416479) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857884217955877012) (lf 131954818023496) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215151174) (lf 738675560435449868) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7584161873) (lf 8707908112678497615880) (lf 7584161873) (lf 7584161873))) (node (node (lf 1843393) (lf 86866653634590) (lf 1843393) (lf 1843393)) (node (lf 1466539) (lf 9298077834343338311710) (lf 1466539) (lf 1466539)) (node (lf 1810525) (lf 137998776008726) (lf 1810525) (lf 1810525)) (node (lf 958569) (lf 7969732112650693017622) (lf 958569) (lf 958569)))) (node (node (node (lf 1089541) (lf 3440925) (lf 118753162035248) (lf 1089541)) (node (lf 1044936279962468516) (lf 1135030262339436640) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 118210990497927) (lf 8264961095818015064110) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986815079) (lf 1130512370469748792) (lf 7986815079) (lf 7986815079))) (node (node (lf 42334217805837) (lf 3440975) (lf 42334217805837) (lf 42334217805837)) (node (lf 62126769446959) (lf 138550008840236) (lf 62126769446959) (lf 62126769446959)) (node (lf 53331750395977) (lf 1080981565829988430) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057627309) (lf 1108015261108060268) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10256777031044682629126) (lf 11677491246) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015777091751) (lf 117661971955796) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804653068487) (lf 1130534357749841932) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577880275) (lf 972854491231944716) (lf 16577880275) (lf 16577880275))) (node (node (lf 99517413531813) (lf 1008900885470511148) (lf 99517413531813) (lf 99517413531813)) (node (lf 8389107741) (lf 7379481348182792060968) (lf 8389107741) (lf 8389107741)) (node (lf 14832803997) (lf 1107970730551590934) (lf 14832803997) (lf 14832803997)) (node (lf 8389566573) (lf 7305658340891777351716) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 1351813) (lf 3211559) (lf 1044936275599687736) (lf 1351813)) (node (lf 24741897609229) (lf 109961632350236) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729796874249) (lf 9371909855430677545006) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781959) (lf 972886381565771846) (lf 16577781959) (lf 16577781959))) (node (node (lf 7527046286980775231620) (lf 3359067) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1482805) (lf 109963242962996) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 698134917183275016) (lf 14430134419) (lf 14430134419)) (node (lf 69826438291503) (lf 8707538817509052563464) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 237595) (lf 14227767363) (lf 237595) (lf 237595)) (node (lf 9076653868811560468630) (lf 8264852999531353325596) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288969) (lf 1130512367651176462) (lf 6510288969) (lf 6510288969)) (node (lf 1103514964915290292) (lf 738668409583337486) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 88859811084653856798556166) (lf 1080962874132160564) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4228309039) (lf 8855355982071061905448) (lf 4228309039) (lf 4228309039)) (node (lf 17114587351) (lf 1044925281758674980) (lf 17114587351) (lf 17114587351)) (node (lf 1148555359906676926) (lf 828752496758816804) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 10134610055) (lf 3375413) (lf 9002983994349209714758) (lf 10134610055)) (node (lf 1062952877763674276) (lf 112160789856286) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 13758980235) (lf 9371846809433940754486) (lf 13758980235) (lf 13758980235)) (node (lf 1049465172316979368) (lf 127553751547984) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1171597) (lf 3309929) (lf 1171597) (lf 1171597)) (node (lf 134702591025331) (lf 131953610063926) (lf 134702591025331) (lf 134702591025331)) (node (lf 121510599237781) (lf 972862740790706184) (lf 121510599237781) (lf 121510599237781)) (node (lf 1144045712696983726) (lf 74772159791112) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1302559) (lf 819740898585133084) (lf 1302559) (lf 1302559)) (node (lf 101717040857256) (lf 1080949679992717340) (lf 101717040857256) (lf 101717040857256)) (node (lf 104576584825608356753915930) (lf 137998641790996) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1144050111280365782) (lf 738671705970737172) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1384489) (lf 1080969471201927232) (lf 1384489) (lf 1384489)) (node (lf 4362543153) (lf 7527055302971760164908) (lf 4362543153) (lf 4362543153)) (node (lf 843811) (lf 1044926383417786406) (lf 843811) (lf 843811)) (node (lf 925761) (lf 1107975676206120996) (lf 925761) (lf 925761))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195149) (lf 1062940778772955174) (lf 77978150488493595035746308)) (node (lf 57728185999369) (lf 138546787237955) (lf 57728185999369) (lf 57728185999369)) (node (lf 125358554316932) (lf 1008900880974069804) (lf 125358554316932) (lf 125358554316932)) (node (lf 15906709733) (lf 138003205521456) (lf 15906709733) (lf 15906709733))) (node (node (lf 1138699) (lf 3522881) (lf 8781713156148537688168) (lf 1138699)) (node (lf 131404458746023) (lf 139649252048936) (lf 131404458746023) (lf 131404458746023)) (node (lf 61028331806735) (lf 9372026958916594040896) (lf 61028331806735) (lf 61028331806735)) (node (lf 110016824881924623227781164) (lf 1062977065811017832) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 810733704834072708) (lf 3408255) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 65424767508519) (lf 116561923440716) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038939215052822) (lf 137998104920076) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 132507192107241) (lf 6051207673089068548108) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 352291) (lf 1134993975838007326) (lf 352291) (lf 352291)) (node (lf 2056363) (lf 9371909846634584522782) (lf 2056363) (lf 2056363)) (node (lf 6510321693) (lf 891797948437413910) (lf 6510321693) (lf 6510321693)) (node (lf 7852597305) (lf 828744798566744086) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 1409392645) (lf 3359007) (lf 1044953867785797680) (lf 1409392645)) (node (lf 1400875) (lf 1135039055815114819) (lf 1400875) (lf 1400875)) (node (lf 126457260597382) (lf 900815588220796974) (lf 126457260597382) (lf 126457260597382)) (node (lf 7449927751) (lf 1130522266074546232) (lf 7449927751) (lf 7449927751))) (node (node (lf 10537246859) (lf 3211601) (lf 10537246859) (lf 10537246859)) (node (lf 11215908654132681343016) (lf 105564793733166) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 12396716465226540220488) (lf 1144046255204073550) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 139104127393965) (lf 1130537662861443182) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 118209782145171) (lf 12215148598) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802102669479) (lf 139652204838996) (lf 135802102669479) (lf 135802102669479)) (node (lf 8191327264458147414166) (lf 1130538755796418572) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389566549) (lf 8707754992490189996044) (lf 8389566549) (lf 8389566549))) (node (node (lf 99517413499013) (lf 1144008871808360492) (lf 99517413499013) (lf 99517413499013)) (node (lf 16980123837) (lf 9371729708147047514152) (lf 16980123837) (lf 16980123837)) (node (lf 6510338135) (lf 90170355744804) (lf 6510338135) (lf 6510338135)) (node (lf 1139548161054703804) (lf 8707610890496253411364) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 2617319431) (lf 3326247) (lf 9002983986652628320312) (lf 2617319431)) (node (lf 59926672416781) (lf 117658213859356) (lf 59926672416781) (lf 59926672416781)) (node (lf 13490512009) (lf 864790089736650804) (lf 13490512009) (lf 13490512009)) (node (lf 1908841) (lf 1130531063107223622) (lf 1908841) (lf 1908841))) (node (node (lf 43433863667727) (lf 3539291) (lf 43433863667727) (lf 43433863667727)) (node (lf 64324987412517) (lf 117659824472116) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135158293) (lf 738675560167014408) (lf 64327135158293) (lf 64327135158293)) (node (lf 110621361578709332299202606) (lf 7305649318299359805448) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1269907) (lf 15033720928) (lf 1269907) (lf 1269907)) (node (lf 4362543159) (lf 8264916049926136627228) (lf 4362543159) (lf 4362543159)) (node (lf 123709622493385) (lf 1044920335231418382) (lf 123709622493385) (lf 123709622493385)) (node (lf 8523800631) (lf 8781388847497343172622) (lf 8523800631) (lf 8523800631))) (node (node (lf 96218610196615) (lf 100060793167926) (lf 96218610196615) (lf 96218610196615)) (node (lf 8523341855) (lf 1134999473396236328) (lf 8523341855) (lf 8523341855)) (node (lf 6510321745) (lf 1098968479434702884) (lf 6510321745) (lf 6510321745)) (node (lf 8523849825) (lf 891802891542118436) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 13355901063) (lf 3359031) (lf 9003074066341757288518) (lf 13355901063)) (node (lf 1433647) (lf 123155906297886) (lf 1433647) (lf 1433647)) (node (lf 59928820162573) (lf 8855337980866691924032) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449976939) (lf 130852286480464) (lf 7449976939) (lf 7449976939))) (node (node (lf 1204243) (lf 3244397) (lf 1204243) (lf 1204243)) (node (lf 103916265447573) (lf 112163071557696) (lf 103916265447573) (lf 103916265447573)) (node (lf 16443482325) (lf 1062934733338279944) (lf 16443482325) (lf 16443482325)) (node (lf 62129856946225) (lf 828737103596027912) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10671546511) (lf 85767142006812) (lf 10671546511) (lf 10671546511)) (node (lf 1007679) (lf 7379454321087469649950) (lf 1007679) (lf 1007679)) (node (lf 2056413) (lf 1044920335634071572) (lf 2056413) (lf 2056413)) (node (lf 1144050110474928310) (lf 8560027921910960783380) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 57727112241189) (lf 918844280247222339) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115624304824) (lf 7527082324569524437036) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990885) (lf 1071947981182058534) (lf 1990885) (lf 1990885)) (node (lf 3195139) (lf 9076770951952484466724) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1335429) (lf 3244303) (lf 9076861025044543668262) (lf 1335429)) (node (lf 101716168335497) (lf 1080980466318344259) (lf 101716168335497) (lf 101716168335497)) (node (lf 43435608825863) (lf 9298122878036193493036) (lf 43435608825863) (lf 43435608825863)) (node (lf 16443613413) (lf 138004547862576) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476770955) (lf 3227975) (lf 9076870070726705397868) (lf 11476770955)) (node (lf 1071961176664260774) (lf 105564659515436) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100949364644900102929465358) (lf 9298167929425630068808) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127639757) (lf 1099005862830047336) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7822230220957683957892) (lf 10469531676) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 65424633159703) (lf 138552156323916) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610110881991) (lf 1130512367516958732) (lf 122610110881991) (lf 122610110881991)) (node (lf 16175186156) (lf 7305649320498383061004) (lf 16175186156) (lf 16175186156))) (node (node (lf 1400995) (lf 92369916117032) (lf 1400995) (lf 1400995)) (node (lf 4362575925) (lf 6641602578033813061672) (lf 4362575925) (lf 4362575925)) (node (lf 8389369933) (lf 1130522263792844822) (lf 8389369933) (lf 8389369933)) (node (lf 729145) (lf 9076626829067826954262) (lf 729145) (lf 729145)))) (node (node (node (lf 10000343173) (lf 3490079) (lf 1108015258624950320) (lf 10000343173)) (node (lf 11611234443) (lf 1144052852273938499) (lf 11611234443) (lf 11611234443)) (node (lf 48933703852103) (lf 918829986730311726) (lf 48933703852103) (lf 48933703852103)) (node (lf 6912794663) (lf 1130533261190987832) (lf 6912794663) (lf 6912794663))) (node (node (lf 10537246853) (lf 3391829) (lf 10537246853) (lf 10537246853)) (node (lf 3691421747) (lf 116559910174766) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 9298240000213807661152) (lf 1728595) (lf 1728595)) (node (lf 9298240007368015970476) (lf 1130538762775740532) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 118209782145159) (lf 13422362659) (lf 118209782145159) (lf 118209782145159)) (node (lf 105015642742935) (lf 139652339056726) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798001593970114710) (lf 1130493675953225742) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664576181) (lf 8707908114877520871436) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 8412490009117514285188) (lf 95668451000366) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12684992669) (lf 7379517376979811090472) (lf 12684992669) (lf 12684992669)) (node (lf 6376054863) (lf 1130512369127571492) (lf 6376054863) (lf 6376054863)) (node (lf 2089087) (lf 90165322580004) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4764852231) (lf 3408175) (lf 9076861034940148318264) (lf 4764852231)) (node (lf 90673421238059478307651596) (lf 139648446742556) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15638143177) (lf 9298023803242437673012) (lf 15638143177) (lf 15638143177)) (node (lf 132506789404873) (lf 1130534361642156102) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9961593105864873598982) (lf 3473761) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 64325255864341) (lf 139650057355316) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726248130400632852) (lf 85221278351368) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192058031) (lf 747672308155727880) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10478020865789331144716) (lf 16912769148) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 3825639465) (lf 7084360458003596869660) (lf 3825639465) (lf 3825639465)) (node (lf 123159866687688) (lf 1130534357884059662) (lf 123159866687688) (lf 123159866687688)) (node (lf 113039213249465437307715638) (lf 7969741115451901263886) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 100617059360903) (lf 900825483422752832) (lf 100617059360903) (lf 100617059360903)) (node (lf 12819292335) (lf 9298113868637915480104) (lf 12819292335) (lf 12819292335)) (node (lf 15101305049) (lf 828753601303609382) (lf 15101305049) (lf 15101305049)) (node (lf 1040449) (lf 8781541981979301953572) (lf 1040449) (lf 1040449)))) (node (node (node (lf 1188972292462395396) (lf 3522871) (lf 1108004263508508752) (lf 1188972292462395396)) (node (lf 26941189316623) (lf 94569274638376) (lf 26941189316623) (lf 26941189316623)) (node (lf 12249124504285601153036) (lf 963875879145553984) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 15906726059) (lf 135250333057104) (lf 15906726059) (lf 15906726059))) (node (node (lf 14161191059) (lf 3309935) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025301) (lf 123158187999296) (lf 134702591025301) (lf 134702591025301)) (node (lf 1761367) (lf 1098963530357309448) (lf 1761367) (lf 1761367)) (node (lf 7584211025) (lf 7969885227341442498568) (lf 7584211025) (lf 7584211025))) (node (node (lf 8191210140077751713934) (lf 1008892084880957468) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1548467) (lf 7527055295275178770462) (lf 1548467) (lf 1548467)) (node (lf 2056415) (lf 1071941933398343700) (lf 2056415) (lf 2056415)) (node (lf 7986913369) (lf 1062930883168305172) (lf 7986913369) (lf 7986913369))) (node (node (lf 31338833174537) (lf 1135017065582231619) (lf 31338833174537) (lf 31338833174537)) (node (lf 14295867593) (lf 7379562415175108132908) (lf 14295867593) (lf 14295867593)) (node (lf 1892515) (lf 1107976778201088038) (lf 1892515) (lf 1892515)) (node (lf 3293443) (lf 9076843009546522525732) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204363) (lf 3162391) (lf 1062950674377408560) (lf 1204363)) (node (lf 128105521160357) (lf 1080981565829988419) (lf 128105521160357) (lf 128105521160357)) (node (lf 98531217785703672605851654) (lf 9372080991117006307372) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443547813) (lf 138005084799024) (lf 16443547813) (lf 16443547813))) (node (node (lf 7453250302387237781643) (lf 3375437) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189365801) (lf 116559775957036) (lf 26941189365801) (lf 26941189365801)) (node (lf 62127843434573) (lf 1135019264605536332) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057823949) (lf 1130534364192292972) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 47830836371475) (lf 11544059948) (lf 47830836371475) (lf 47830836371475)) (node (lf 93696104703966975552176150) (lf 15033172046) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311441649815) (lf 1044920335097200652) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986913395) (lf 9076536751577721241612) (lf 7986913395) (lf 7986913395))) (node (node (lf 88253503491431971867082756) (lf 864785690951942188) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4094074909) (lf 7895981175048344272936) (lf 4094074909) (lf 4094074909)) (node (lf 15101305037) (lf 1071941933532561430) (lf 15101305037) (lf 15101305037)) (node (lf 2072827) (lf 9076861016248450646038) (lf 2072827) (lf 2072827)))) (node (node (node (lf 11074117765) (lf 3227941) (lf 8707755016679445807160) (lf 11074117765)) (node (lf 15771984011) (lf 95667980976156) (lf 15771984011) (lf 15771984011)) (node (lf 48933166964745) (lf 1135002771931119662) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257831) (lf 1107986673805738040) (lf 15638257831) (lf 15638257831))) (node (node (lf 13758603405) (lf 3408215) (lf 13758603405) (lf 13758603405)) (node (lf 12282388627) (lf 138550143057966) (lf 12282388627) (lf 12282388627)) (node (lf 14430150867) (lf 10402881584) (lf 14430150867) (lf 14430150867)) (node (lf 69826572574823) (lf 6789041405042750504968) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 963870385950048390) (lf 13690830915) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076653869361651925158) (lf 138554572243056) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288983) (lf 137998239137806) (lf 6510288983) (lf 6510288983)) (node (lf 139104664330421) (lf 6125057700878335901710) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 30239724216359) (lf 1135002771931029550) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564735) (lf 7896107275837910876200) (lf 1564735) (lf 1564735)) (node (lf 8523603999) (lf 137999715794980) (lf 8523603999) (lf 8523603999)) (node (lf 140204310388927) (lf 1071946878650023972) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 9597689991) (lf 3178801) (lf 1062958370958999622) (lf 9597689991)) (node (lf 103915460010125) (lf 98966650126366) (lf 103915460010125) (lf 103915460010125)) (node (lf 1044953874296258696) (lf 7896071254737473241142) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 132506789388457) (lf 1107994368239648838) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11745222791) (lf 3309923) (lf 11745222791) (lf 11745222791)) (node (lf 93091568025198314593337364) (lf 12214452278) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704738771155) (lf 891797947497889800) (lf 134704738771155) (lf 134704738771155)) (node (lf 1144046262788374758) (lf 8560036922513145774088) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10537312397) (lf 711654507528044572) (lf 10537312397) (lf 10537312397)) (node (lf 101717107974313) (lf 7822338307344378200092) (lf 101717107974313) (lf 101717107974313)) (node (lf 761931) (lf 738675560972320788) (lf 761931) (lf 761931)) (node (lf 140204310323415) (lf 7969885230639977381902) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 8486322024707362447522) (lf 963875879145463872) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 17114325167) (lf 9298239969427482083368) (lf 17114325167) (lf 17114325167)) (node (lf 827459) (lf 91269867634726) (lf 827459) (lf 827459)) (node (lf 1024097) (lf 1044925280483409956) (lf 1024097) (lf 1024097)))) (node (node (node (lf 1188989886728839174) (lf 3391803) (lf 1071986461069115472) (lf 1188989886728839174)) (node (lf 25841409253391) (lf 105564391079976) (lf 25841409253391) (lf 25841409253391)) (node (lf 15906611405) (lf 8855392024062220468288) (lf 15906611405) (lf 15906611405)) (node (lf 1941613) (lf 1062968269717995608) (lf 1941613) (lf 1941613))) (node (node (lf 1220629) (lf 3449251) (lf 1220629) (lf 1220629)) (node (lf 6936804533563976614036) (lf 13422411848) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 47834326425623) (lf 698136016963354636) (lf 47834326425623) (lf 47834326425623)) (node (lf 62129722695729) (lf 1044909887320621064) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1843359) (lf 810734798842003486) (lf 1843359) (lf 1843359)) (node (lf 1564851) (lf 8855256897381701435422) (lf 1564851) (lf 1564851)) (node (lf 1728667) (lf 738675561106538518) (lf 1728667) (lf 1728667)) (node (lf 974905) (lf 738672805482364950) (lf 974905) (lf 974905))) (node (node (lf 26940786647049) (lf 1008918473160097859) (lf 26940786647049) (lf 26940786647049)) (node (lf 15369576581) (lf 900814488709169196) (lf 15369576581) (lf 15369576581)) (node (lf 1089999768121016482) (lf 101163324604464) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3514795) (lf 91264834207782) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p35574 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f1c8fd8fa9032a18fc10c81e3065e47ba8fdcfdd1f9e47c431d805100fe2034405888911a2227442691f50e4247e63c48fe4a3ef09dc0e351f587e2063431b81c908420c2c27b876ca3e709bc07151e98c6e06341f88805101a202c481888911a2237444e884d0842071c27b826f23d21db28f8cfcf1fba01448f7cfe722e6479a8f6c901100601fa8f5c89b23b2071a8f4c5f90e3a1b842f4866f1fc5479e1f8863309f210828f2c0110c3a13a420651e382be4786008801b23bf13ac08851dd8f0e3f928edc78721e63f928ecc8d11099475e3bd8fe6a3ab19043b891d38bf21b9a8e8c51b0a2a1612004d13b11c1001e0368fa900de3f3c31b80671e8e000c0008007001209dc8d781c702ce213c444889d084213dc27c813d06623f9a8e7c279038d47260e881cd03ce117c3098ed1086a113422b8fcf1fba47247f18fcf0c5e01441f891cf22e610828e7cfcf00a213dc27d8f8500fe18bc028880d1112227420f84911e8e47360b7813ca3970b5c08251c99da23f74028819500fe2034444889d239613e48e451cb87e2108431991c99fce472439087911fc947263b486db0bfd14d6227914a8a6714cc2b98534a38f01c487151c5897e14c28e1c7210c3a17fa8e0c61d09d245328dfc317233d46f601680291e3146ee3198505084146e6468880aa36f018404643458c8e0194218434386860dfc1a251b58c22199a8d9c0530122003a8cfc18d233d46c613786e2a35f063413b81c701a246b642491ab91f6205a8d4c51f0861469e00a801102714696008813aa34706340fb81c72343459c03e519f8c5601640e4519d831a03c418681c9233704a4425919991ea2082184c06b085d0c1618483770609230e03888c28e93147421541418ade15a41ed87c4827b050400d813c8e8b0d6456246bb8e9217bc3a246b78d7617b435b47c786fa0dd43e3485591f22152640c7310e6632028cbc6210375465619d8331044d464e2718584a3231c843a1518f86560c941c9518d87b20f740f2518b87ae0cf28c4c0f3027523a644488e88343062c01882530341461e0798114a30b03cc04a80248edf1c843a3476b8ed617d43b7502da05640b43759028a30706548c0c64903c945fe2ce859f081d22161b98891110921ce47f8872a2fb1d443a68aeaa2f71304395517985ca043a8bbc197046e00928bac41f22e7455403f515980a24562846c30f0391416631b841f87e2107a828d0590f1e1e348285059a0b21e64846517187e20174210516f85720e4a826c7790eee41328b6c045022145ae0ca86450bfd45a60e491678dca200a8b2c43b22a5458e10b864500c607828b0c07b107b20f4481880490c723ec431515f8caa071c37288e0a2bb240442f5153a28e454c03d515ba27622b28acc3f1083e455e03d91559126454e4808802a2a31dd473c514f888e10e467048b991fe22e28a6c459229700ec20651498bfe1e8c3938584a28f0fc40c68845112607243a88420a28b115c33151438c7219928a0c34f15d144fe1b9888b121a21f289ec83b2277240444951398316068289bc2950dc144d63d187230b0944ce39f87b0a26303cc088512f8b960f843e3512d8f42171c3b187c4a25705241e580cf02d544a639d87350bfd1ece3d083d50b861f1432083af0b421ecc893c673023144962e191238f420f543e351218a16447e3fd8832a23b16a43d941198f3e1ec43d987210c2e17fa089c113002a046288dc1930072187c17a821d0371446602284088fe3003c3f887eea22f19e4235511587be1f22889c613080d44460ca832d0432078a887c607034144361ed87c289df147421844e189c213bc2c2510b85820e4a884c5a30909441e0228114a0ef41dc82290470f02412a83bd07720e61e1483e50778f321e0c83b51058a3e10ca881c3b5077206ea880c0f3027d1f263d087c890f323d443c50ff8326011c01242eb85d60bec1c950fd889a43ba87dc903103523c648088f09aab355c6aa8584a1f343d447150f78c42011c20550f5920620f2879c7210ed943c61638364a1df18f421750ed80860bf408a409f82a2027a81cc6250c4e40e286bc3d307dd20be86b882ea1d71254874c7fd1069439e3d087c6a1cb19cc36f50e38c9610ba870c64903c5437e0ca81e4a1bb03e409c50db8e5217fa86cc0f30271435e48688d2a1ab08d414d50d38c9610ca868c1950c960792408c8fb1021228e48688a2903b23d440e48ef91f623ba436c7210e812006400886ca19f16841da90cd8f3e1eca461c64b03c5230646988bd921a22f2454c82511a91ff63fe88a890a7241c42947fb8ff6230243ac8c311b221d2865c3ad2175432643588ff104d1f0e3d087c2a18f19cc35950c5846a0a5a335c63b0cc519a633485eb0cd5430e2fa85f90dbd43062f585ed0dbd42fe3208768a17b065c0cc8392a17708d413550b988ce161285bc79f07721abc3da50b5911a20964838824a167069c1d8826490d3241c43450b18a7a12e426b50af85c642a2856c06f085d42ae15c90a9846a0ec41c950a7856e0c7246dc61d08191b9648088448dc71b8c2f986e4911f2004447485d900221723f6c7ed11b617a242cc8f910b142960798024a14712fc27a4905920e2412850c88b213f2434417509d922620de46c883692172434485482b8762099a3ffc7ff1055426e33e838d0b09) (ReplayFast.packedGroup 6 0x79c923863700ba06341f882770122071c8d78847109e059c48188890fde227421084f7231204ec7b680ef005e003a926cfc71f9e0fc408d805b248a48f47d48637061a462c22e8fdd09f6108444d88d1109a47ec925c1f11f6d462e7d48fc701d23edc7a381f104ee2edc5d3918b07ae0e1c14a5249a4263f1a923c0e91e8d491602d8fc707e2079c10d8fa9031a18dc18681c9109e222444e842109ee13ec7ee845d1f6e3f1c921c557030e0f9c5765241838e0acc8aed15d108948fe1bc8294a47b18fc10d923b88b648d2919c901103d48c618681c8a2a701048a952278a420cc409e522385ee13b43a3522186620da290ed1e723e242360c6908ca43713dc3b5521981e204a2907c7731fc946a631e91a889cf175c2738558a35311448d4520d8bee0092905c3f1062e46ec8fd91f1a3b2226a8f7c60f008211348a9c48308154446240847b0b0921ee30992228a47148c2c246c58baa155a277c63b08a213ba03fcfdf0d8a01fc918807f03ce18040ca863f03c6199c185887b1fce489c7e391111f0a115c2268fdd24523f3a43dc63f032a01fc0f392328bc3455400045df80a2479a03fc07f0bbe47bc90543398e4a0e4a03fc5db22a6177c2f083391f52013c03f43398bbe18f40ca92212432177a19ac33506720e4a2efc5e10bb63f3c02885df0c7e18e431d8fa91fc647c48ff807b10162344426921d038d177e7e7887b0bbe482e90d8fdc8bbf01448a991ff00f6177c7d4920b1f6d177e7f380510bbe47fc03d880d111222748dd8f85222247263bf8fc690f73f3c8a9860110f647247d480511f6e0004905c5e10bb6202c468884d038e09bc13c8fe3240f1c3c8fc51c9832a48840ca8fdd1f9e014403a91c890f701448a986010bc2177c2ed91ff22b201ec402880d1016200c481888911a224043f7889d109a21ec432881f084213dc9058fa9038e481c8a2520b832a48840ca8601241619940f086e9241a09bc1598fb6a41747fc7db920f0c0217842ef87210eda0c2c0e6833b1f0a482c0788f6d09da1d1c163921f87ce0d6a8a9d0fd0bb63f3c028921f0c7e18ec7d48fe723e247fc8a9521f80a23f843048fe50bbe176c91d8fdd00022034444889d23ce3f9c39085df0bb62034405888911a22274426842123ea13dc27d921f1f5148ee02891ff08ae13a403d880d11122274210922b89ee1552362cfdf24561b12914c6332451237648188dd0bd148e60ca81e2a45748ac0f39236a46748cc0f152378c7a113491ac6130ccd48ce19792271f8d23de44d86cb11a223da915cfcf03ce489c7e3922b24633ea4917c1f31f6d48b627982f70e8d48a602883f109f648a4210522b80a20fc40ca863f2222078c7c2830b065e3f9c8dd85052453224c44c890111ea200c4108079000a04a2913c2091f6d1b167ef90fd0d89489613b8fb680ff01fc40588d1109a071c903826f0c7a3edc13c91f91fc5423631a908c810319cc35a400180fe00040405223889a198a910cfc70432484619781e2a40f1c3c90e8fe2a3f319cc37051ed82fa0da28f4c70f0c721b82362cfdf0d8a47a28e4c07f101a202c44488d1113a21948f681e303ca47241378fb7228e198a8f6d1e71fce18fc1f8860f06763e1427d84210c5e3f8c38786732286073437051478dd2480a362cfcf0c1e481c7e392111f521b14013802b237a47fc7b68fdd0906103c27991f88d8b18dc0c6805123da071c13783f100f64564402880d1006240c444890111ba22748a38fe70c7647d42fc871d0bd21b147f192158e1e1b828f6c05123da2112908c05107e2065431f911104323e140f19173865e3f9c8b991baa40f01443cb8fdd23fe01ec406880b100622244688901113a21349038fa90c6e451c7f3863b242247d2903c0510f2e3f748ff807b10162344432887b0c1e065431f920706160d3c0f2826f1f6e0acc3749144a40f481c90a521f8eda0cec7c251e99fbe43f48f4521d84f23eda90dc77d1fcd48668f792138f2e3f72900c18d0c6a0c5c0e451ef8c7a114421751e99fc23f7c7e783f100a247bc8ff807b101a202c44488d1113a21348f4830b23f63ea49008fc7065e0cb47f391bb1f0948060288fdf23fe01ec4068889113a0fc49008f8523763f9c40588d123d20c2c43d9207a40e3eda904c04523f9481e3c583e71fca0d6c3088721058e13a43a3520180a247fc03d880b11a221348f4830b23f63ea44329207242947ee0c68637039147a602891ff00f6202c4688865109a2034444889d100a240c3f783f123f63e148dd8fe70c7648247d4818d0c6e47a40e48421038e45a47db812109ee09bc13b8fc7001e3d1c04780e302fa05fc1b486610aad47ee9098fc723f648047d492178c7e44428fdc80b11a2219442692070a423ea409e818d0c6e071c7db827723f5484e90992158efe3f9a909c63b0a421db4908c721241f1e2c7f2520d87ce3eda905c125001e059c04780cd01c63d1a904c63f032a078c0f2821904de3edc9028fc6a40f18fc0ca911106763f1c0f2826f1f6e4816381920387ce0aca8ffc027005647fa900cfe70c6e06341f88dbf100a203440589031112234446e889d109a10840e481c709ee1d4c137813d0bd219b43378fe30c721b9c1f085cb0f8947fe7b684eb0c2647f622b840ca2d30634186916900fd47ee0b78f46a3df3f3c0288fdd0f2e)) (q (ReplayFast.packedGroup 6 0x469c913813b06160ca47f384f723f6213c4228889120223f442f80e304de0ac41278fe10e1e3f8c14b823d0f7217fc38e8756813b18dc0288dbf1b76102c20685a309ba1b1423d84791e323f84127809d1e8e09dc8fb868ba2ba0ac204ec16f0d162114480885f013a207e07187ef84de0ac2362d1d10d8a1612345c637031a47ec0e3830b04de04e4336c01f01c5024e7ef8007086a184c33382191f5218dc0f391ff00a201dc049880b23b247da093c3170a0a466c8fd409380a2001c7ef84350c26199c33182191f5218dc7c292091eda03c40c686e903ce47fc1f88dbd1b7201dc402880d1016200c481888911a2240447687ef103622744268865103e003c8fd81c7011e0c2c18b8313062a09c413c8fe71fc61c3c7f0866d00823c64049824f056a0f8c1f2836506e60b1c43f8105120e1334452855509ee108c09385bd092d19b67f08dbf1b76102c206846d0b4613742748fe50f5a1e9c30489570d16009433690db01f949063de876aa457063492042e585ca3f3a914c4e90aa948263099208a39321144809147900601da172cfdf0c260b9220bc16f02750b9620b918b1da23ea47e38fb703e218dc02e818d000e10d47ef91c91e8e09dc0e388451092240447d885f102e451c33186391fc6124406a809105c9472620b922b23173ea47e38fb703e2017400384351fbe01d411286690c261ba433386390c763f8c7f38279211a2fc6422890110be480a20bcfc7000e10d47ef81950c7e47247ee918b00a2016c02b84171da23e147a3821b236e199c0f091b5006e00d47db860f05123f947b683051e323f8413482d7049e2fc28e4c0071fbe10fc91e8ed080ff3edc7ef8fc7000e10d403a91ff041201dc30988051206206c03f840d008203b28c5cfb71f8e462c91491c91fcd48ae0748ed0a41313ac904487d921a21f41b952299fbe18fc0ca8007086a148419d876d03c617bc0f3821b0cc63b448ff80770c7e065419d81e504de078c0f3880b11a221948a35213904223d4404518b9f6e3f7c91e8f851fbe18fc0ca8fc71da247fc1048613228a01dc402880b1006240c46889011036219440f807f2412462c18581e504de451a8c5cf851eda03c40038435245604a203fc4cd09d613a47b68fe501e2472a003cfdf00fe001c0358f4700ca3b440388fa9009200447db81f304ee184c00088051016240c46888ed109a21948fb85e30bb618c47f1844d081621ec23686e90e1e0acc7f087e10d1521ee31e887aa2d307dc8b440cd831a09dc00091670385001e03f8fdf1f9e462c00380631f52017c7a38fb704ee01240308f850c6e063411183f1019a3f7427d84211136234442681cb062e3f9c8d9c63b24750b960758f18819b018c7d4805f1e8e3edc13b804900c23e1431b818d044611740758f19019a3db492981cb06160da40c191e0819b03c401791b2800f3f7c03f8fcf019a3ea431b8ed123160b947db80671e8e01240f991f7108a2404401807b23fe001c7ee51f7831a07cc8fb42e5819a3e147e78fa90c6e0fc402482e51fba13ec21088931202200c7db8ed103e600028fac7210ecd0b9676891ff019a01cc7c28fcf1f5218dc1f8804900f22034405888911a22274426842105ca48bc02491fb0246037452c42e580923e147e783f123763f9c31d80cd1f5218dc2108073031a079c8fd81c723ea3edc091826f0bf209e47f186e10cc2037453240cd9da201b47c292451fba01a47a3918b043218fc7e78049003a13ec6df8dbb242603340018f6d24520d9c1b481df05ca0bbc1e9826f07260a2c7f192498922492c932522986160cbc9148fe6a48b462c8ff80691e8e01b47c282190c7e3f3c024801d24270fc46df8dbb00f22034444889d237649947f38fe3065e0d9c1b481df07560f4c145839305ca0af47b6876d09ee033601580f1019a01e28c5cfcf2426018c03080851f523f1c7c2830d248a462a912c4fb24a9484e7e78ed124923f1c024921300da019c7d48f4723fe18dc9125213a3fe3f1c0248f8524c23ea47c280110036484c275811108ae499a935c60f24d319cc38786b4a4cf06142ac5213a3fe01249098078a4cb18bc248841ea4270fc40248805101a200c481888912021fbc44e881f23763f9c22b9212819b200c480881f101a222444e880512061fbc1f88421024e10742f380cd001d484e7b680f100d23d1c31f8049126e484c00791b50e42074c0e7876d156213dc0658126a44b48948d152638bf21b8292ac3f103ee4952930c1f700fa459c8f652558c6e49548f6c30d23f501fe03f8ed11fbe47b492fc63d08aa10ba92ec195118549668d680d4a43b017490e5257875a0992909cf6d1f8e3f9418282d7158d47b67ef807f1da23f3c909845b0446495c7d4866924b23e1404680351e3203a47db8f4704ee2ac48f68329052a0a7411a870f1532496e1278fe0a3db47b48d352598446495c7d480eb1e32023401380371eda03c40748fb71e8e46ce31b805d031a0fc4048827723661fe43fb87ef11122344481889d109a205421081cb0246034292bc1950c7e078c8da832f1fca1dcc7f35255a3e21082929c63700ba0fc44278889113a108427b924d89d61552925c0d5248f46ac44b52139f8e3f3c075924d1f0a491c925845d242549462f686e0a49f18ec332524ba47a3ea49258a80a48f086c7d48f191f6e) (ReplayFast.packedGroup 6 0x58e7ee81631f8e0794768881b1f0a01bc079813f066223a64748fe6903700140268dbd1f52206c2fa85eb0c8e488c7f387751fc9206e002820d1fc601ec405c0050c56202c468884d11fa206a7f1d1bd23c63f3e225842e9e8f013c0268fa91f0a3c6619688c29b7f18ac8fb4dbb8f063f9a47ec06b086507960f28fdc903747dc7a3452791ce0b96468880b000107967688fcf00a20014220862907e20b940b18fc703ca3ea47e780051da2001c2938f8523ae01440028629041a489c910816f07c63d1c13b87092455149e0b18fc703ca3ea47e78ed1000e0014106844100a2482c7f385271eda4774409c7210c3a48b2293c005041a2a1c2208051005603c403e88051016240c468881b109a47ec185812306ce0da452c82c7020a0604266855283cb00147e7862907e23b44220805103ca0b9627b82e50841139e324921083cb058c2938fc682c71e540024007800a193c11480071f0a01b40b181718c9644120b1c0050c9e08b40038f85045201b40ca8ed1041a36fc6dd8fcf07e218a4220805109ce05c427b854b0842224c4808803215a3db407980452262009403d91bd02c602648e8417189ce01440028441065a01b40ca8dbf1b7604fc09e801f002a03cc07c81671eda42b4406880302e205bc44489011e8e227440992651fc619140f2826f051603441c9809107da3c641b281612152031c0bf83f70aa5139e0288005088218a41f8832d00da06547ef84f70842224c4808803215a3db407980511b7e36ec27391d111fa009c8de8099004942b60288005088208347f0c02b00f53f7e2ab817f027936f603890d28a4f00148eb8527000923f6002862907e2110410688fd09ee455c2104db9900601ea47ec0050aaa13b48ee4007800a193c114800700e2192c4748fe711eb147421948e98ef60012003c007086a3b4402680050c9e08b41148fcf07e218a417291bb08423f9c27b85278c920cbc8ed407f901a23a432a40079da20014327822d0452001c185852700fd2086474880c8a4f013400283f10c52110417291bb08423f9c27b864923b50b960028441041a1782049c6ff0ca9001e003807fa38e3f3a003c04d000a08341f8844122e62b6a002cfdf00fe18f40038435000a1b147684005812648bc7ef807f0c7a001c21a8821000a024c0278fdf00fe18f400384351b7e36ec18b8fe70c2621ec3748fb705ca0044035840d08163d1c2d1827711ea10ac291c5270a4523d623d84791e3246f47f08077049e211640582b111a22192272c06f235100167db8fdf00fe18f4003843509ca3f9c47e8fdd000a20868568f84800b024c0c6804f0c6a072442588f510422114480880309fa001247ec093031a013c2728fe70c6a0724422890110063f7c8ff807689cb001c21a8fdf00fe18f4049804f031a23cc7c282e500d63d1c13b81c3108a212c48088f51006208427248f380de14ac21844e5800e024c0278fdf00fe18f421a84e481273f7c03f863d000e10d40498fa891db01648ce48178b4613d2362c065085d146621a842e89cb10ac27b80058252001403b42e580fe001c21a90ef1fbd024e038842e80ff024c0248fcf07e23f7c03f8ed100c2018c02f8f851f523d1c0c6863709ca18e431d8fe31fce0a0c2488505062e0b92272c07f1da213947ef8223247513967e7809300fe3b440318fa90c6e017c7a380611f0a01241f88fdf1f8e3edc0f891ed109e222444e84e50c7218ec7f18fe70922141421144e59f6e024c03f8ed100c63ea40308f851f8e3f3c02f8f47009207c413b91ed108a240442f84e5000e10d47ef86670c1e48147f044e5812601fc0418ed080ff024c02480111f9e001c21a8fdf1b7e36ec21f8fdd0c264824205840d1eda168c26e807f0c4618fc31c863b1f523f8c7f3818d1f6e07cc13c8127038e3e14424806711f63d1c40b849101aa024478c847b0d8901fe7e78007087e3f7404980111fbe184c21a840d09ba102c2d192091eda01246df8dbb0cce198c0f386e900fe08647db8fa90c6e13947f381271f0a019c7a3827723ee2114480885f05621b1423d847924b63c62272c0930092001c7e7843f1fba3f7c21a86130cce198c03f8fb704323ea40f38011081a137420585a323ca3f9431b818d0dd211b48ff8dbf1b7613948fd81c7061609e47f1870f1fc218243d388ed1e3211ec2c28519248123b612780770d1e201448188ec89cb47fc8e4407f800e3f3c21f8fdd012601248c5806d00d201fc7c242e5839647c421140939f9e001c21a8fdf05ca024c7ee843f09ca3b423abc9011025146e47d88f28127001c21a8fdf0126139611183298076023204ec7a70d1d024e7688fdf000e48247b680930c7e3ea431d8fe71f6e07cc0938f850c4601440c686391fc609e40e3884911f6205c3098435013a010478c832902ce05bc7a3809101a10ca600384351f6e3b447ef8613012618fc7d486391fc648247b6863b1fce07cc0938f85013a00542f985f51b7e36ec8d3813b0652146c28a87c909ca444c2ac85d70d8a1d5c23c86f90f720d7c38b8be08eaf1d1c90744e580261394201846b0d8902760f98dbf1b76102c20685a309ba1b1423c8fe10dde0272093c05101e2049a049cfb71da2024c7ef8007086a184c33382191f52198c37481e700a202740208f1901da005c00a80131f5218dc3748fb702de))) (q (q (ReplayFast.packedGroup 6 0x48241f38f51060a3cec16b8c5b030e314a8ebd1b723ae48248fd51f78e1a47da8fdc061085a079c10d80eb22f246048fd91c10f163d428fdc21b03ce0d243868557030e47dc7b291c107ce0c147d882d7189d47de31b827723db0f9c91551d7a38246563c58fc0a2f33d147d38fb512d6015413b84a322bb155c0bf813d07ce0c2c7efc2b322ba070a6e1c00503220184216808d01d6079c10d8dc31fbe2bfc24687971e913f7e2168f4512d63dbe2478fd713e73ed44f9870f0e1a2c1a6e1c0051b8610dc8c08f491f723c6c7d58f6b891a371e13b80910c6e468a6e1c7971fa125ae7a28f1701223e9c7da827700aa3dac06a80f3235604fc424830b03850646030808d00c2371c6e18dc71fbe0184216896b1b8e3dbc0758191091a3d2c3c18f52832306442eb85569edf3dbc7efd1951fbd3dbe7e987831fb5371e4b58061085a2bfc6e3848d1e921e647a54dc79fa61e647e849f39e2e475c7da496b80c210b46e389f312d610e42468f4a9b8f42d46e1d18902fe155a4f9c34900c210b485a89f308723dbc8e083051fea0b5c56549f380c210b44b5d0b51fa647043c78fd88a0746047a48fb91f5609ee31b827704e745e482c41918f2a0fc408d8fbb1e96370c6e38ff71e3a3dbc02b8633012200bc20f8897113a46ac06a80d304e609ec0b3813b01de1fe40c889f30a0605a441887f5072a05540b2896aa3d711b42378fd523bb186420551db805e1fc28ecc70b0e0a3fc28ebc2691faa093c54c4f6b9f6a3d147d38f6b1e2e063413b8055005e024406a8815235621240e181c70616179409f80ef0fe14746113909b216902be0578024a39f46047b38f3b1eca46ee8e4863704ee45e28d7c48d09163d3a8d1c0d5235a071a85ad0b51fa210e47f45179913a213c0e35173a2e63eec0f88faca2e707e41058fa2a2cb19140f051458b9a155a899cfb50e163f4a892c167061604f2887cf6f08723daa007c81d001d146e28d86caa16b110c21b8fd2a137192c218504d8c7a10c26dfc0cb0fe136ee31a9164921b01b48b940cd83e60332483c055235d240e02791a2920318ac85a40938c06024a47fc62f1b7523ee02e922491f31e9484d48eb809636fa46fc04f23ed234602e920a919f0fc48dd48cb80ba47b207ac0f522f123263ba904c918f062c88748918f3e44ca3d9c7b322492226309914482b3051c0ac416b829205aa3d5c79b0f5506960c581a4833f062c0cf41a38316068a0adc14702b505760a3815c82af051c0ab416d829205b20b4c14902d1072e0c681ca838706340e1442187e210820e3c18d038d07160c681c48f771e743dd441d87e21072211c3f1084521de44888769073224441c482d912220b23fcc8890ff120664448818901b222440647f791a21fda44dc8d11135228647c88a090d723fc4354881920e22023fac9070fe9220e486888290df243443743a991f60ea2458c8fb1161203e481880e8fd724043f5467191d619c22f4c8df0bd1159e4678566910f232c2b34883918e159a440c8c90acd0ea644383a886e7220c1b9487f91020dca3fac87f06e5003e3fa800e8fe71fcc00747eb8fd6003a3fbc7f7001d1fe63fc800ea39318dc02e91a9891a107a8cec6430855466e02b9264a32f01748fd45df887e177a8c6c1952319464e0c99196a2c706548b1517b8f4645ea0d0c60b0341416602e90588f8f170c3e3511d8f3e4472895c5bd2255440e0c9910281fb053c07e472b8f461caa120c19704811f063d087c08f8b1e843e241e1832a07820efc19503bd05960a581648377064c0dd41b9832606e20dac193036906de0c981b683bb06540ee467d8f4a19f23d8c79f0f611ebe3cf87ae8f5b1e7c3d642c583320b120d9c193036505de0a681768f6b1e7c3da4fe380da3f8a479c64711e5462e0369216a25b0f6c896512f8f4244ba868c07121a142de2d490b6a303015c02e8f3ea2e7065409e80e103b909b619890f284d309a41bc826c91b3113c21748cd8ace0dcc46c88cca16b07d485a515f88a601948a9c643085d4416229851d0689438630c9152a1570f5c85548d991b2220a0f1c21700c606548b1864505160a3c0f150db80c6085c273484f9112213a049c20b01253c660fc8f189fbb119c24241e383c6001e1918392800b00143c98fdd000a47748e08006a16b063413c86f522bd42b601d8459236d3f9e32086730bfd3f962098aca9fc7065419d90e08013002432a4fe182c2031a7e3c32f06d13ede0ca832f0c92077a449c8931202200c03c44e7832a139a3a4c6470e9122de48388b69f5342d41f441e587e207927c2c649065e43ca7b6c4f12325001e0038fb69e8f1bc432a41c9831a072278cc18d0c5648c2768c3b5072536ee0c69265050647aa461c06d032a0cec8c040079186001a474c0450049230e3c98004903701347f092132431202e0ca8f1883cb13ec2104163831a473a003c1e51fba206c7ee8007086a00142aa84e923b9001e0f28fdd10363b447ee800703ca058c7b68dbb1f8e00ac0f28fdd000e3b44002820d123a3d1c4748005041a01f4323880b1f52065419788c29b7700ac7ee8005041a1e3c3c18fe51fce1c8428e86470eda36ec7c2833b1f52013c03e864710163ea40ca833b118536ee0028dbb00560014106804d00fa191c4058fa900e210ca0b1c1e51fba058c40dc51d11d1) (ReplayFast.packedGroup 6 0x140f3896b091a3f4c7d38dc722663ed478b862b224a212437288b111c21954302803b1fb247ac8e084b523023f424b5c90700a6079c075896b1606014c27d850317ee3eb47d18f0d8c521c2c20f8557112e17348d64bf7a2f2048c06b496b9fa63e9c7da8f170c56024462d49079f06123492945519f7213f47e140d384ee071a007c005001e034c79f8063213615447a647f384360232069c191001e3cf4483800500b2034c9118f450c6e184c7fa846d0fe6482c2ab866924763d4c2e686e90c7214148d7842322b612c23f9c191001e3cf4002890701a6488c9048f3b23823d447a2863703ce088c7a1830505ae3f9447640d39e9a3d2c1a291c11ea61dd47a8400f81a6018c007855184360ca2007c0d300c6426c4838191000a2fdc01d91c100a6023410b915d1e1a03ac7c380910fe612340078551229a061c30c91d90e360f9c63c47f3800a44cc786915d07ce00140758f872382003c2a8914d030e186438d8af8801f45747f784cd09d6443c18280f1005e0b5c082892d001d034e48381910fe625ac0698557030e0dac1b482b92382184c904920b060e24a61ba834681a7001448392250fe625ac0c880eb1e1e20641f8805301a63e9478891c10c2648240488fb1229a3d9418284cd01e200bc16b8105001f24a400740d3800a241c91287f312d606440758f0f1032001424683f12382482406991951f65034e0c6805304ee034c78a8f69012203c4017922d01a9034e0f880d29033014c07580051f4e3ed478b82770e1a02442ab85cd1fbe20647eb86392475206640c80d49fbf11b47fa4f7d861a3f7a787cf831efa3dfc787848d00ae3fd413b870d012211b406a8757115a45142584ff580763e06309840a92d71fcc483896b04463e948e0878b1f6125ae0028191244a079c3f982231f02014c7fa8fc51f66123431b896b18b53fd60028191244a079c3f98223120e3e04029830d1fbe1234069c00503223e04029830d1fbe232c426889b109246ac42390fb0c6e108c07591f700a63c4c04891c10c2648240698fc1229a3d9c08f84cd005e472a7efcfb504ee1c341f38fde9f033e0c7c08f7d1efe015c8fb47f3a44a241c0c8800517ee014c7fa818d216a47440758f871e1a1fe4048827707e2123406a91ab112e212421181cb02421fcc017924d221d474685a8005120e47047f7819117ee014c0758f871e1a024462d848d0f0e3f4a85ac62b0c6e3f4a7facfa708723eb27f7cff508723f627c3cf1d08723c5a62dc2772345241e0028f87120e316c7a49223086e3d127c3c03b00c6426c046821b2169241e0028191120e489485a8f870c26088c02980eb2462485c048920b23a210dc2468fab1fde18dc13b850501aa491c21151d18c26482c0298fa704ee47447ed8317039621248d580d51fae496631c8666a41718ec33351d18c46199a40cc4b1103222ca483c005032247447c3920b00a6241c91880eb242e02449308437091a3eac13b92591195498604880531f4e0c3413b81c3109246ac43180d50946480a8e8c03b00ca41348e8808ca4b7015c7c08f7d1efe07c413d52558c02102a929d2531ef9371e3fc8dc6a4a701547c18f891efe07d413d5245861a45e2920cc21024630c2918cfb9086e3ed2917cc390246308a8fac63b23e945ce8b98fcb1f4a07d47d9522da3561fca915cfd31fa21e647e2522781e200bc04887f09faf123c2468fd691b713cc46d522580ca10b2911c0652099485e78b84371e35241e9058907086e3ee40f88faaa423172c0bb520f8b861762905cfc5086e3f227c3cf87086e3e0a8ffc467013d36de6da8db70b092fde7c484391f05064601d8190920f3e9c7e281f11f69035e02b91c9112e46ac06980d7012209dc78947f99fa63e9c0fa8fb4832301840028191085a1fe404681e70436088c7d98fa51e863f1431b805504ee12345fb47f980c20234030842d0322001448380eb0ff2085c7a18fc5239f123457f47f983ce089c3fc91cf091a3d2c8ff8f490aae05fc913877b1ea547fe7a582270ba22c140bf813d06621e047a951cf9fa63d147d38fb522663c5c315805504ee44948f5922b109222c43f484b49b8f3f4c7a28fa71f6a44cc31591250dca238432a860321c23f52483c1e700c210b40c88005216a3d348ae8f0d042e03ac6e3848d1fa63e9c78b862b0122241c91481671fb2489c3ba8fda97ef071c42491ab01aa25ae04880eb1e291fe60f3896b0ff22fdc8ff85cd0aae140a3fccfa30ff245e48e7830b220147fe5fb91818a7e2c0a3fcd18107e23d047d18f13031a41648bc8091005e227418587f901de04fa8fdc46d095d371e7a68f0d12d610e48c08fad1b8e3c725fbcbf71e963d1479f870b23af370c82c4bf797ee12cc45686e52276475c7e990591f59475e8928fa7230246de314841ea24b015413b862b038d2fde899870b1f5a18dc5fb912522f146b645884b28863190c218515d9f9610e47e24f4d9e9610e47a24f0d9f6a10e47dd4dc3a2b612ca62dcf4908863d2a5fbc05504ee071c8d680d683230184002842d0322370c8db81e7043603ac62d915d15fe12348d78f410e1a0f9c8eb8f0d1e8231bc38782691e9a093c5fb51d7830e155a8bcd05923e2465a8aecf451f4e3ed402a82770e1a457262dc06101d646dc10d81e7085a0d248bc91d7094212342098f412382)) (q (ReplayFast.packedGroup 6 0x190c38a4ff3876242ea7f6c5331ff20884848908b043a1e6482b4f7d8a663fe484590712156424421e80eb1efa079c10990171fda40dc1a290829efb3fdc2998ff900723fcc0dc83b11ef93fce85585331ff2187c7f94f7d9fee42ec84590712156424421e8f7d0a663fe401c903721b6405c8698feca1b7018c04650d383ea09dc5d350aba0e2422c8558437210542ae7f690830a663fe411086151efa41c407590aaa16b088401c80631e9542ae24690371e7202447ec9259212d3fde7be90710a663fe401c908b206e03a47b1908300ae10dc2468ff7212208847fdc615036d3fde314870b083e225c45891fb21ed3fce8488fefa1161e3484c4fed81d23d8a7bec45b212214cc7fc908b0f1a42643cc911b20ad3c7687a88e30ca914ce81b85331f3e3df40cd908b01d63ce413482491e3a022c53b4f1da06e3ce4124819b04d23c72299c0eb0a653f9624688408a67066c84590371e7209a41248f1d206e3ce4124819b04d2046c845844f08b6022c8388533212213ec1008b9e9e3b420c78e8a989fbf03ac79c4f7d840207a40fe9091202e462c82b4f6984be06ca7a9c4fb086e10827a7c70b21053d2e31f86151e9348e40f081b9215606da7a2c62103713cf631081b69e77019492f4f1f807206ca78ec443086e4244420d07100ca43ba40ec81d10813c3e31581fb038d34de438831c84e718dc02e8279091609ca483c6a70e292066148864521bd0796148916483c70f641a041cb81e2049206bc05b03c9003e0e580d7001e10d40028f7d1e8a206479e805b01163c747a484fb1e3e436c7a988cf112e2264458919903c63d3c8d78f4105df1bec48341e39a6e34d4031864503c648e418592191e760bbc7874f1f83963c747a487971e853c7622c800e9033072c06b800f10323f8c7a984591e923c748c587851e853c760e580d71032003c22c8f491fc63d4c3c08f4a8397072c22d800e9e1f0fb41b546338e1a12ba0e5c0d7001e10d400281cb091a015c78790db01d63c7c7fb8f1d0c66024420f88972356035413791631fe609f47dd4f1f8396003c78780d708b200142468057086a18a420f8897235603ac86d8f691e3e02447ec80d51fbe09bc8b14f1f9e361e0478f4fdf9ff61e047f64f699ed23ee2787c00f08b23c3a7edc3d107dd3e2642a887e9e1f072c02b8005091a035c031800f086a3c3c7f48fbb011603ac78e80911fb23fcc32281e1247209bc06a91ab112e10748f384fb1fee0cec7c44fd980ae466c13e924a9e1f072c0078057000a123406b8063086a18a420f889723563c3c7ec8645011603ac0f0826f01aa02443cc8f149fb300142468057001e10d4314841f112e22c44838fd18e161bcc7df4fc985720bfa7b7c64903c1072e06b800f1f9214e42298f6f0396436c3bd8fda8397003c7e484530a72072c7b74fc981ae3f2486d8f7d1fa63f443c08fda9faf0b048bd4fc99efa48aa7d8c23d0bfd3e1e7dd87951f651b2e13e86ca9f0717cc3584f7d81ae018c86940978cf6025c1204f6f9ede3f4c22e8fd09edf114c22a8fe89ed31e643c08fb321b63f0a7b2c1f11195035e06b800f1eca11647a44f6581ae003c3c9845b1e953c4629f8b3281af003c06b8f1108b23eaa788c00f1e22001406b8fa3086a116c7d68057091a18a4385841f112e22c4483c5d10965035e007845b001e10d478880052392225c8d58057091a035c13b834501aa07d404880eb1e39035e00780d708b23ee206bc00f086a3c44002841101ae241c24684fb1639035e8e48895031a015c24683f100c203ac06b8f1302ce02448c4813b1ece03bc8ed4f11801e113c22d8fd30f263c427a8c7931f753d360b38f3f8b9a062278cc6390c1e1c3c3324f1188b2113c7e84f0f9fd21e547e44f0d8c22493a6e3c59f0bb12fde1ed839295ff16843d649f38c8610ca4b5c0591e312066045800e8a371e5c7d9434580aa46ea13dc11f0fe1064633991c2801f0644031800f0652086c10b8f4b0f2a3d0a007c19100c6426c007800504f6086c0468035068a12347b7427b8322018c194800f0322018c84d8005042e473c13d4503821203f213dcfd303971e547e24191801e064400281cb244609ec7a28345235e18e491d8f411e7e3cf41118f43061a0f9c56d8aed07a20fbc1bb833c868b003c57f427b801e00148e78005001e072c911827b1fae03ac4f9427b8396488c7d38fb504ee06447c18053000a003c13d881901d63f4478b80911fbe03543ab88ad0ba212b213dc1e704460d14246925b04f63e947d18b0309f6490c281427b80ae09ec9228fb2868b088c0f392231f063e9c7e280531ef9072e00781cb1e7e3d2c7a081f51502072c79f81911e7a003c7a58f4103ea00149128f4511a23d4c1a2851b235d24de0e491f10841146e32080051e963d04385893916062c1c27d8f490aae155438d81870f0e19cc5768f510fc244a4584434583ea1c2c3158f3d010e020c1a28f4520b2225c89d88b111c212bc32a846d24a90d160fa862b00b20d142188f531e9e46fc13c89011092177428d47f989d610320e5c00f03220014912896b01d6072c24687f91501072e4838bbd0ff2014c58184fb03963eb47d18f0d1f55072e58184fb126e0fc402990b52392035c44a889d0246047c42781cb04ee032c7898fb90fe200bc2aa84eb1ecd25ae912800f0322) (q (ReplayFast.packedGroup 6 0x3a9c0f0826f056621948dc91f1004e00b4367421b8f2a086a162c4330a3e1e64845421b842e3c2c10686e905de19140258eab1d4e415c10d81df24ba48e4147828b20e2006c00892431ff247dc1c982e3058a17bc0dc421ba0ae085c785820d0dd20bbc322804b1d563a9c1938323212e09bc14581d70726086c8b28027042e3c2c1068607248641c4217843524a5086e82b82171e16083402591f720e210bc21a821b1ff200b4303925380f6201440390f510c6068c15982c707c60daa10dc2171e16086c1768f39036646041218844a48f218c15851f7842e3c2c02592431ff2086c8fb8f38a48718a42209242a12f0c8c19382ef0c8a085c785804b03c20064008807120e2110431490971ff2490e016922d8c0e01fa84bceab1d4e425c8fb8f39043648b28fbc629042e3c2c220802922b212348415097836606dc17685ed04820e4a7a3c67b04813c768d490828a6717e42f6874685df0bbc8fb8533042e149c78545dd8c0e189437a8f1d22890bbe84b853323ee0bbc84885dd1ff2181c3128f46a30300a4025807a8bbb425c17790910de2490c84592472372239c8fb85dd1e72425c17790910c4a14cc10b8f0b0caa18043029083008e42648c084e920e24936225840ca487491c40186e5212e14cc10b8f0b2486405c0278163206d490e1779091212e490c92391b911ce47dc84b82ef2122189429986550c0218143cc80472132415c17a82110371492e108880aa48f47dc2999245842e000478552438dea40da918c0470819485e01486250de601fe03f807aa3ef0bbc848821711e23c2a28bc5170a2616122eec2ef2122085c78585dd11e3111c841481d903a068a365c21700f63c2a2eed2170a66085c78580e71ec6012c03d80e71ec6425c17790910c4a14cc40191b911e2239c81b86f50caa17748fb86caa45b096c1c94fcf9f9e422a90bd08305de424401382171e1600b47fc802b1ef6485c84c8605212e189429986f30a4e1952087c2f3021d485e3108fef89e60bf420780c103753d2e2798fee80131894379848b00110bbe10b8f0b1e9641c442090971e9641c481b853305de405c139908285df425c7a590710c5e085c78582ef0a663aac7538069245a3fe40169216a45b011c366522b808a236a90bd1590916420a8a3c2171e161114904908a9e970bbc03590fc8d9f3fe4366c2151e95058e318816285df40dc2999097042e3c2c7b1804b04fa0bbc82b91fb228e1b9489d87570d9a405c31f821923ee035404780911e721b3c838807124ba0784193829b046a485c0af803d018e11b484186fb239e01ec25788b1100d485e7b182ef20ae085c7859097206e451c37286cd202e086489d804b0d9e41c492e830b0c7e01c48c58f9f24663dec0789203825213dc219514785de415c8fd82171e16012c2999146a3f7085c7858027005a00ac7fc8f7b23d7087c30a85e385e606e2177c2171e1640dc299909705de00ac7bd92092116178c401800122bb111484145e3842e3c2c372913b0d9a1b3c80b907100e243f2177c2171e1640dc84b827d009614cc8f88803227623c4367907123f60bbc37c85e28d9f3f7c8cd46cd8c62237a35fc2d523d50bbe81b90970a6609f410b8f0b009647c4401880710c6480c17786e50d7e034c8ae901685df14cc10b8f0b009640dc8f8909723f6201c458843508a2420c177908a8bc71b342f186cea3f7425c8fbc48f210547c610b80771e1546ee3188029237547ae30681a2a3b718bc8c0c02923014766232867ca3a30ae41a0481d903a04128e7c2171e1610ec91b9070a39718f422691b4a3770a0c8d6c07b232b459c0e351898c5e460624591588a6714cc10b8f0b206e07fc8b2c0471ff1458e31e84510ccd457e31f8666a2bb01c4877515b889a102a86dc64b03c142d631780510052122c7f2c893083d3f7e10b8f0b108310ec8414533842e3c2c2998ff903fe40da299c2171e16210482b8533202e3da60f990369083085c7858209206d14ce84b90372106079c10b8f0b1d563a9c10690910c2a3d2c0dc804900e201a417990711ec63dec21d802b1126466a10dc2ed1ed1085e0758533011614cc0f3821b20ae085c80b903710823e7c02c8223212218ac10e8ff91e7200c412488c710761b940698f6300be071c13c909721ea238c86d915320e2420c7b5c70b08721952299d0831e7214cc7ef8f6b007611640464f6ba06e0124032806300be41c480b8f6b1ec53f7e81b8533007611640468063202e07a40fa8ff921221854334866718b718e438b48419e7214cc856821b20ae14cc81b81e7043a088c10b8ff92122405c30382490c56451441f90f510c6238c841870b0caa0ac421a843904f241c484b851f2339086e85a90830a66456c22e8841206e03a47b18fe522ba086c80b805518b602447ef515d81d23d8c29980eb22ba42b47cf515d9e7202448ad90830a6611747f29037216a21040298c5b247a405a85ad15b206e3aac75381fd03e23fe485a90168013002420f515b8f2a4242420c533108242443128629212e457c83848418a6611743118841202e086c8da878b21312106299845d0c6e21028a2c031049244e2899c059061a0722887c51f2449436e2998605238242627bec61f037114ce7be844f0a65434e2b485309fdb17ac21745339efa01947f685331ff242ae01c808c9fef) (ReplayFast.packedGroup 6 0x3c2c02786390c2a040c82b8667086a45a2081c0110c2a06dc12180a900ce3e7c0dc82c705de18e40b0901700d641c431b82171e16013c07a8ea51d5247ec35f82f51ef6426407891430cce1ba421a9083206e01f436788051006201c244848721f61b9443181050206465c0e382b509a6133c1cd8313062a09c446640f581520bbc0f3816101ea405a0b0c06903c903d610b8f691e1502a60b080f5202e085c7858f6300963a9475480450152138c10d908b241242442788ff9005a23c4303802d0c56012c402880321ea1b9446381a311d63c3c0e482b7073a09fc140887d10a2095a278c0f5202e058402284e30436422c904909109d63d8c31091650ff210342369071086a420c8e4848d112e22c438384ae89c7058407a9017042e3c2c0f681f703f63fe482b91eb2121086e0b084e32122420c8a3821a89c7085c78584490437491407a9017042e3c2c7b188030dca086c84888eb206d086e401913b02c2011407a90171ec6420c8a391c920e2113446d8789213102a60b080450436424427888db213202a43c6908a8153086c8488161008a13c446d90990c0a03d480b862b042e3c2c0fd8f63012213ac20684090c4211b47fc80a9108e138a054c2171e1600a440790f50152068c0a982c7022513c621a84f0a46317d493144f181ea405c10b8f0b1ec6086c848862b03f6460440186e509c7237c81b421b82c2482484582171e16086c838843f1ec600a407a90170096420c44991c88437184c0b0920905de18e4022844d081a138c10d857521de10ac0378530843705843098045089a1034278915b014212120b0c0f5202e085c7858f6300963dec015816120ae07dc03b8dbf1f3e48c431b862b20e2086c84852319ec6085c785804b01ea405c7bd802b02c2415c0fb807710061b9406990369b7f200c91986e5100a0634899830d01e217940e18dbf039546a63c787992132422c274924ca2bb0b4c0cf41619ef60584848915d206d21d631092308a1721d4285515d81ea405c10b8f0b03f600ac7b1804b224a21348dc88f191e201ea0b0c0f5202e085c78581611ff207b40158f63009601dc07a9017042e3c2c0b08ff903da00ac7b1804b100a200c40390f50dca218c458903704ee034c53c81c30bb618dc84c830b228a068c83886111e720b1c92d908b22ba46a292dc2ef0c72114433186e9056647c61f18364a35321ec02086e92106456c236841d8ba212d20b0d0371ec603d480b82171e1607cc10f86150056012c03b880510061b9406985e50c6e41c48b1908b02c203c47cf821b80de43f20b0d0fb042e3c2c01580f5202e06347b1804b0fe2024479c803f03720b1c17a810509a2426207ac2171e163d8c02582ef206e058410d9091083a415c8fd821924ca426407a8f7b14f2499c7fc4a7983fe183416d925a81eb086c848841d20ae40dc10b8f0b0d7e3fe40ff80f48d7f010c8f540f58436424420e9057043247ec0b082171e163d8c02580f5108646e403d84350cd103d617781610436424420e905724ca426430691fb206e44e48a28f39007a086c848841d20ae08640b0903705de3aac7538a8b05460ab453c8a7f051e0a2c0af83ed01ea0e4a20ec21b212205847b1903705de191492e8ff90d7e10747cf46bf80da086c84882171e1640dc104925d1ff200b47b1804b23e2201487a86bf213218440b082ef0c8a06548d482c705a63dec079925f01d9497610d909102c24974177441d842e3c2c1048613009600b48d482d323e20b547bd88032132482427980452276422c2068435089a41c484184fb091a1072933c6152285499630882192285498610a81b8a4bf00f42798025081e02d408b51a9842e3c2c104802d009601dc40290f50d7e426430888032276068c2ed90830cc6085c785804b086a11348d49070a4bb185410a91429e9318840238f48a4b7068c92cc843237201da8fbc0430c3e0bf40dc421b8436085c7859037041a05843848a8aa12f2c8424e8b389f9f22fc283421b85de191410d907100e21e4c7e74f1d808210223fcc44b0ff1086e10b8f0b088218a47b1804b23ee200c89d8f1c82c33d8c81b8161212e086a92ac78f2131494e2948432a3ef079c92251cf8c0e45128b2c621008e103a88bc099222d425e327871a8437079c37482171e16012c84886610cbe085410c8ff920ae00b41f391f1100a201c87a88630d7e0ad484c82491e72010420684e903671e5c84541618dd2085c7858f63206e0bbc322821b2122420c84b81e10da645947fc81ff01da0bbc309916b1d563a9c0d990570c8a425c91c832303c20a3c145839304de47ec10b8f0b032a012c02091cf00f6201c43188b105620acc12183e302c247dc8bd912905e20ef28fbc613081e1034236844d095e123483851659d563a9c10b86cd007e03b284bc1b320ae462c7cf91fb042e3c2c025801100e241c421d848d0d9e07fc7fc861523d606e403c8f7b058e201440380f121f622c408284af099a11b420746cf842e3c2c21d91fb00f6200c403913b1162107425984f709f6173484584570aad06ce10b8f0b05de1914025820907ce1b3c00c801100e241c421d848d000220144018807101243d489d8863116221e420f82b3056a12bc2ed826f048611b40ef830b06b60b1c0d98ff9228a0b4c79c8f7b02be031a367c2171e16082417786451d56))))) (q (q (q (ReplayFast.packedGroup 6 0x405c31b91971ea609ea276c18101ea02a4177826f0522405c20bc637038d06ce047845703650b163a3874105723b42149c8cb232e09ee210827b1f3d0a1e1498f3884ff45848a2427b861613dc367418185de023c05482171e1601448388125889a05d2047c2ef042e3c2c848827f1ff2023c024804d009e01447cf901720e2492c32282c520ad023e81b808f20e20bbc0548175089642440479071024a3dec841870b04fe3fe41778643015201ac28c82171e1600ac271880710c6200c372810301ea422c3c68799008e426482b821105ea405c8c9862b0392090c18591f10569049684881250f2a415a092c08f20e204948dc82ef0c8602a4035851902e703d49224125a122040c13f8ff90422405c315903705e6010c07a884d10ca0724185836507c61c248c982430569023e10b8f0b011e009c0158f7b00523ce413f8ff90c4242440b982f3024a13ac7a5417384fe3fe4310909120ae1e3c7f79098824b459408fc1bb018a044a047c2171e164244220862907e209fc7fc810301520bbc271880510061b9489d92330842105c06b908b023e3c3c80b8069052208440c7905706161e3c84c80a9011e059c092408f9246038c52e808f04f5047e10b8f0b212211042718803227618a420b80d721161b9421084f707e203d405482ef023e0c2c0918121031e405c0c688cb0fd6415c047903702e6420c385871b14e105ce13f8ff902060bbc054826f21223aac75381730302069c17182ed03973d1c1c9418186ca06042a9878709d242620c7c0691031047e13f8ff9042e3c2c848844109c6200c89d8629082e035c84586e50842107c919880507e2040c07a80a905de1af48cb901700d2084482b878f2132047c092c1cb024a3dec07784ed21d9047e13780c902ce44ac08f83cb01c620d404788590fe2063c1434417a12218a410b8f0b0882138c401913b084213dc37280f501523e7c20b9017232e3c3c185826f0d9f05bc336c0670cda050a20bc0a900ce085c78590910882138c40186292276108427b82ef10320a4420b801f0256038a20bc0a900ce105a365c3b7022d13c6303802d100a200c87a86e5118e068c787839d0462086a269c02d22c2473a13fc2171e1609fc8388051212203d481b8f4f248509fe05484d304fd138e07a86ca89a742441778643015201ac28c82171e1600b40cd810301ea40dc8e7822d0452210c40c91b9065a01ec0268f9e843718ac0278f0f04360722081c103206d086e15b83c7050a216443f410383ca085c78582ef0152058480b804f01ea040c7fc802d00f6201487a821b02ea0a4c79c91cf089a4242267c3e10b961f1210dc4cf20e2134c10d82ef0152058480b863703ca085c78581031ff200b402780f501921af47528ea900f6201440190f50dca44e40d19197038e0e7415b83c704621fd442b82850546490c22b9090899f41c417780a902c2405c31b81e5042e3c2c0818ff9005a013c07a908b00f6200c372913b232e108406b84ce89a7086c0818ff90c0e4244841845721160bbc0548161202e18dc0f282171e1600b402780f500f6200c372913b232e10847a984cf861613dc7cf91cd01510a4e07380a88437040c7fc82ef0436424431c82930c1a46d484c429385de40dc0548161202e085c785804f01ea07940818ff9005a0a0603d880521ea451413fc0e71e7108ce2e187c48437040c7fc82ef0152058480b82171e16013c07a90830436079407a87071785086e374924283cb02a4177843502ea3f7c838417580d6454a081c2ef042e3c2c0818175086a454c420907082eb040c0ba907105de454c0238621089a112c0dc909121161e3484c82f52352415a0bac1030152086c848861503ca05d411982ed008e06dc87f9177012a09aa119c21b2122185413f417583ca085c78582331ef600ac10d90910c2a0bbc31c80a902c2405c31b81030326013c07a8eab1d4e00540dc82e305ea0bb40ba8f9f01fa130c03e88032276035c8fe908a82eb007c07d872b0bfe19ec1c9829302ea038a0f2c2171e1608cc7bd802b05de02a40b090170c6e040c82b81e5120609bc267801f0501133e17780a902c2405c31b82171e16013c1198f7b005603d403e88032276108427b86e5232e0c2c0f2810302de050a18ac4570ccd08ce10d909105de040c0548161202e010c8f581e501e618dc10b8f0b009e03d4054816f082e436427b830b126d086e11982eb05ea086a175c62104ff011c0dc423385de02a40b090170c6e040c10b8f0b009e03d47558ea720ae07941198f7b005601f4481880304de1b9489d8621232e108418584f70f1e4264175801f04fe05d40a142eb81520a060b780e284ff004c04d82eb037108ce8fb925484371e1c84c41038152019c0359071042e3c2c0819091088207941778161202e18dc7cf804f01ea420c11982f31ef600ac03e88030dca071c0789197078e085c785844101ea013c1798f7b005601f4401913b20b2122440290fb05ea42641638105099e086a119c0111e89086e10b8f0b088218dc1f8804f031a03d405480c905de1af47528ea9058e0bcc17a8f7b213200ac302807d100a200c8dc90fb0fe21b9489d88e7020a071c82c8f6b09a608cc243828510ba159a0f2c2ef0152058480b86371f3e085c785804f22d2415a081c2ef0152058480b806b20e218dc0338f9f042e) (ReplayFast.packedGroup 6 0xec663462d8dde093c158886121ea06840f0c0470076333a03fc38d0706032c14b829b04de06b401391f1235201fc3059139107e218c38182b083170cb48d3407f804e160c2bc85710afe46a46e686ef00fe0ac443291b9000201dc21a805103c1032e8f880cb03160dec1c6826b2352160c2b88485000a11bc54d41e1861236da03fc6230c9618fc6da8dc500a2180c220807e8197492c8f880cb03ce49540ff820103c218fc67540cb83160dec1c6826b035a47c4065866f23521bbc30581a1107e23bc346846f10c62f9c0a8814d01c635220c5d24b06f60e3413581ad23e2032c8d485710af2160c2bf88f9004e341c663860b03fe44e441d86e5248a062c684804f02c5062e33786ef1a0e182c01381ff227243d4471883b2466497c68f863f0432437c6888d070316005c1bd8389008a184c68082ff0bfe0b4c38e899d17ca1fb431686c71a5a1d6c5fa525f8c4a195421a84410892345468e804502e2426c8688d011a0a13dc185925d809a4862922c37b071a09ac0a8814d248a2e52925c03b03592f9e13e82b0819746a46e680cb16e700ec67940cb9a4a009c0ff81a1107e204469285830ae21214737846f0b0615e42b8857f02a205345f38b730156032c0718d54a48b09f40718cfea35349148d48d22a48b09241278dcaa447488c13e82771bdd488e2c185790ae215fc69c82791aa947ee0a8814d01c51a0e0718d3c835b0dec1c6826b0b0615c40d68e151a1a47c42428daf04a61a0c2378e06a3e3053c0a890fe92c3053c0a88960835b49140a78151035a092c12791ada1fe341a4d1c151029a038c13791ac92c3064c0124683829e05444d18024835b49141bd838d04d647ec2c1814f0ae2054487f80250bee269492584851346496c4c992230116264c21a814b12c217ec2fb85fd029e05440d689ab0d06127c68c8ce3000a390c05291f0a4b7493422d9255a4aa07a40ff8cd2a4ab36ac0f98ccea49b493410081f51b5549366e281e91bcd492e0a8814f004a17c42c18571249549161bd838d04d647ec2c1814f0ae205446918deb004a064c2f88dcb049207a44c989a5248a492e242840aa48b0dec1c6826b0b0615c49228485134549162fd85f70bfa053c0a8808b035a26ac24f8e6aa44710bc8fec44f089a08a28fdc14f02a2065401251f180a209fa8f5c14f02a2266401251a98496341a448c5a5076a22427a4c64b00e23d220dac2f503694586053815a835b19841148193004a06b42ff51558d261a7c2ff50f1893a162c053815b06b643c28a9c7a5228f19e42c24133825a04cc01250f18b1611d2876c69d0d2217fa86cc7370e7a17fa852c5f50bd61d1a84ec63d0865030e0618164a13315ec2ba8530a123073414c508b87761ec279cc5ad1e7141c61cc82a120e1420e76a8ff103f63eba14ec5c70f890a6614e8381053141c61188256a0af1b647fc50378c2a06ea80bc5c31ff30f7c8734fef8b4243327efc64903bd3e7e26380fc9f1b0ebc866416d8b7e0f3c3aa816c9ef701a40ee4f6991e6426c19f4f638b8e448a170c39d033a0d5c1704f4f8c3606da0b6c1230f7642740b6485b819e3aa2142c85b05093d2e30d81b490b720dc42d4f4784620a8c12b4f398776433223ac46308e9020630b80809e171d6c3b086a11db71a542ff4ed18b420ee42e183db219a1f148738699122132761dc8c9c816302e405880249d8b15d42424ec38c321032400c80111753aae2bd84849d530f242dd81230ea205b418e8ea590e620ca64ec5a111b5304632281de96cf1b641ef8297126f01a414d492391ba2252488c6410231240e0f6900291f720b445d449788c6125a478c0690049236e35290cc91971a9c43fc0c104d52176874849690b319043b348578c8e10aa280c0cf0b7a1e743648497114a22ac3fe8881107224440b685010f7521462de8123082643ac0b648419172135228cc3d3053513b615b887c859f0b3c12c4455820205721adc8a110510bbe32386c48527187c0da4287839a0a52140c615036909ee6088c9d014e2d9a10bc06f085907960f2821700ba016c761421783ca3b6c02c8ec483cb013402780511f190606027843f0c6e01f48aa842082e7185401c81b68207115491140f5809601da054c83d0001023e05482171e1603d40c081e504f6023c1498281206d023e0478f7b052605cc306922b2131023e08182ef015205cc0ba9071011e079413d81810c7203d410b84ed1e15040e81b8293020603d410b8f0b0dd207940c0827b00f6201c43182b504920a1a081c2ef015205cc0ba90710206023c1ad90570432405c31b903703ca0a4c13d818101ea085c78583e300f6201440190f50dca465c0e3830b054243c40cf44ed80fa200c37284ed09c71b842f6866286b70794149819b04f60bbc0548181020603d410b8f0b05a601f4404887906b60f9c81b435b86920d6c185818f04490a4e17780a902e605d483882171e16210404781031ff2087c82b82171e160bbc054817302ea41c410a90170c6e09ec0c080f509c6240c401826f0dca44ec149427b85de02a40b9817520e2023c08182171e16009c016802b005247ec7fc8f7b1e72415c0c98215241202547ef9017211623ec7cf81b380ce42920b9c1b3086a05ca0d9c08f089a41c440186e509da44ec8418457211610d40c0810301ea02a40d990570432)) (q (ReplayFast.packedGroup 6 0x1fc30781931b5e0dec1c4920908ae359420684e91c3a0c1c16d892a834b34340c98daf00620654054868f00fe06940f3887b086a47f422d8e0319ae01441988db890f7064c1bd838d04ca183c68686631c0e14e40a58579070615c438785d921ce17444ba89a71456029c3e589fd0d46289a0d2c539034a335c054868f24750cc60ca8dd300ba18dc0c98daf029e0534372913b01ae479c2108d851c4213dc0a18331061637f40f59196834b34340c98daf006206546e9807503da013c0d2843501da11340928e028d1f053c0a8920c89df0a0c6e941ad85064922093c29701c502a6013807f0c1e34341c6837b0712011c01d804504ca36bc66b8d65015206b422b81271c0e13bc6e986630cce08646fe82ff0d0613a435d86a322251a0e3c58e1c8c171c3c33144ef809e13bc70186370876456424689a31a7913be02784e5209a13bc6c284f71c4203c43468317242604a2093cd6519ae0e341c18151029a188c31c863f0c7a18ec70c8dd3052e380c710804f024e361430584f7234e0c2c8cb884d1136108c24886828c17053c0a6813a835b06b401d8cd70c1e10d41fd844d1c0e380c85a92691c3106b601d8cd71c16381c2228e071c1615e42b885d10bb22c120d2ce0b0af215c42ec8e070ba211145e040a98af215fc0f3820303da37f46e984e7231618fc91c8e211b0a0c2c02683151c1614c427e9219233222642ef909d1c0501fe1c6837b04d606b403f8e151a1a011c01d8daf19ae02a40d281e7040e07b47088dd30c26115c8af41a586f60e3413581ad00fe385468680a9008e36bc129803b19ae009c0d0883f108620448dc81a51c22381c23784470156002c03d41a5808e011422b8d0d1c2a36bc1298d6506f60e3413585830ae20e242428e07222611bc2748e1d060e0b6c5f740a98076335c70580a9086a10fc22481a4815300ec66b8e0b008e36bc12985790afe02a40f38207040607b47088dfd1ba6139c8c58e210a62361427e8aa0815302a40d041a59c2243bc701407f835a0dec1c6826b00fe06921ffc30b243d06966918027008e00ec02291a91b9633bc6b981ff034a0ffc3058e7f0d1a36743478e8f000201dc220804f1ca205c46f5468f804e1a346ce84e51ca2014403d843b1cd51a3602680768c1700042228e6a87ff348c0ff88051006201c87a86e510c644e40cf91cf22ba176c300860d058e3a3c71a8ea10c1639fc1ff8e51239621ec10c86e91bd60ac402780d304de47ec6a9460b86f613a4203911d0d750ffe21f8a98834b00ec67780471b9607fc01383ff07fa0274402880321ea44ec89c819f239e18341638e8f1d42113422b8e511cfe177c3a387211d4d027621a800080ff06b401d807f035a02740d2868c83c3024405541a599ce093c1bd838d04d6160c2bc8571090a338c23785d90ba2301203fc37b071a09ac0d6807f013a1a3412780270b0615c401d848519c61c1423780ed03c2182c0228ccb17ca2ff40ba81a519be20fc21c88ef19d61a3c88984e90f4e33da5f2c60b08ae112c6758cdf040218a47b590f903410696305819b049e06840d281e724aa080416d864519d646d467b499d8c22198a04ec14f02a243fc04e8d190e0a01d40d680272352341c30581ff133a46a489c8d0696e701440a8814d01c60a4468481f3024b18dc4d1409d813a093c03a81ad024a11bc73380470dfe083400291cf133b20fc43182b104de47ec0764125824a160c2b88485013a01d403f81ad004e0dec1c6826b02a20534076899d1cce390c1068175086a038c1488ddf009e18ac4d1499d849e2672363c435088e05d472541258b0615c4242809d049e06b41bd838d04d60494363899d8e0a23e638d8c068d8f01440a781511cce1bfc10692430c5b43fc002412580a211bc73380470dfe08349218004813b01fc0d680270c5a182c0ff9145108646e404e805100ed027636381ff0c16451441f88ef049e01d40138125086a03b40ba8e431cb21c14237809c824b07fc3059145108646e441f8811049e09fc8c0800b015611bc6a481251c851b1e0ff860b228a20fc431881111de093c01386c70156002c13f84350c2218e412786630dd21a3c3f082b4907720ec72184451c8d20ee21d843f1cc51b1e0ff860b004e11bc3638435089a09fc0288e428d8f11bc23681ff0c16451442191b9222613a4731800101ea10fc6a481751c8518b603f814f02a218b487f824f00ea0dec1c6826b0b0615c43638485000a03b43828c070cc205d45fe843b1b691b1e23780048c5b18b4127807506f60e3413585830ae247c492a8485000a11bc5cd462d80fe032c0dac151029a0a4407140cb80ea03b203fc1ad002e0dec1c6826b0b0615e41c18571071215fc47c80cb052e01fc0f3862d03fe083410486c71b9a3a4c71c86150c7e139c0da46c78ae2160c0d685790afe23e41c6838301960a5c03f81e70c5a07fc10682090d8d06d62ff81b50e551b1e00b83890afe011c6838dc51b6618fc30984e70bfe1cac8da91cb086a36d485a80048c5b01fc0f3838d0706032c14b829b0ae215e42c1857f11f206b400b837b04d60e2431686c7198e093c0f0820103fa33ac66d863f0c26462c27385ff199a33ec39591b52396115c66f852f19c614142458c0c8d8f0e341c180cb01d20a6a316c0e919e501fe065826f035a01fc5b9862d0d1b) (q (ReplayFast.packedGroup 6 0x18fc332499d8df6122c257481f805202a40da80ad02e2053c0a88249103e200c89d899d21fe2f962c185790ae215fc6db8db300a227f410c918b09ce35fc4678dd093fb014492a8be4933b207c401913b01520924121802900fe06d405681710c1e08244fe899d23b647c46e6870f24d62f045f2cdab239218dc4d18d34978318e40a78151032a00941fd8662933b09240a78151133927f6056814f02a201444ced0ff1b69207e05481b5015a05c440d8051009e01346ed8d8f231638941048000903700a403c418b9b9a38e435f8d7682e3053c0a88d1f13fa347c6758e671c96053c0a8899d02e2014421d802902a205340ff91db00f609fc74988050bb6203c0f08d4f1346038c1488de682e3014421d8029029e05440a690ff1b8a07fc124807b04fe201c2ed886322b2123424f881f1a9d02b60da80a900fe0e340a7837b02a22f940ca8025004e43f468f8ceb1cce2f0474986fb0c3243fc02282651b8a35bc0ff8249015a05c40c58e7b0002201440390f510c645741588e3104de4344185832d065e366474d84fd1035062e2258a9882e311b40a8814f032a00940228d6f21fe37141bd8389086a1114253909b080e39ec27485491d2e0c1c16d8bf2815b347c0a8814f21fe371412481ff032a00940228d6f1cce009c0c584451cf605c46cc804d0d1a29e44028e97101e43d427480ad033e040454f418b9a3e05440a790ff1b8a09240ff8195004a01146b78027029a36e46cc8001100a43d48ae818b1c6136e63258db90d1a0c2c40390df10c61fba6dcc04d01e201e4401923324052f0603f8673036a43f40a8814f17ca0654012864b071a0dec2b8861921fe45ac1328bc10d7204641c4857f1d361cac894840708961df473d4bc187f62f026b2c37b07060fbc6adc5710af234c62ec8cbf829605340c44c059996079c10c8cdb22ba20fc43183e705692ff603d916702c52fbe0228d6c97cb43f420881b50152053c0a88d1f19d6399c6f3802903e6013c5f28e9321fe371407686c704fe176c4d14be5809e07cc0a781510df609e40b1884910c60ac44fec249133b43fc6e248f5829e052c021810e91df0824718487b9a1237bc6ed899d1a711e4e0ff82091b65189e10c866486630dec2b883308bbb00b40148d06848f01448ab85de836b091c0da84350bba338c21c8bc119bd17760da8247086a111c2208bc11c85091e0a7815121fe06d421a80a90bba331c6798ccf19c61bd41248201239e10e4221883f19be339c43182b104f2334c84d851d048d1776224820d088e11047318d19237a39bc0028e430dea09248e7883f1086218c8dc82b104f2377c0b884318d1a364a123c77b19f506d605488ef041a1e4c0da8d1d1a321c2c21841b582a2053c87f80a911de08343c9887b11ea189c8e785dd036a210c4fe91b90e16091c7374627815223bc43d88f50c4e1e4c6e080050e16112c5834bc182ea03b243dc029041a05440a6862900a24564269800523b62f02313c0a911de08343c98151029a1ba4313802910f647c447a862900a2269c8ac800509162f062468dcd1a6a268c07182911b5523d6106864f0b0615e42b8857f1b6e134c2ee804f0096013472a8ddb1a8a363c0b08819065a08b243dc8ef01521e4c313814f02a221ec0da90ff1b8106d610684d30bba013c0258e831bc606d46a6487b815223bc3278719029e054432190ff0ef623d443d42478052460403d804f009a091c6c081b51a6127f61068249239e134c41f804b009a218c158826f048e47ec69846278dd2083468e843193fa47c46838607005a2f048dc88e70caa1894313844b1a4a21ec28e8430978301ec02682471a0927f60a7815121fe341c68a89a780a2490a480c05d12012676048897589223f62495c201239d23be3c98ce7198e02a403f838d029e0dec0a890ff04ca333c12486070402473c2ee90f519e6238c33988ef0dd2195431386290c561e1c3ca8cfb19be334c67b8cdb0a3a3e12477c619029e054435a8ce30e16300c4d5889987f6009243dc20d1a5a374426985dd009e012c7588df7036a356a405c80b0c8a19046fb480b9d6219246f7433b80a210820d2c67322d5050e0f78dae8153050c05487931c21050e0548e11034a050c19d8e03101600ec66b480b83ce083c22081fb1bfa374c2738e2100a2009c0a6818b1b0a224c467433b828602a4708880b0676335a405c143034a382c0548e110072114c6d781ef21c6374a19dc14f02a2081c87f8dae828702a470881a5028600ec66b84471c0d091e0a7814d0a3e04ea0a1c1a5007602a470881a50ede091c0138e0b19ae050c19d807a8edf181c0238dae8677201487a877b1c420cec0138047008a36bc6b281a3058e0b6c3b78e1c867743d401380471b5e22640d14251835e09920a1c14f029a0144027804d1c06374c6c2851f02860cec1968e210f0637f2123c61900fd086e028804f009a380c6e9880b1b09069670580a91c2232fc686807f029e05140a88e07004a064c0ca85f11b5e374c01886070c5607bc0d2887b0caa238c47088e721ea1b948dc91390346094412388991d8645342258cd71c06476c8c0821a913313ac2748d6505b6387243dc5f1086a111c21c840d19ae380c27491051c3a1dd471041a5815238443838e068153053c0a880a9034a0092198c99d0f6106960d28e0b0152) (ReplayFast.packedGroup 6 0x33ac0fa806b19be18dc0338049003a071c42486e510c623841728cef01be0cc41fe8ce303ea18dc7b582730c0a33cc67b86730c5b19048e143fd99be10e46714331999a334c66f857907060e242bf8cfb068e14dc282831718490b9612786ff056106d612181b484f7032407641b584923d3c667418189f60602087c14f029600ac2ee810f1a0102a6298922480ef01dc054819505a902a60da80a8824f113c0ba41258b0615e42b8857f1a2a09246db40a9824e0dec1c691f104ca01dc054807f07060a5413d82e524460cc492683fd00620924254892b107e204430c803b024a022c205846d03c2351401d868f11b112a66a782771bcd0ff66d582771a690cc633991e885cb02a413d8383071a0a54093837b23e2099403b82e50bee266412488d91b690b9603b82d5829e054401d802484f70e0c1c68295024e47c403b80a91a2a342467f8d0703d209dc0a7815100761a3c012842f01162652093d1f1024e01dc054838d029e0e0c0a881b5052a09ec6848cff1a0e07a42468277175226dc043802484f70e340da837b23e209940938077015201fc1c1838d052a09ec0a7815100761a3c01285fb05aa488c90a924d0662022c4d082e513e10cc64c9899705cb09242468d3485ab26d4045925b132909ee0a7815100761a3c01285fb04f648549118999136e09248d7427b86f60e2421a8439086e3b0c6e28e7b09d213ac1248e971ade0c1c16d899a836b03a403b417188ba199a093c077029e0544093819300720092093cddf1a3201dc054838d06f60e0c1328005049207a407482951a9209dc5ca808723d504960a7815113260092056c03912c102ae074829480ef0e341c18151029a02ac093807719c602b4721805107fa02a468c81b502e20e340a7837b02a2065409291f104ca0014124827b043223a47148d6d24b2457213dc0050492390c092863f032a053c2bc857f02a2009413d918b09ce14dc6c98e770a0a2e7a13dc0050492390c028837b071238a413d8435236a39cc18082d5172d09ee124807b100a43d48ae8bee824b053c0a881ff0c5902ae03b8ce300fe02a40da80ad02e2183c38780ab03ce07cc6d98dde815702ac03f8673015206d405681710e1e18e4370807719c6390c02883fd071a0e0c13d8295024a377a13dc07f0ce602a40da80ad02e21c3c31c86e1052203b2055c0ad015206d40b8807f071a053c1bd8151086a02ac87f8264833f07cc31b915880ef067c19883fd04f6127c24d80a908da06d4056817100fe160c1c6814f06f615e42b8857f02a243fc132926b095220646db8e5503fe092403b82e510c920662c185790ae215fc0a8814d00a2122c2468dcd1aaa07fc12480e300f609bc42244a9912634521fec14f02a243fc2ee427b866202b413d8d15087602a41fe862f1a4a2dcc07643fd80a23f9213dc331005202a40cf846d036a02b40b8807f071a053c1bd814b02a243fc132926b07fa09ec37d84a91b9a39540ff805122b2176c13f43fd88da49ac0a8814f21fe183c2c185790ae215fc40f8db71caa07fc1248077173a0ff44308661107643d4203914509d2206240fc46d24d60e0c2bc90e702a2053c87f814b08760ff412480a71b9a27f45b487b903ce49543c984e71ba10ff60a8814f21fe15e42b889a517fe0094330845707fa2e742ec8c0b03fe303c2a18dc08663067c23680a9036a02b40b8807f071a053c1bd8579070605440a68cc719be43fc1328ccf24d600c41248cf30df6122c4d2802501da439c02280e31826332c14b87b90662301467d81fd09ce336a0cfc14f02a2067c40f90ff199d207e054819f198e02b466f81b502e201fc1c6837b0af215fc0cd824904ca207c0f381fd24aa336c8c584e7199a14dc67d85051e3230342458cf2903f0dec1c6819b04ca067c66380a9049201fc0da80ad02e2183c0a7814b0662332c40f870f0c7249ac022866307ee044240fccdf029e0544679848b134a23a2198c37b071a066c1328cc70152092401880ad19be06d40b8838302a2053407f833119e61bec2458b9d180a049e09380ec86630dec1c6819b04ca331c054824900fe06d405681710c1e053c0a8870f0c7249ac33183fb107a0092055c60f0155067e03f80a9036a02b40b8860f0b060e340a7837b0af215c42bf8151033e10d421d8d1521fe09946db81ff0492002c03b8e55015719cc387863906621aca03bc151029a1bec5f382b123e63512005c02910c2219440791b90156002c03b419f815206d40568171029e05440cf8d15103e07fc8d648938916349240fc14f02a246b4028807f0c1e02a41c6837b033600b4132807b1006201c89d88b1133a3494387926b178234248e48637134633fa0cfc81f0152224c0ff837b071a066c132889915360dec1c6819b04ca02a40da80ad02e2053c0a8819f004a2684330883d8e1a26aa40cc60d1cb1067e1bd838d0336099405481ff005202b40a5804507f6100c5a68c0101da20646b48101000220f40cf481983fe00a40a8814d00a2476c13f807b0bb6201487a819f01c6268c0808d611aee073440c4899829e05444c98b9b11322e62449c029015206d4056817100fe160c1c6837b0af215c42bf91f104ca36dc02889fd0412224c5f249fd80a200a430791db00f63734401870f24d644ec5e089fc9b7315e41c1870f21ce3ab48fa8eb09b67)))) (q (q (ReplayFast.packedGroup 6 0x13c66a98d9d034202b46f5807f1a4600fc0f384f11d1e18ac8b48e351c2a09dc475870b1092213443191b9056201ec121802b23260bcc6b944f19b3a354c6f5838d07060e24226821f1c2a0a5471a833d04ee0c3461041a1815a37ac8f88049034233bc21d8447088a17947288e8f1cfe367403592091aa635cc01584f103ce087c3468dbf1c6913c630a9162834347c421a807f1a4600fc0328e5108723a3c1108ffb01823fd2056c1a119de018c05641a18342053c0a8843b1ca201c487f41a180fe348c01f91f1009201a4031807100da354c6778e51091a068470a84f10c2a498431f866d0c2a367472885790ae215fc35f82f5062a35cc75084f51cfe14bc27d84d1194519b671a8209150513c66778e8f041a3944747862919de123403f8d23177a456422f802b23c635ca269c20f000106860f382151d1e18a48ba412180fe039c691407f814226646a987570fd624ac677807f03e6385203fc4d3125633bc4cc8d53014213c4747807f0052013c03d880322761b9440281bd031a160c2b880a1090a052c0a6806b00ce39446ce81a107e218dc8cb8421043e048c0908b71168a028c3f844f1925633bc014804f00f6200c89d86e5100a43ec0de84d31332354c2c18571014212140a7837b02a20534327862b039243fc87b916500d6019c2668e5108be36740d0842111ea13a409181211ae63a843da8a730e620412269c92b19de00a44cc8cc3028a372c3368e8f088e081c303899b1bd6013c90b807b09a613c24cdc9991aa60284034807e8cdb26646a980a10cda1fae6f5806900ed19b66e58757125633bc0f6866c8eaf24ac67780a10fd519b64958cef009e184c01489991aa6160c2b880a1090a01ec40186e5227619b43ab840a8cdb053422684571ca239fc31b91971ea610840e3830b1b3a13dc137866c925726646a980a112552666050899919de266c2468e5100ca01fa4cdc99b1bd603242c18571014212141c6837b02960e0c1358e15052a09dc5a98c37014e2fa24cdc99919de0284031807e9333032405080ca8fd7160c2b884850876111c7288e8f0c26456c3abc01100fd179621d8447088a394474784e51cfd04761418631091e468a068c18d0eae1b940e381c301a2179408e87ea932f037c03b49958b7e05aa495c05f00fd206603591fa8d8f10ec363471d8c0607ec32a462d80d2038a0b6c62d103201dc033806907060e240b684350e3905b640c862d00ee01a4035805f02aa019c064816d0e32183c32b892a9327381c737896182c6377a0c0ce551b3e37bc0c08e829257052c2bc8571029a062418a85d891f315e41c190e69133226463d48e991c607cc6ef848b1bb5238e703848b1c05226615287e91c0e380c6e9848b23ad0cc609188e282db15e41c68383052e0e242bf814d0e32183c90590e7068e14dc0b68331112622645ba8c2118624904471c7551b4d22660a686c918da2e1464a8c63054a048c6c248939c3207cc6f7416d974e2dbc5de8bc5176e2efc364816c910b38442208e0290cb2ef45d380cf16dd21866a784391a89211640f883f891e123472a483d80e2436a40fc5830af215c42bf8d491aaa122c6a2481980ee206403180ec903303b403b80610c5a0e0c1c480850e3b1c64307920b068e0da2316c077002218b46ad80ed197e021438e836a902312345d4471d8ce21c7476147a99a9e07d469c462d8af215c4698807700d2019c00e80110ce60dec1c183890c320dac3388cbf0e3a103c3538369036e0d1c31683068e3b18641bd83890a9e13a420583070d4e06da338c14f0296477a1fec3fd1ba608346f343fd83e607ec7084331986a31cc1528dd3037e319a16cc4471c8509ee03480ec849b08246eb41b58876476a0d0cdeb1b3a394471a8e6b0c6e10ec8b4415580ee00441c6837b19ae09ec664806b00d2019c66f8cd3199a05540da826b049a0b640d0821f19b63d941988848834301dc0088cd704f63324034815506f60e340da826b049a33bc6638ccf034220fc198c8630662331c677824f0b0615c467184850e0a11bc6034331998e33bc127858306f615c437482b519c61214866846f0fc2302216cc0770022335c13d8cc900d205541bd838d036a09ac1268cef198e093c53b424d83ce3fec92a41b599ae06d412686f919e509360aa807704f6093466441b582aa01dc13d8cc900d6337c0348cd30c6e019c6638cd70092004419883fd049206d4667821f19b60b646698cd719e609e48f643318c1e334c66f8cd700220e342bc838303ce49540db8f1919e60a5c13c83310c76482c33284350d4a338c873848b1882475c3e78c3e87fb055403b827b199201a46698cd700920f94679824d8c72093216cc155075210d416c43e584f21a2c0b143a98c1e0b9631c860a85b3338c0aa807704f633240338ccd00d2334c0358cdf19ae23441398cfb19e618ec126c70f0ce6037c370415580ee09ec664806b19be01a46698637031a0fc40338ccd197a331c66b801d028a33ac0fa82e504ea09e41388cf319c610e44688cfb0c820ff433f86730c32470c2ff8cf70e3a18147b588e311c2239487a88dd0dca44ec4958f65232e41646678cdb0626121c47a867119962214126815505b20f943d483a887fb33ac6718cd70e16331c2c1838d06f615c41358cef090a093c23788f885cb33240348cd319ae) (ReplayFast.packedGroup 6 0x1dc13d83fd00d201b41c68579070615fc10d820d1c9636646a7842700f219b414d8e930a6e3a6c13e8244884f392c2468e668437093406a83fd03ce0784039807700d2380c69e821b091a381a0f0c1e11c22081c6d741e1841a07fc6e240d5849a00dc0f3815519ae33ac0398201199d01e6339824d03ce0e242bf83fd04f6086c10681ff1c96353c6e280510c3601cc03b8d1f002200a4048916b037206dc17a82430e563edc13780d5102a46ac407880703c201e4236843521ed086e126827b03ce22147018e110436081c3148daf083e01cc44e8d0d101a206a13dc27b041e08346fe427b91de3842126c1e70c4e01cc03b803702aa109c13d824c884f18cc31d84ef03ce183c313807300ee00440dc8579070615fc78c924f241605b4873835d0ed6109c18a852e8c6713bc31381e700e601dc0088ffb0c1e06e401b815503260e242bf86331c4208240f98e3f1bee0bd431f872b0d0513be01b81e70c4e01cc0aa807700da01bc0338f1911261be42778e0303e6376a37ccd3d03e634e2277c07700ce0e0c036838d052a124455a922309dd1ade43d8dd28d07183c341463383ce189c039803702aa15e41c183890afe1adc31e863f0c7214dc1a38893049a1be41b481870f7218cc2ab46f98ae215fc313803703ce01cc0aa86b70c7e093435f860f00ee00440dc82f509ea18e444987b91d8618ce31c863f0c7a00dc0f3862700e6055432b83830af21f24449863311d21be465746b78c4e079c039807700223fec30781b903260e242bf87570d6e3592126c793049a374a3c9c1f303ee37f23abc62703ce01cc03b80111ff6183c0dc803702aa0e341bd857907060e243ab83410f26199478c86670dd20a5c8738893086a11441f787b911d222646204793871a0e0c03481df1e320a6a3abc1930c1e0e242bf86b785ea1cac341cedb0cc901ce01f80728c4f183c01b81e70af20e0c2bf85e50c4e335c66781fd19b6462c6668f1919e619b48738ce319f61ee435b916319be14dc34146b799f61df46734627806e17940f386271b5e1e4c8c5860f0af20e0c78c866d1b9a439c6e887b90d6e458c3be8dc08d6f37440028dcd1afe160c2bc85710afe14dc6db86838a0a122c655462783ce080c0ff8dfd1e32189c336c38d07063edc49b84e68c4f0e0c2bc8f1921ce388431387731c39189e710918b0c7e183c31391b50e1e38643dc863308a21df470546339c3238846c285790afe380c29b88e30a0a32aa2f2d2551ba636bc0f68cd685ab13cc3c68dce81eb0b5407a8cea85b719148fc42d585aa379c0f68dc485ab07ec1038daa81eb334c0f78cce80e7186c13181b6806f00dc03081ac806f0b6c16a80370ce200dc07a81e709e2023402f80650bca38b47148dfd1a82375c712843700e513c604281ac85b70b6c30780f503ce0dec2bc83890afe00d4278845d011a017c031806523820c0c0dc8633236614da319c00f0c6607f434146339bfa07a46eb44f188b603d427885e58af20e0c1c4857f01d601dc0318065067a14bc319866d0bca36040f88d848cdb382c0f88de28c67376c0f88e028bcb13ec5718b03061a10dc6ef44f185aa3624716838d0af20e0c2bf8dd701d603a46fe829500ee350413b80650a5e389427d8ab885b70b6c07a8e3105aa38440f88de685b703d416a82db1ba607e46fe42db841607d46eb42d580c606b2072c0e500ed05ce1418491028748bc5bc40f583ce050c0d6806300c236046c281f503d236646bf80f502e5050e0a18035802200d403b41c386f615c435b86b50c2e1ec20d6c0eb00ed050e0d681e70286023416a81950385050e30c811b03ce0e342bc83830afe017c0318065052a070c0a18f19241614dc00782b303d2488c6ef8d391bb637dc41f8244856715e408d857f0a6e0e0c1c682951c0e34f47018dd31c32388441f8283048b141461c4143a49a050a0e1c45b24b6050e70881431ba506b60f3838d0af20e0c30d911b037206dc179826300ee017c031829501ea06b433981c30d4e1b8c09087c4838715c42bf90f722ca116427a41ad80ee017c0318245038601941c1838d052a20fc0d69223156906b603b80491a1a38447018dd31c32024421c81ac848b1ea469e41c39c0e377c0fa8e668243190437040f588b63fd4353866880ff01fc73540d18c1a0b6c40e40cd81a2200a056c1f304ee0c3407a9167038501fe056807f01d6348a056ccef1c2a03340908d53009602b46e5802d00fe348c02084350876111c2228e511d1e39fc30987f9081a35cc2748a791d4103360a8807f1a4601040a5838d015a0dec13380c708da372c70a81ff0242354c025802d198605141c1807b100a200c40390f50dca218c45880cd1ca21c3425a81a11bd60a5489280d304ee3a3c2ed81c305660ac422681a3056e0e641e0824516a221f42c7882302b506860a78151032a01c401240cd815a372c0168e1503fe04846a9804b00f6201c458815100fe348c020814b071a0dec13380c708da123431940ad829e054487f80ad1b3a13c470a40ad819a39440d080ad1bd6046c0908d5300e63852278c0cd1ca206840568deb00ce01846a98cef03e60d12039c38d07060324246827700e60a540428c2e819b01bc6ce806b1aa601946778049034202b46f5838d070605342788e15052a09dc0f98b6d174e109c5d581230199)) (q (ReplayFast.packedGroup 6 0x38641368db90cca19cc8b5822485b310ec7034245848a10d416c806b1a7a0b540d08dd3009e009c06a807f075238648f78d0d01220474703424585b201ac69e838305aa06841c682951ba6013c013863d01aa01fc1228d0d23761222122c2d907060b540d0838d00d60a546e9804f004e18f403f80d5049a01f440186e5048a12269038e1885b3009c03f91ef00ed0b56008804100ed070e402880321ea44ec20f85db0c5e44e46e6419181ce01da06bc37b0ae218c436f40cb809e06f403d88030dca44ec0b1899323923952013c07f0196009c025c43521c1009e06580271c22035403f814f0296054430c80410906438420780c70486098c6e2802d0096379c0ca81a1004a392c024806900da01ec6a78d99100a200c87a913b2272466c467860d1d263a6c4058190809700b403a804f00f6201440190f50dca44e42ed860d11be071c74b8d4f04de13a440c845e804f032c02080cb00fe120c06b81a1004e032c06a814b02a2031c12181c3118e210c8dc807b009e012c0738d38838701fc0a8814b018e098c0d080d51b5e36ac027807b10061b9447581c31e1d009e06b80cb00fe052c0a88027005a00ac30c848321c2103c063844b04c6370416a8d5e838709ec137881881af032c03a807f01ae19cc0e182d9004e00b401584830296054406382631abe1864870840f09d6117a16cc2d90082035403f814b02a2390c028807b100a43d424180c70486231c27f42d98082035416c880500f6014402580e71a890b6687a807501aa01fc2c1814b0af215c42bf81510c32120c870840f018e117c274824304c6231c6db8dcf00a218a4302807b10423daa0e1c0d500fe052c0a88e0300a218a4126807b100a46e487a88e705b2120c063876f0caa1ba40e142d981aa01fc1218263118e36ba126c14b02a209320a2c8c7227a107a06bc0cb01ae06540a2848905b2395431286f501aa01fc0a7815100820094243804924590b6606a807f02960544028862922b201ec40290f50cda010416c8483118e090c063466d81aa01fc37a848b134e010427fc483029605440638263000912260ca807f029e05440138003005a0b64243897511e209ea243c583029615e42b8857f02a209d46db42d98296054413a8dcc84f7052c0a882751a69051606b80cb01aa01fc0a581511c063864314814504f6093601382d8828b380c0ca8069084e053c0a880270049035e06580d500fe052c0a880d7009e18ac0a28e031c3223fc69e824d11c6456416cc02d1b5e09d62418263018d09360278011004e268a0a2c0d70196051472a80d50b0615e42b8857f1cde0d140738d54828b013c06a807f0296054437a816307ca213412191b900f6009c087c483018d035e065807501aa01fc6e98ddb1bde014437a89a71b56186c0398263007e08ac0dd82f51be6377c30280088197035403b824d019601a406b82d9021e34246ed8def23b6377a087c0d500ee032c03480d7049a0b640878067009218ac13a80290056343468a8d05028a3494680890122d2181468888131a5109d631580770092035403d88030dca3c3c13a82791c06109e471915884eb01dc02480d50c5601ec40186e503920c2c89d838300ce15e472a8d9f11a2108475884f721ce1daa087c0770092384468f8de71d2600a45fe40d7821e01fc33980770196019c034824d01aa109c4cb80d71c96379c6cc88d102423a6a06bc24d0196109c03b80670092004406a8275109a46e444d807b005200ac68a8d051a0219c431480d71a3909d606a824d0196043c213899700fe19cc03b806700d247e409082751bb6363c8df8e5c84eb01dc065806700d2012406a814504ea00a403d88032276121c3858ddf1b26234473b44879b0a233c71044278d8e399c2208e42821f01fc33980770196019c034824d0092109c24380df021d121e03b801d00fe18642ff44278dd2035432082751c9634546ed8d8f1c8639740148447234246fa13ac0d5028a00a413a84271bce36644688e9a84eb188c22089a700f6200c8dc913b11ce195430282751b02364c6dd8da684eb188c46780d71ba237dc7448eb522d213a471f82f52149051668f8d051a1234b422088d0821f01dc065806700d20934024801101aa1a0c0a280291a3e341468484410c5245a40878d10828b035403b8049049a032c034806700fe1a0c2fa8673003a05141bd814b0ae205343368e111982109c6f38d991cce01ec0cf863711a2121c24488031d361b9489d8119038e465c210827104ea0c4c09184ff0df119b62fa807f0dd219cc03b806700d2012406a8145029615e41c1814d088218a403d9159100646e4372913b11ce1b9c21086550cda1f142db86050e42331470e8df31b4639cc787919f09fe121c13882750626048c37cca3914e6166c1d388cc8d07392c68a8ddb1b1e390c014844700f6200c37291bf1cba1e1c3908e588cdb19cc00e863386f615c4318c1190af20e0c3e246278f0e3562277c1cf0dc106460c88e9685b30b6422084278876399a16cc2d91c950ff669a919b1b9909ee4428e031a7a384470c862509224562126c07700ea086a122c63102c6071c1418d3c843701ac07640cd9a92364c68c8ddf043600a404882770199086e03d9181021d07866ef82771a91035603f81e7049a03541fe81e100e601dc038807983ce093406a81e100e6) (q (ReplayFast.packedGroup 6 0x9c0aa807f0122117c8704091800600d46718ceb19ae1c2c0248cc902aa035403f814b02a202440d08cd304ee4494424848310c6031c12182b0812301040aa404b84de09f413b8cf305b6334a024c003009600d601a805f01c900d61c1838d004e06b403182950106019406a80351c8e382c6a68de304ee20447314035806a06b4031808300c201942bc857f004e14bc1c1838d052a10d406a807f21c20124721810f1b2613ec5d54049809210d406a807f086e110c6a28d151bb6392c04883a9023a395201ac0d5035a02140418a80804f00d40138065035900d6066844b004f009c00180d70195009e0d68035004e035c06a807f06f60e24031805f028a045c6ed8e431a8a449413b870b1092218c1588619238245348708243024a13ac0db81bb043a0c0a08bc02700be045c8e08626822f035406b8027028a0e0c031838d00be0a540308049029a045c1f880d500fe10e46ef8d930c324534870818d224a13ac68c8847244e35b20a2c38300c60e3402f8295029a380c7038d3d0872045e0418864804f009c725800319d6384406a838d0706399c0d6806300be045c4308295095212340418ba881af13c406b411780c6017c6f383451a9d035e21a8027000603540aa8cd719be338c06b8cd3068a039c664410f83c2381a06bcceb19be18a40ca843501aa01fc0a7814b02a2338c30c80410906009420780c7009201a4275824304c633246658ccf091a00cc0a2402788ae009a025c0e702a9009e013804b019a020c33440cd8006032e03f90e102a9012e066807e804f000c06a807f071a15e41c183890afe1c3c87380270c7e18ec32c8297019601dc0aa805f00c214dc1a3804b24460acc6c2404b829a2db45d78bab06622e92013c07f019a01fc870807f0c1e000c0aa80830ccd000e03f8003004e01d406b8069009603b206bc435019b438403b402780fe009c00184350c1e0b9400180cd107601fc00180cd01ae10d4122802700ea0354870920900ee01240768067022e21348dc810f005200ac680411782c6264c21d8dda821f10c421d868d1b1d035e72a843b1cdd033603a80cd043601da066c003086a032e870807e815b1ee461540038006091416a802700fe02b40658e43019a077c6da802d01ae395437d819501aa01fc0a7814b02a2120c01280c7009201a4121807b1a8a201c13e924681af01fc01380ad019a18fc0ca860f0ce61c3c24185ff01ae1ac2066c003019602b416a807f019a066c24340cd8196000c6ed804f048a02b403f802701aa36d4016807b10061b940b18e550ce61c3c31c80e7071a0e0c89b40cb815a009c8f7807e815b01d403b821b01aa0b54122800300ee02b40658049003a01fc013860f00ea3454014807b10061b9407680691bb6058c72a86730e1e18e40c040ad8092390c68c81a100de01ac0148ddf1b2603346a480ad1c51032e236807700ea043c10d80770092000c122802701aa01fc68a83a9005201ec40188070dca22c4065410f88da01dc0248003048a009c06a844d08ae3454723802900f6201c458870d0839032e0248e550df6058c2578ddb00d22112001c2d5004e053c0a580cb005200ac00185dd1a02482435f8d1d1a22062c08b82fd021d062e0138003019600a40158d01241234742ee86bf1a2213cc087c7911a51000e03f802705aa032c0168003048a183c06a810f000a120c073827b068a12347ec8dab1b9a065431f86730e1e060636f819f0d61043e03f82d50296054413a40cb831606040288411048a0b5401380d500fe032c0ef80e700f6200c89d810f103e21148cd8e6e821f014406a807b00fe052c0a881c30486043a0efc21500e5032e07382d90822456440f88450196377a0c5c18100fe009c30786730e1e062c35880c10d65062e013863900fe1c3c33981810c1e0e341c180d70dc2039c8b5829481af18e438786730bfa035a0c0c07f004e01dc00e81810ce61c3c31c80d70315067e3398632831701dc03f80270302062c034860f0c7219cc387805101aa01ec403886310061b94122838d06f61acc12182650dc209bc15784171e32087c1f38dd6831718e4339870f071a0e0c89b8f190c721c3c33984ef00ed0606136805101aa01ec4048879100644ec372880500ee0fc412282d500fe009c3078583071a15e41c185710afe060414d824d0c7e01b40cf85db0bce18bc6928d551b3e09fc04883fd0fe2085493080f103be0b1c1ff818a833f160c2bc85710afe45640cf8d55091a39ba0cfc48b092235220c0c05100f6200c372807700d2067c0c0848b12c1060603b806900ce104422b818085b318bc31b8dee84db014406a807b10061b9403b802700ea01fc1d480ed00d2019c4c9918922761b94028814d1bde367c31b91970842048c532424d88221adc9118416833f067c8ac862f1bdd091603f80270c1e091470c863904da182a122c07f049a091470182d901aa18bc213424d80520934686426d804e115c703807f048a380c16c8051004e183c06a837b0ae2382c13680771a1a007401491db00f6091c70c88071c4219cc3878639116204642e886b108da12b424686e101be34f2136ce0700fe0b541228e0305b20144013860f00ea03540a58151049a120c063824304c636bc03d8247100a200c71090f5227618ec89c85db0c1a3d4c8ac84211c3a361447184f70e42) (ReplayFast.packedGroup 6 0xc0c39089030ead29e62d78506895b0064256445587c211520f0c0a70d0a0782040c26d01023ce206ac57114f203525cec5a522521ec24d5c733135526d615b8b848a0b14147bf491387260c8c14a468d8d1a2b923a1c61f0e85072e00f82bf039516ae1f0814b0f420eec48944a98952161222ac14d0f4242f42d543b79ea23ee2164c3c9136909561cf859508a905760a382c904aa0572062c3b701892e6e1b88a50863317248e2429385263d2c3d7427184e20c625ccc4c701fa0e2c2c24b978c8e45225cac3c9079e31aa5c2c231073a1fd21d0c3a10f552de62fa91d296e71c9420b44ef869613ba5b8c3b907252dbe30e87468d63186c35849ab873e26ac4db4b6d8d321aac1ff488587c21e840a690bd219a1a6444244ed878e13b25b4c37704d52d4e4d387ae85bb0adc16e4b5189921caa5a6c7a305860e4a08ec3b90239089e0c98195044d26ae08089aa968b1a8c3d640918ea20242581c7d718b92a0e330871a95031c843b44a798cfe3e3253bc3af0f6120461ed881091d30f441b083ee8edf040439982de87b318f42ff42d387b223a212ac2d305963e2412a42c9873a0b221b8c101165107867a3876f03c10b3616682548593208c414887d10aa0dc416482548373186c0dc4a65857e0e4a511c207203906e601c81b893fb19fc38d49f18c2a09a24dbc39f0b2a04040ac43a987920ea24dac1230b760c7475281689357432416f482d8b360e9c4168180934f09ac133803f807e3df220bc6db082d24de8988936934b0ed486c89a38606010c18049a1876a1cfc2d287b4932b0f3c4ca454596521514582471d8e3a2bda4cec22f0d7a0a6a05ac23b016a47fa4cdc5f90be61db24cccff90f86171c4cbc6490ed9264e0cb8195052d25d62e387c892c3407c7d982531e4124de17f8903036d1ace30d86b28263074414c412b826204ac01249118756435a27dc7a309f51fc6322923882171fc40858c8891eb23d44884913a17a244a495c7d71679244e2d68f39110a19cc89745ab8b52447434b8884818716ac1d980c2922332e43eb8c8891eb1f2c47a4909898e1612481c2ff0c3e0c0a47fc06f027d23d63f08c8a91c708c447148f192261eea312c625072523be2d486a30f69095e3b7825691d7186c86348e98b9204d40bb48e38d860a1246fc76f04a9210e1029002905b20b442148cf87aa0fba466c6170c221c42463ced91d92081476f480b8da2202a40fc639103d22663a884b9038716ec0e1487990f23eec4818ee890f321e40fd82071f45224e12e8300910b133c488912e8df31be457b487b8f3e0ec421382670ae20bd43da48799d9607bc76b486587621cf435587ae90c3082410681f3201121462e38ff8909319cc213484585720cf2421c9090f5520fe41d8cdd041633b241dccd91c02083c709481f8c761f2240ec1bf06a23ff240dc4cb0b090ba61748392903330447ef87c2902b018c7b7463187be18c2409c3dd21511fc63f087f090231d8c3e4480f876a1faa405c69323b1202636e91148c631b7436d8630900b1a9c13447f98d4a3ce23f8c7e7196d1fae351911c8c5f15a476240c5818a18ba3d4c14f057642a2085c7dd190d030e08580c28f2741c43b7c85510511d5e3a08302820f041c08580248e3b0d3c57246f986b22a22363c67304cd1afe2f592508d6f0e1c1bc838d0c151a36598812314dd1a0e15e872a8ce30c041818043036d19b651185fe8c670aec0124631876242a485e82bd0bfd0a1689583cb050918be2d581648c4f1b6438c43ff8ec20ffa312c46508ce0902306c3df0f421d843ad860ba17a3ec41c944ff807e3fea273c3c309fd01a603484e68bcf3a9404845dd86d2176e0d3822889ff0f0461344fb857a0e4a279c5ef0bd61db2213c3b1084d13c60d8826889df42841f444af8082103a256c01f027d12a639385fe83bb018c0ee4489846a0ec400190af04c9121e04d8240886306bc134442784ce0b8e1718392883b172c1f087c8882f1b742ff43ff8eb617fa1fec3c502d50f9e1db80c504d50efe36d91d8833f20e40cf43a9824616ec0b441ab835608b20f1c2b903c50e0e11a826686db1b4c36b85fe823f0f24428403d807a047a198c03314f10c86315871c863f0e8c8784247887e091a004c43900110c563148f6a85fb00ac34642e58c260c5216dc43b2169034e02a80d285b30e8c0f04181874e060216ac05d082d0ace3219252855f01143fc428783ea449202dc05b119d09fe82887750f061e0482740d78c36035a13dc0471e7909d61d78fee84db16b4845426388b63fd2126c07121350916023919284370f548918fe70f8907862cc916083bf16647d4916083a7170c1ed87c4839f1b6489741c3a24205a20d6c3d7050d067e23185910acd062e14b829b012a23c20c0c59b02b505561c08375028b1a9c135412580d2460a08ec6af2239045e1ef86d90f85043e2de87c50f820efc35e885d02d503961f0921081af00fc13181ba819b11e423f85848197185c0d2409186420db418f404b809e3c3a024c061220100d6008842e804f019c071400380fe000c01a81550122009c8f78cde804f024401a800319c60124664802719ce335c0aa80d500fe053c2bc857f02a20534208848d086e0d14669819500824384012806d199a14bc27d8b89179619840e981cf009648ba048c0350006)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x123c61140d38442384c1098de904f209dc74a81c11aa102ae11080ab01a6049c72740d3815608840f3816f0dca084c6f48e1322761e8402e863705aa465c666816301a609bc1858cf309ee475474a41278442084c10e80ab19f6384a055c16f22761b9410e821303ce1e941c287a1071625ac093833d015618ac1438d1d038e1e8c2bb87a10afa3634699805f13e636a46918d910a5e01743b881630c8236824f9cd970aee15f43a5830f243a14c40e28d9104f227cc6d04d1d850e18ac68e8d8d1a6634a46d4830f232e07146c8827908a605d46d04d298f4244146c8805d05aa33340b1826f09ee47546d04d1d8c561e943d081c780b244cc8df81c702c638ec720826f1a39049e093852b8c463462093c1e7042608740b7896b0dca1e8c3d0812701560a1c0e4830b19e634a4323852b0ee134a689d81e70dca058c0e4830b050e16043d185770ade1e842be8d290ee219040748d549a5313dc2108d2581d2351a679c21d19e634260748d4299e7079c0b786e5211a03a46ae40ab83ce084c10e816f12d634a46798d090f4a0e3c1c287a10c8202ac3734cf399e63492684c213043a3422694c213043a37646838d238c8e3462093c1271a46022c4794d2383ce084c10e816f12d61b9469480e91a4534a61098ddd00ae34960748d3a824f079c109821d02de25ac372812701d2348c6ee80571a75348e143805d1a8d338e713805d1bb130866f0805d1c89049e07481268383022c0ba4127824e079c109821d02de25ac1c78385052a07040458ab083830704671412787160e14109821d067e079c0b7896b0dca1e941c787a1024e0a546108ce3050e09e468a8d5699c71e943d08d3b04fa34546f8412787160e14109821d067e0e3c6718c21024e0a5a610c08b1841338e0f38213043a05bc4b587a50f4209bc6718df904f23acc68ac6430dcd338e10e8ce319ef1e0c3c08e2e92d71b944b58dd499c7114c887496b9c0225ac6c387a10f06388c3cc8e0f220a14847028ce30ed505be10e822102de384c700878f1c3e1e648e08e0e90bf1bcc70286431c3505be470821d042608840f38385071633dc7198de91a2a393c02e885f0e962344187908d067e366c8bc884d1136333427b813d02de35442468e6890bf088410981e7043a238467b8d151c9e064c74e8d230c82217c68f4d239bd23a541398e689a3f1e943d185fe90bf08840f38213043a238467b8d1f1c66217c30d92051d21347e1108e9d042637a43d287a104de09e474a8d1d8c821b9a68cc7a50f46064c31085fe9a2b0884109821d19f5343613c8aac99f737a471987a5071e16043d183910aee0e142b7838b032618842278b970bfe3a7419f8643061e0a5c74a8279184133de3d28581072215dc2b7819319ee18845cb8cfa8127024c3c78ea299ef343467b4d118c5218ac6ee4d0d8f4a1e8c0c986210bfe190467d4d099bb2341e3c18df899f733ec682c7990f02390267dccfb1c5e39048e08d018eea38f267dc78f19f633fe3c18e8c99f747043c18eb699ef33dc713878f0f32396c8e08e4899ef33dc3ca8e3a99ef18a437a86550c0a33dc1398e2b0f3239948e08e7499ef37646fa879923823792679d13b0dca0a1c6f8919b1bb933be1258f1a91e3187466248378b7e0f3489586c9106e23c2675c6a70e2d238e06788e28c631e84318403f85ea00fa673c6fb07c9338e185919699b711942424cd786161b948cb4ccf8052333a669c04f199f07cc03d4ccd8c6e45c2665c26f05a933261ea83ab07dd22a645485d2998f0ebc3d74cc58b3a15248514cc3875e1faa660c3df0f8532fe31e842a997b1a5c8ec4b51819e21721dfc23d077d264e1618b50856701bc159438d871a000c33f837b04d500b601680048317264c0c54501879e140265cc05d1b75077e1d181de975f01bc7b44b4d829e2d3217fc30124560bfa5d5cbab1eae3d8413c8f5a97572ebc5d59000996f0e8c0ad4c95841608240fe8ed299133b9c0f68ffe986f184c61b4c8789d20c0a639c64b0bfd31b6020840a8a8f151c58544af890612ba635c23f0cf915ee2bd856d09e9318e1da87b4988303dc0884c3f83d207fc76e4c31832630c261cc3f90bfd20fe43c82e31c2633640fd8dd4907720fc41d45038986140a39cc2bd0e7120fe41f8209041a38ca5dfc861177d30de020840c986b0e6c0ad4c31832e099a613c67f0005304e12582491e65303e309840c981b0f441e990d096bf163c2c5858916bd302e1d182a903bd30261da90d90f6921864308c0903ea082c76c4c0990c23b7c0f88ef0980f1a74351840e97fb064c5fe4c0581760092281c2bb0a05300609e80fc96c316342c7858b16c11ce639c917a97ff1ce43384bfd832a08925fbd05b20e6110477e4bef87b61f225f4c619080d12be30c84ae97cb0dfc1ba8306979720bc0b44b278a7e150c59342e385da0b8a5e2c7a105722fda463ca7d069e29fa0fbc1f717962f140f78207118d2f2e0fb820f03f2231a5e2cecd03f63e920fbc1f7178a07ac10188c6978b40240f68ef083ef3f2c7d681f71da52f061c38379060d2efe5df8ffd2006083c76b4bbf977e3ba40fc8ee2977f07ec0fb901c977b14fc2a18c7c976f185490543b38766052c319d0bd0c660e4a5d7c27d04ee404a5d5c28320652ea62fa85eb0e812e9e79382531f712e7e1e0831a8eaf) (ReplayFast.packedGroup 6 0x37d4302844100a234640238009062a37c447088e70c8244ec8dc8df900b601ec6c1802b1ac60bcc2759186809700e4024804b00ce1de43c38cf8850f1c2c67240d78c8e14743b3404b80ce01243bc88210092019c025884d23721b94470828708821de444d8ccd09ee013c667832100ce079c06b80670092079c3d0835f0bbe1dac3028775062a39e206bc3d9062a181469580d71d450f6673680d71a350a1e02586e511c2019c315804903ce1e8c3cf828707b21e0668c86210f4a16041c885770ade064c0b186051cb63a1c5cb87811d6d0a1e02586e511c221348dc80670c5601240f381930ef2188468c828702c5217e3ba808e850f013c301860511a2387c72d8ea3088e333c22590e11a55058e0b184470caa1c2c42f41638f4a16041c885770ade391473a8b9722a1012e027806703ce012c21a84470882382414381631ce239140ba8d4a91a3181473a48218f0e387a3bcc7a30f3e0f62025c0670092012c3b9c7a30f3e1e1c1ec8e1e868b388c38f8e1e8097013c033862b0092079c0b1804b1ce21c2c1a282f505e63abc6bc860500561dc632a882119a50d1602781630c4218ac0e4830b0f4a16041c885770ade1e840c983451d662e5c72b80010e87200c89d921b19990d1602781630f461e7c3ba83448bbf18843d2879f05ea069c7518d2b09061ae2025c06703ce0124315804f0392346432085df009609bc00086eb8c561e8c3cf87a1100646e489d88e7199a1b8c37486550ea218141ec8eb68bbf346432086430f461e7c73087751cb60f6617a8742868b1d0c75743218dfe0c82033c3d90092087c01c8ced1bd2013c70981e71cd2019c74a81630df621341f291b9048601ec0158d7105e60912033c049043e39a41ec8de903ce1e943d187a103260d1403386430bfe1b7c30d871a80cf346410f8e4f0c6e384c01c8ced009e079c0c986411d3a23446cd804700ce334c40186e5227633340e484f706164732033c067005200ac69091851ae10d166f48e130f4a0e3c1c287a1052a354437383450c86393a1ecc4350092087c01c8ced07b2177c32dc1c51c9d177e43a8049043e37a401c8ced03ce15bc2be80ab048a0bd4179812709e90f6668c86210092087c6f48e130f4a0e3c2c083910aee0e142b7838b0326366c1ec8e4f172e190c1a38e9d052e3a5418b8d0c87b3087c01c8ced038b10ec73440ad8dde0f92055cd190c863a54121804f1c260f9437d8e68809300e41158049015a0e141c581c50cb218ec32d8639067e02ac1be83850f420fbc1ec8c670fa631921ecc79f069e31bc3ee8c70842f2b6c1a78aec81570e2c1c2833f0326185417785770afa21d41ec8e61015614b43bc821687b310fc1ec84e90efe1e2c75b43d98efe3a320e2c1930c2a347a024c1c5015a00e40c98ced0c2a0bbc6708d1919aa18dc02e8cd903ce0e3c1c287a10716196431d8639067e33f414b8cf5211a0c3c13c884d18520124615889b09ee1b0421142ef8f4a1e8c1ec421d805200ac68140d38c421e8c3cf80d2842f13a472d42139a3218843d28581072215dc2b78193172e190c3c18eb30dd6023a056c0391a3202b4713863d0455071e3cf877519ee38f42748ba8815b346401c8cdd03ce10440e28e330c76196c31c8e011c8221d4056884d1136177c71784e90ee638f20e2c0390c9e08aa0e0cc8710e9034e274874081570e3c1c282970f4238146ee8e57061e09e4024cc250e9a30aa01cc1e704260874055843501a6012401c82ef03820e2c1c2833d0aee1e842be852f0ed5070621a910510ea47040e080a98152389a0e0d10509d64704688838b070a0cf43d084390ed613dc715878f1bea35ec4768da4815b376471d8ce302c500e606980ab043a00e40e291c1015a39043c78eb6815b1e0c68040a98f1e396a01cc049015610d42bb857d015201240328039071e16041c5857d032603ac074809f004a03f431082ae809302ac21a8049015a049e28f8216815b0e2c1c28213043a02ac21a804911e60cfc1c787a11a32190c14b81271bca383c7178e8d1d0a0c3c13c80ac824f01240558435043a23cc0698221088641da024c0d30156087410981e7009207040e34049886a012443a852109d61dc2024c3850716049c19f8049038a1dc621a8039071e0df41c586210816470418181bb11961dc421c8e790f0638aa3b8c37d07160c0c1c2833f1c4e38146ee8e611ad6396c722830f05ae1c2c62641c5838a071e72484431c89071621e816f99fe38ba093c12702de070621e84391cc905be71387991c91049e68887a1024e389c7028ddd1a32190472b86f504f21dac1858bf10389049e21a87a30f4210e43b3803906fa0e2c2f586410aaa38246108de11ce21bd48e084eb07ca0c0c12181ba81a70874109822103ce1e847198de91c26034c727805d0c6e049c185830f1d3a34643208e9502c6213444d876b09ee108c2458e68824f049c6f48e4f1c260e3c1c2838b067e346432082971d2a09e4734848b1569049e7278e131bd20e3c1c28e6901d20a546a88277091a308a069c2211c26084c6f480ab086a0874069812704f209dc74a81751aa1049e0748de91c66366c186838b070a0cf41c78295024e1e943d08d1481a708841098de9043a38cc05584350f4a0e3c1c287a1071623cc74e833f061e034c07482951a2a049e7348d511d2a)) (q (ReplayFast.packedGroup 6 0xbac02a87a100a214ac0e2824700f600a410e807302e6385a123c80319ae1d0a10ecd0f04e6349a0e2c009007237b46f88073036a342a056c64f0012346401c82eb0c8202b429581c51bda37546fc8073031a091c6f282f30f0637620e2c03905d6193c2958d190c8200240e881c51c461e0c3b98e00838b01540e28cd283a3193c310803900560634039808f1aea1e0c0218e36838b3464320803904f6090c02a8803100e1b9489d8863232e0b5466682b504de0d3c3a886eb1c8106363108039005208740218344815b3464320803905d633f43c18cdd05ea0742004cd190c4200e40c9867f0012177c0e28ced0dfa06340568ce0831b3364676838f070a071c3218cd50e2a33d414b81f5067502b601c827b0cfe0e3c1be826b00aa346400485df038a33b437e860319b2188c3cf87a10822185466a80ad03ea190432a8cfd11c203040c646158bbe00240e28ced0dfa19fc68c86210f4a1e8c3d0916b0c921c5467a8cfd0c13122c2f1c7b9195d071601c827b0cfe0e3c1be81c48bc31344652407580ea09ea2efc03904f619fc1c7837d04d6002468c862300aa193c02586390c7e177c05680c104c502b66708cd919ea3354337848b04f223dc82c40098cfe02b400443459a4234bc3c18d12815b00e413d838f06fa09ac68c871b0cae01d606090f6807f386c0f98df08013002403a867f007209ec1218d19068a02ac2ef80ad08be00fa056c5770afa18e431d863f0a5a17842f180ad1c1e3814711848b09f2329a2f1c5770afa14b46ee8de50916051465340ad809e07cc05645e18aee15f42968e1b1cae3acc7428df103e613e45ec45df8e0a1bb470986391c350d1600480750cfe15dc2b7864f0dfa00fc2ec8344807f188402a80390b0215bc2be90f710ea2f0c242883b007e010c40b43458dfa193c004807500720bac310827b0326117c0e383450a562f6c5e6849d01822f1a1a2c67f00720d1413d4527808613d2004c0390012149c13d867f071e0df413580e704ed14ae03a838f07220e1441d820d107d149e293845713f90d161c7837d04d50026293844b08ae01d433f8d190c4600e413d8055071e0df4135871500121c14295820d03e637a4324883b007e0d12295c03904f62f340609165178e153c24e8bda868b393c74c8e951d3a0fc40288609091619bc38f841f1416248a004c52708ae19fc38a803904f60e3c1be826b089601d468c862305d601541c883851c0a386c70983f100a2122c33786ed0c06002420f8a0b107620fc44a803f0c920d1446e45278cfe00e413d85810ade43dc060848489ff07ec315870b0ee1134e13c83d881af1dd43c68cfd01ae33a2248c78d0f3238f21ecc1f3009e465466942778f4a0e3c1c287a10dbe1b8c322829483ab1e943cf86b080af015c24691b6831b44ec37283f1031a465c66687530eaa1fb45f1868117910716075826a82e709cc74f414589f237e20a1c8c10ba501865f087cb17bd010e02185e280ab10d487b8055007210d4334806109fe0df41c788ca80c300e413d838f06fa051202ac06100aa075432d8cec80c3075402a914f19ca11047224055838a075421a803904f6346487b8243070a0e3c02f8063052a01841be87a111961b8c02a8e451a8e37747028e57091e05ca02ac385071e0a543d086e300aa050c6c18d871b2a34cc6d0848d02e71bec13b8c3c828715dc1c2838f052a1e843718177071615f40a18e131a7e375470d863b068e14dc0b941438f421b8c0a18de11a7637c424686fb04fa30f20a1c5770f421b8c1c281770286352c6ab86fb04f2122c61e41438f421b8c2bb8385071615f413b83211d2a39c431d848d068e14dc0a1432184ee124455a4055887238246a58de100aa39c20e2c4350389075621a832100b6075219dc2791759016e01c805a86430c84055c04b032618840e38de9007209ec70981f301550c8621a844910ea1dec2bb81930ade1e942c083910c422e5c74684e90f0e3ada10ac7a50b020e442bb856f0326188443a8b9709d23acc3ba8eae83ab064c31085770ade1e942c08391172e33f40258ced19ca10d443a844319d213a40e8c77519f1012667a8cd5071e0e1414b8cd903ea01220e2c0392155015637a81f500aa0f9202dc0652155012e0c9861505dd012613c8ba48073012402d8435238e016c0258049042a00e46708e4f088e3912054c78f1ce9024e3248e270126393a02dc04b0092084410a819300b6187c0e38e271c9e346432480938f06398202dc04900b6192c68c405b815219fc295805b00960124108821503ce389c7278e050a4e024a054c1c50a56016c02482110152186c71b8e170126239c8dc84d28153071402580490422064c05481c78f4a1e8c63941c58096012410a87a50f46064c7278e910c96186c2ff405b80960124108821500721e943d1819319da3374670864b0bfe187c3c78cf88097012410a8039009633b41088cdd1a3219243c18cfc8097012410a804b038a079c2f0804b0092085468c86491d3a1e943d1862122d63a540ea81d10c460cec8cd805b09ee35443678d9a8097012468c864900961e3c3cc87831d1a034c75b40678e161bcc70d404b809234643248211038e3902024c04900ce012c3bc87871be9035e3d187a101ad0c562bb81930c4215bc3d2858107222e5c6fc87790eea37d2179cde10ef2) (ReplayFast.packedGroup 6 0x39a201fc0091a3200e413d803f1cd218e422b90f719d619a201fc03f001200e473c82eb05ea1dd473a403f80720bac17a8d190c8218ec323800900aa38247228e751bc239a473886051201002601c827b008e01541c7837d0f3e1e8401f80490012116487b808d00be232c13b806719361f2c64c400980923464025805b0c9201ec01c80550086016c68c86410092193c13d809300120fdc4838060812700e43d08bd10f3e1f2c5e740099a32016c32086470092193c00480930e320752049ce5309163a7a03dc0931baa07e4700405b8092012c682804902de012e021803f0c4200e42b7857d2236149a021c0490c9e00fc01c827b1a3218843d287a30aee15f429a9165229a012c8b5864900ce241c296804317aa2f345ec80ab091614f472440438aee188401f8535229a15f468c804b0c9214b401c827b0092193c8b287a50f4645ac483806700f6016c65980ad1c363a141058e3b2236010c75784d11af102b6310803f0a6a01ec245848f1a49016e2bb857d0a5a016c10580ab0916123c7138e491cc2351c27e8d91065a243203dc5770c4200fc29a914d0afa346402586490a5a00e413d80490c9e45943d287a322d6241c0338ca700f602ae72b8eb309f23a1203dc0490c4200fc29a914d22ca346402586490f4a1e8c8b585770afa14b4033803904f6193c4838ca700b6082c3d08caf194a0bac03d81d918d21d5429e8e8c80f7077461e82a504fa31e41ae8d0880b7381471184f91c1d012e8b28621007e453429a80490c9e346401c827b071e0e140258067052e1934483807b00b638146ea8e1b1c1e07e42458e01194a446c0218e1f09a2359a03dc79f0f422f845e68bad0d923a14436878d1d5d016e01c827b0092193c8b2804b120e019c310803f0a6a45340fa80931bba37946f8911b0086122c6fa85e11ac5012e8b28621007e453429a80490012346401c827b0aee1e842be86410a5a012c7408e0f1bca3a34353870b03ea2f643a68be0809715dc310803f0a6a45342be8d190c8214b48b28049001200e413d804b00f6016c8fb80430921012e2bb8621007e14d48a6857d1a32190429691650092002401c827b0f461e7c3a0804a80f715dc310803f0a6a45342be852d22ca0124004803904f61e8c3cf84d10e8201ea049c1f50416376202dcd6b1ace35d46be805b1ac501ee72d8ea31c3e3adc6fa805b8d4e1c2c27c81f517b1012e3c68ea31c3e1a9c3858bd5196607d40a28ddc809300fc0048d190072188413d856f0afa0124025845b08b23a4473e805b2236010c74c84f51ae2459426886a700f6024c0748276812737a4709838f070a0a5c74a86fb04f2310a03dce7d1c9e1e943d185770afa45ac3248e951d3a14b424584f91945016e01f804b08b6384c22c8e7d0092393c68c80551c66016c6f486490f0a3a7202dc1f1243a09cc74e86411d29012e87b803f009200e413d8047071e0df41c2808d00be018c465829504ee19a46f48e131c9e35441908e948093113c02d403f8c4200e401f80490086012c03d80ab1a32188c02a8e4f1ad618e431f802b1c0a395c2698ddc80f7012c01c86210092010c17582f5007e3464311827b048601543d287a3032601ec72d8d6b0c0a00ac702820d0e1613fc0b18ddd11ca239c8b588632372395c1588be705fa09bc6a38d91065a3dea03dc1930c42071c02483151a32190c033803905d6012c0c98621038e193c29585770ade1e942c08391172e012417a803f0012188c13d824300aa013c0e8807b2372239c3c086550896181410a83e51c3d012e01c82eb00920bd401f8ce119f2012c06b8cec809300fc68c862100721e942c083910aee0e142b7838b0326024c6708cdd0096071c5cb864319da335419f8cfd061e0122049c03f1a3202b431f864b0125054e0a98188815b00fc01c827b0486346405680ab1c9e38147138ddd0c7208240278ce71cad02b601f80091a32188c02a80390c9e20ec056807302e6345c7028e271bba00a41ec878304f239843208e5682e7193c68c8623007209ec121862100aa1e942c083910aee15bc0c98b970c86019c0c681731c0238ec2698dd882e7341c02787831c460f9475940ad807209ec1218d191ca6385c71b8ded0c86084c02783e51d3d01860338bc2807f02b43d287a30c4200fc8b58d190c9218fc3d0871902e6018474a8e9d0df61822030c0390f3e1e84033820d00c105ce38c87a11c26386c71180670c1102b63d287a30c4200fc8b58d190c9218fc6768cf519fa019c24587190f42178a01fcd19015a00fc66c82870df633b431c8cf4807f02b437480091a32015401c81730e161bec10e8e951d3e37c401f81c4843b3464311805500721e8431c8e911bd201cc690802923620f620b9c051015a1ba40048d1900720bac02a87a11c2e37540398d0f005205cc70980670a5601ec40186e519961b8a0b9c6390dee386a056c0091a32015401c80ad02e6087470b8e1300e618e468782db1c35087602a8d19015a05cc0048039043a18e43208e911bd23a7403981f3031a32e210ec009007208746f68df100e60b6c685421d8012346401c805503e609cc74f8e95038b01cc31d821d1d6600a465c4173871e0e1466c8cd519da18e414b8cf5091609e46178657187902b602a80ad02e6336466a8cf503ea09ca0b9c64f0822346432680090072))) (q (q (ReplayFast.packedGroup 6 0x11f623e864c84cf0df413341c7832a071a47bc0091b5923ce0048cd091cb00246e448e1801236c20aec3a302b923761eb89128397053c0e548db83322dca442c3df133114060a48500802f005c4d242e380120b8a35bc3b911090e3e1c786b691b3171c88a823d0ded235e2e386f70f8921fe2e3872b875e0f5438f42c185821caa38fc71f22451abe1dc86af10fd20fe1dc883e900b030440248d1832e06643d083d5072523063cf8b7091370f7c1c94899832a064c44ac34503d207fc76c47998f320082431c7d313d513be1e284ef075120fe3528c30838b0ee40e2476b86d207da3b4c3d7068d1cfe3eb87e71461015e2468056868712e412342278b3a15249074023804224cc0118185044d0cfe15083e88047008401182f192661f844ab40238ed2246418680230ed200840c4891f0fae256c2e183db21ce0bc43f3895285e31af436c8925043a2502011c2f1061a1da419f802300420d0c1b2873f123224bc4a48945067b048c3b542f1861a1da43cf833f00460d240108189107e0d7c1788343008619fc00190bd0fae1f9c48f891512b6254c1ef87eb0679210e41182d8907f17c42fe80ad0e8d0cfe19f87698ed205fc4a747698fd20c32273c5a916890d0e1e283c113010cfe18680230692247c48c83c50fd21f843eb87e7129e255c4ad8953030a16845a28783122a0cf649e892506270a840ef430f8786077a056c54901590c3601089328047008c5fe808b127105961f487e909cd016e2d6816480472ff421a80211266247c02d8023044f1fa44a7402397fa007407485f7044e17c43318195004606640c2817f122a2464186813906260cfc1ed813a861b0c34187834f062624ba187c3c5028e0c3c189c76302750c3e1cc85f7032a17f449787690f06249415082311bfe3ff47c783e9062644fa186c195068624bc18682a1124a0a6436c813b8fae256a02dc01d0bee008c2fe894900b605fc09d8919067a24bc3b6834f0ea2048c7cb405b9292150421a81930aae253c02d84a112810c3641f830d061e3e3a186c317061a3ff241fd023061a3e4a010c83f00420f544ad483f830e1f544a7482f89ba4442010c18700421e84417883b8fbe1f2c515482f8042061c3cf87a10ecf28d43ea8a268043005c0cb801d033200843dc83af0ece0e4c00180770cfe447406341f59f5607d47f448219f9a407c1248f2c902f0d143f6cee303da3ff23dcc957030e1f7c4a74799832e06641d68c31184e0e4a3c7c5fb0bee1f143e083df0dc102b62ce80ac8f1b16846e386a31d891d9e0a5879f077642f219ec5f7032a17f40cc833d06860f6c3b347838b86415a3c0c6910f02439c2b48575219a0de433e478186ea0e04866856d0cf91de61ff910c8eef1d7c3794497893e125a255c5cd0956425c58a44ab894a12ac58647738536069414a477182460d343a883c9214d1dae29e88988eab1e6c2c988808ddb1bb4411423d847a32f23a9c59109b51d0e308886c8e3f1ad43e2412d898e04b429846f78ebe1d642ff44f5846a435414a90bb09ea0992379c5c70f811bc61da87b08ddb427c89546eb8b8616843e286b521cd1b7e5a8912a848f165408082468d9f097413083928623170c371430d86220c34802430f9f260c3c7c546b58c82449c86646b180d610b233bc6730c8617fa337c245000919b62da8bcb0ba5196e3b68bc50ecd193633a8647813211aa000c43b0001188e10f8bb68c2b10bc2f9846a80af10e46e180568c1318247b0848d20c91826245848f1ebd180e03288d88bc713ac88345e1807610222efc009040208346684577970a22322b7c009071e0df413290e104cd14d60f481ff19a914b60048dd51b6207b466c452b87aa25d2293c04704f63fcc7a240b781663012057c0b7015d13fe53f835514f513f65de8af689eb186c0d24015802a469226bc5c30f81134e1ed90e689a3172c891432187aa0c8219dd173067607f410081e920110cee19d81eb108512461ea87c288eb094c124902a84cf0e3c13343e587ca1c1c378908487cb41f437b909287b31ae438b438b800a30fc644438583fe07a41008ede868b3e947d981f31d990cee7fe81ef203906361d5818c864f43cc3e242678012099a0f0c3a303c10c861d783ee83a30f7c0e843158ffa235c2e942f3a2560b6e41785d285930d7466442b5814232da154d12b08c6033c24e885c850f1a8c79c42858b2a1ccc858427987721a943d742778772236a139c19d05523eca123c9b711f6135a10ec2a1042b08c4109c0cf0509082e24f847483f316940eac6a51f19074636c829a838b1a941c141c18fce19b20b2c3bb02c906361ae8fda82e70adc1a68751059105be2d0920e82c708040f49010828b170429740d7a04a3ed41298f2281a71684056c5c10bb102ae1248f3481530eb486b409386c6332203dc5a90f61019e2e4818880c3170c6e3405b81d63cc40028249204d001e193800680ab19cc33b829a809717ac2f986b480932e6c5d94043a19a3ce42d08188807f168453b4039808e00240d08f48801300fc0048e651a3200e417580491c560bd473a878d0eee010a024c7850f32010e73c863b1cd100fe01f8009008639a201fc03f00720bac1be838b08ae48240e04043807e002471580d3015100fe004803905d60bd473a80431a3200fc32491508087346401f863f0012) (ReplayFast.packedGroup 6 0xfd41f88592878314240b44395903e198a113c17f044e0e541fa898507821f5c3f08991131e01843f584e70a720de41dd83b50f8e1cb4405895f12fe1b540ca824713110f0611387e71319089e4a1883f110e089c29c80610781089e443855d113216f41f883f30fae25743c185071296089c4dc912b019e20d43fe87e10932286435e87c70fd5141e2de83f507e20fcc493912b019e20d441987fd0ff6126428386bd0e96135a1c1c5c1070515762ca85bd02921574418912b0fce249c4aa87830781221e1ca893e8a13447c2844857885610b42f5801108150e561e0839502de1f844ac47998856215c44345678812101c0088fec87831f5c4ae43958fae257441f8899078232741ca8921127616641f980a705b220a445084730936250a1e0c185078214e41fa83f11296256448b879b0b2e051c0bf891b0b76159c3cc81d3117e1d2c28348a58f323f3a2b3c3c50b76159c091893091331f9c4aa48878daa135a43fc8a311690f063f389550fae21fc1e0818512f90f062e0912d20ae06144b3896507820d3c3f08959193a05fc4b1895f07320a841f4888b213e44ac4b7487f8b821f5c3f0895d12b244b482b8c9d1262249c49083c1069e0c4a431c40717d218743d6449f819e127a421c3df0be10e560bf8395123521063f5898c8f731ccc12345938f3222fc2844477914211da1cac7b90b2605bc1ca46c1877617c224fc3f107e616f4875816a872b25741ca849f0b2a20fa24fc49f127e0fdc4a343958b26061c3dc849f127e1e740a483f507e616fc4418823072a25543ec8934872b1fac3c683950142056c41f449f908216fc3ce814907e20fcc4a186c1093e124c45287990b3220fa420c7b90b7e1e740a483f507e620fc4aa8599193a220c4218920907f061448b483b8bfa1c622b3c14907ea0fcc2b3883902d11ee64ac87e1030e24d23d9c3f507e21d560918509118a20e41d441c38ea20f2409181c28b27052429c854d0a9e252c4a385bb067a24c43d989590b261d523d9c5bb02920fd41f887b90a0e22fc2ae85910b2a24fc48b83bb0f6625743e987eb12a91ee63a5874d03a625723d9c3db0be11d561fa83f30f361cbc42088868abb0fcc1fa875512b2168445b84d50e5a1ccc378892c89b70eac8b744d989b2157426d41f591ea1fa447a87df0faa32420b1c16303e9140623185008f330fcc1fa88808f1f1a5c09d4779869e0d34562406b80d6413223acc1308e91dae2d286ea8ecf1a9c86546238c461f1238fc3d5075e16a438f473f87be43120ebcac7148e0404580401d803a075a395c01d12011c7e00e871e8def007439546eb803a21fa35ac01d11ad19de00e88d88bff00743bc45fd803a19da2fdc01d0ded17de00e86b48be3007437540af803a02ba05bc01d016d06ce00e81b285df007417745e5803a3022254c01d1871105e00e84a887ff00745ce4107803a041a1f5c01d16d904ae00e812a86db007420b4345803a0ffa19cc01d1e150c3600e836c8437007410d4133803a04ca178c01d21d9085600e915483fb007486c40b1803a02c20e0c01d1da1065e00e91c2832b00748944193803a1eca08cc01d023104ee00e85fe804b0074012405980b2480201bc3390f61008e023890c80432b6454a82a11559007600e83e3004207f401181e70bee17c40ca81970326199419d836b06d21cfc0e083b5178a168486680370bc9007600e813b0046079c075807700420bc44f281fd0bee17c40ca8197032619944318215067504ee09d81950326008c2f2802105e227940f381970ed60c341b583b1178a218a09dc0210046079c2fb85f1032a064c09d42f1804207f43cf802303ce17dc2f8819503261e641f5813b8cca0cea010c1fd107e008409d8932842b0dac1b483b5178905c6364821482771f5c3f481fd0276256c0b7894e82770bc40fe883f0042008c0f38195032e064c0b8833b06d60da41da871b006e2f1409d81fd107e0c320b8c02303ce17dc2f8817085e307f441f8023061a0bc41ac834485e307f441f830d032a064c01185e50042079c0cb836b06d20ed45e2813a83fb1ee417841f183e207f476441998b8210ca011c5fb030e247401183ad186219fc00188d1128206540cb8199032617f407588c107d608922fec83b0ecd17ee48e802305e20ee441f85fd0326065c1328c310cfe065407585fb045117f639f89128bf7000c2fd85c3113217f43c74941832e064c92b8020927b420c49e901503da3c1a49ec20703de3b8249cc3b50e8d244e43189e489df0e5c27745fd8bee17c42fe816f0eda153433145fb838227943f289e083831fa42fd85f70be217f40e04793814e1e4c16c476b83ce17dc2f88195032619943b548998f420f6c85e47ed8b3a244a1c1c4bf0a9214c21a2c19503260d1444c87ec835306a41c1492f98223f7c3e049258e3219cc38d4923866e0ccc1c946cd80e21b3248fc4f724b92466308860f0f5924562e1859d0cce244e2a785d8921b0bd47be490784be096c19a4901829e02c41c647cf8fb61f3c57d44f589ea2eec3f08be289eb1f2c3eb8bb883af0f5c11a829503ae1e7c1dc84f50162053c53244f587721e7c1eb8235071a442c27a447588ea3c92367c0090d9d0cf61e4833c850b04041424813829a204a471c2a311c51b3600486cc825b1724096464d8c2246421c7c381071d)) (q (ReplayFast.packedGroup 6 0x1f944c68a1f0a22274a23bc77108ee124424f8143075e448c2b481190adb18ec38c4477844e1dc40a18cc30faa281438b83f381ba089c2c783f30cfe1a9423b449f82861dc4113849f09aa448c24885690b8e266c7c683eb0cfe1a5c3f2822701ba2804506831f1359135626a8887044d13563ea8226893f17cc2fc81430ee2330c1788781198e3e34396856d0b4a19f411c849f0eee089a252c2270faa150c50d449f844e1f5406e82270b1e0fd45028a1b135e135447d82d882871dc4113891b10fe127c2528a190a86050c36891230922171c4cd88c50592272224fc2270fbe21fc3b8891b02861b4489185c7121a1ba41f18227107e127c24e84a111b20fdc40f4143844e1f7c48d890d0ee221fc0a186bd0db226fc3e385d1844e16c41f883f311ad050e123877110fe0f5435a8a21044e050c2e8890d0b6244bc2ff898f0f6627520a1c2470ee221fc1ea86b5044e24342d880dd0b1e051c1fa83f310ee0c542e986bd11a61244441874b0f36050c510487f844e12943ea8a3690ef089c123877107aa1ad43ef883e848f1dc411385eb0bda1f7c123895908e30ebc1ff4247844e1ddc123847110ee127e113890d0b6203742c783f507e21f543ef8a3710fe263c24f85d3137e234c08b9057117a1d2c2e38a79144121fe11387df0faa28dc2d880dd0b1e44bc35e831490ef11c412385ed0bd61dc406e82270b1e0ebc34e887707fe3e3439681fd0ad21f5443f8a1b2246281c35e889f8b620c5243fc2270faa1dc406e858f07ea0fc41f984d5116a228c46289cb2246271435e887e88e3246c3b8824701ba089c2c783f30faa1f9451988cd123a29dc66385690cfe448c23886bd113e228c452491d8bda246c2f58771075e0ffc11387e5142e07f446289c69237089c3ef87e5145d091e48d8247044e1f94506491b848e1dc448689178d3a21dc489c6110e35243650784a58fbe089a123c2270ee20f8c252849d0942233412388d90d3e1f7c40f89018cba1c6a46cc2270fbe280a123c5ed0bd61dc406e83f5075e330c43b83ff0e5a07f44fc8247138523363b8822714021f7c51783af0b521aa486648778d3a331a3b8c2270ee2236448087d50fbe27b44f489db0b6221dc873912f0f861e042e389830e96277c29f81430a2212744e689d9068a233427348779202089c3b887d513da276c3ef89e901ba1b5436888770b4a065447a827709ce19fc4cf831f13b121de113877112021af44ed87df13d2277443b82270b6203742c788c5062a270424e83b50fd62762480c7e9044d23d62d281950f59236611387e906ea089c3b887d50fbe27b44f483e107be260c4d982270fd6276446c849d13b5236624f89da82870374113858f07ea0fc40a18a788a23089c2d783f507e2144246bd12b019e169a23bc9af014e0b6423b882891a30d7448848c581ba0fd43dc48c18b4a1ec43d683770d521a5c1a285ff22f60db245fc1170db21d843ad82f10e2d22ee26286828ceb1e8487388f906ea04642c286752199223e15b834d13551dae368878081bb0374113c22712a1169e874849882ef1724099817681bb169c06e87d50fbe150c29f87e912fa25ec4b889730ed625a2288c1230752447c28845a781ba169c3bb48778a8627722d3c0dd11a21f542d3483f8a7e28822d3c95912ba14fc2d3894a8eef150c4a347558a7e150c50940dd81ba1f5406e883f044e060c3eb89e281bb20fc3aa822711ae21dc5148a1d145a089c2d686eb13c603743f38a2481bb089c2d686eb13c6171c1dd83f50fd61fe43bb905701ba26a4136912d142a26ec1cc872d13a20a8426a834f1176223c0b24877917e20fc46b87e9118221dc46285a78b4e1bac3bb877091831fa441f88770fd220fc46b88c1118b060c4f448c1917e171c3f4883f07ea16b413686eb0b561cb43b889dd1306415c2c484d5136622d484f912b13b51dde79c826d0d22065420ec6d50eed0c662e384bf07c204cc20e8177063214dc2a58174917f1d5445f87e913bd22fe0c1883e916f16c424e8314914b28341f883f310ff16c42494877830627b241fc22712ee2294113897712de16c43aa897307ea0fc41f9887712fa171c891883f07aa1af43e287df0fca1d7c3ac897b12f20bc41d7871f11321ebc4b689710e5a127426a887f092521de11387d512ed20fe11389770b0e163437b897a81bb089c06e8a150b2227fa06ec5890b1627e206cc0dd01b200923b8c7e9107d1d5648b822712a21d542c5893f0b1a25641138951050e1f944aa4755844e25442d783f507e20fcc3aa874b14f222fc3b889590f3622040a4891b0fc605ec49a477191822574113895107e20fd43aa874b14f2231443b88bf116e16ac79c826d12361cb439084d5128e224449687e50ee22554498876105e12306113895107e20fd43aa874b14f222fc2d783f30f3a1f6c4408935029205ec48d475591ae256411389510eaa25743ed88c08eab089c4a885af07ea0fc42d5891b11b20f6c3aa893091b30eec11389510f861af44a18315044e2544252849d12aa1fac49f431587e20fcc18a849291af089c4a888d18fc623060c18934914b1fa44b448998b4a1bda443c7e5146520fe3f289e6903f275c4fa89ef198627da3e3c17d131d164e113898b093a261a113c187044e24d22aec3f507e2229224fc3cb093d1426232813a8a0f) (q (ReplayFast.packedGroup 6 0x150c2e383d50f8a1d7c375857122460ebc3cf829d23f219ec663839305ce0c822a1c5c7225a22640be8b8b16fa223c5bf41e181f224cc43e86eb0b5a1de40f082678fca294a0f0c0f912661de443e84ab0b6a1bac2d685c71132078413385430ba6235441282d90fca2a92133c5c707aa1f143af87590dd615c4486849f0472099a0f0c5b50dd616b42e388990d8e07842a185d311aa20944db82d915251b1e2e383d50f8a1d7c3ac86eb0ae2448c8968899075e127c3638cc6926723fc3bcc87d01f21de448bc5c72246245c462477981f205f43ea8a7501f221f40be87d512661de44a18aa88ef316d40be81f90b662c943bc849d05b524ce411909f0ef121f649988bc84af0b640538256859f0e94344879b05b2029c4118829105a21f442a82ce92870b640c18a56926703e4499894182fa24fe3ef8a72927712744544935810e08a2499c0f9119a171c89186bd055224c63ef8b22855316d415449078fbe2a9a350c5c70d42448a1e6c3cd0f3a26d2424c58f0b0e2d843758b628d43212446244f18d4213c2424c3ad0d42233c1b387f78cbe1c6a3c0c6570e311de65928ac1225629d2363c29d10921b1c0d385328a87150c0f0ca4d1656078454f47058f022b2a377c14f17311b36004890689b71c1437742f98d421de2174c2f905d10f461e884da82171fdc08540d183421b32019c03301a1249e1e183c516ed09b63b583b5043607f42b587af0d3a0bc42fd868281f31fa407c421b876a07f43d840f981f22bbc24e8af081f31fa455787e9043624745318aef04da2bf407c8af084db298c79f826d1e72185c4938af9125b04fc57849278b8e1dac2fd810f15e1243643285fa8c870f0c52b8b1906262aa22c4c58b0b122c3a234c2a11549086e3f4890c835f0ec4321846904d606bc0d882370472086a490c3b50e7a1eba486c179121a24763ef8afa921b243448dc7d515f9243652287e5225a133c8978af915b21d7c3ac86d105e223d4579888f158a0ed40fe87ae88d3190c134410788d231aa02dc10700b51b8613f90868d8f1b1c37045df8bbe336247fc7d511fd231636888c492131a9c54148ff8fca2d0246cc65f0275108e31b8422884f1f943ef8b3e84cf099c1d6842707dd235e3ef8a8c90930eb437187a107aa0fbc14e836704722122466c7df0faa2d0a462c3d50d6922f63ef8b168d8f08e436348b787a20fd2452c7df157d0a7637181210539227e86687af0b4a429244dc88f1655221e171826490ff183c4f8483d977e20f422f4877870e03f48bb4755a3f21d52408c5c7102121760c7822a8eab1d5437042c18eba04ea0f7c4c50eba0b020b1c1631f7240040f7902e8dff17ac7c146f5a05a1bbc83c86f520fd1bbe37786ff20f5214e38c89250dcd177e2ef8cec908309ac30d8264907f2d342e8481f8fbe315a087c463019e043a3fbc7e90fed202e62a8c7f16ba223c63047f78fca1f7c64647c78faa1f9464746998b8e415a318c5c70d321aac31885fb22291ef611c880a8de717ec37945e58b5217923d9c36d0ced1e0656f888f16351dee2c7858916b11de632f87148eef00ec8ee4771829e24223b4c4c50ba11d5611c826a8e4b1e8411a889a8d9318c40c546ad8d5a1de456c46ad8ef21ab2361c137025e0092356c35515851a6e6408c570e5e314232dc72f15e5190e1f086950d421ad22f4c56b21a5176e33085da868f0ae41a345d18d5a1a6c09d42e980120ba208ac013022a016a2d9c543165d164e2a18b1a8a5730447ef852a88fb11f42c2457b8faa2cda2aec345022d155e00d8011022914465938b308a0f0c3438b44d583b21da2268c355159d01b60368294859b214c1cb83c304620b345c244a581f623fa24fc6ab0d3204ea19ac3350e52265a24bc39f02b511de8958c7687e716d423b40dd87e6037223bc5b117110fd63d1910a81bb03742f443f381ba1fda1f8d09f22562c721e0c46109090dbe1fb85570af50c6627d865a862b16b40ea4271906220cc3fa887304e104fe2de813e848f085438d413f8d86033c89590e9092d03e62d9849d08c644ac06786c910b901b607c806d027d089e186829a843717ec18c41438b8e12fc2d2879f0f5a433439d837506f61ad48a390e681bb089c3ea84770d7a050c3b880dd0b1e086c26a8cc3140a0fcc7c685a5094a22dc508421b8ee205f410d877107aa089c3f284770d7a050c1d7824701ba163c4c688410daa1b444c284710d6a261c2c98755113d086e3b883d5044e1f9423b86bd048e086c35a86d10db628342e889bc8437089c2da87e508ee1af40a1877101ba163c10d8a1f19861b5436889fb08e2282424e87550629086e11385b50fca11dc35e853f0f66086c3a5877b06de274c4e786d90ba226c21b7c47702861dc41ea87c50ad229dc2bc82270a7e16d41d7879f048e03742c7814706de141c08d83c1006e0db41fa43c188ee0e1c268436f82861dc47c682270a7e11dc1d7879f048e0fc41b7849f006e1c941e0811b09a30d1c14583f588ee1af449385d112850f0611385b507ea0fc41e0449f8ce604ec2fe86391c99086e11385b50a7e1ecc3b883d508ee050c1d7879f048e03742c781470aba24c424f87bd068a1d6c2fb8899043619ec2b882c5198d127e1f88e8b1cbe190c225842a88ef091c3b88227093e11dc26a83d509a2124435a85ff0e96) (ReplayFast.packedGroup 6 0x10c58980a906362b444488b29031a2b9419e8b31122e2cf419ac74f106e2c7a18dcabb0796052419a8ae5069a05cc15b8b31122e2cf43a785bf079a243c41888710f762654141831a866b0e741d7823111d22a2414f819d1132082e05388df05b105961e1834b056e15dc19f413f8b32029c0ae81de80872c4c0548af702ca2bdc021813f039e24aa09fcaf7008629bc09f8ae51256066e34c835b166104fe021818915ee0eec2d6855d1255010e57b816515ee010c09f8aa3066a24aa09fcaf702ca2aec57b82a100860f0c09f871d03be05e4528413f85420f0c0bc8a5103be1f5c1aa8b3d0f6e2b42021caf714de04fc55181650d4a0ee4021413f95ee04fc0b2c7e1167504fe55d8af705420e643eb8b3d027e1c740b2888b0317427c8958b1e827f04545288b1f0dda0b62054c4ff02fa066c43e84ff162629bc35b8a5116722c7c09f8abb04162a8c3e98b3d03162cc40548ae506b705cc19e8ad111222ca2054c0a9046a0ebc3cf801d01be0644073918f116e2104256420b8b321a1405382d906b6082a3e4c33d16611ade0c184ff83360b7657b82658fce2ce20dec3450f91066e0c3887d0336099457c82dd154a2c542d081bd157a0a841e1818514a61e4c0ef867f06aa43341da8ad2837b2a9458a884307be0de41da83bb164208cc5698a530b0e1d2c1aa8823213e21bc43d83c50b7a302c0b58a8b019206b414a8ae7037a0adc5cf42dd925a09963f38aef152e1a140c28a450b320b6405388291142082c57841c18b3230d20cdc87d1152066c27f8af912662a2c57c8abd054a170c0e0892f15ce0da440e419b915221f427f8b15030a2be455e893314a6166457c83b90b421ec439681c115ce0d3c35b8a710be20e04529819b10621fe20cdc39b104a21a461a80a121660994569819b05b913fe27f87e715dd250e8958b0c92671f5c5a048a990fa0ee442188a9125b2d04490c7d715f122a643e83b9108613fc57787d9163113ee1b584fb06d11d165228af302022b1227fc8a912050d5e27f83570e8920ae4158aae921b004407149038fce1f4c57e40cb8196192426b48a990fa168435b83b91086240c3f388a892071f9c55748a9925a298a451c17d14dd21f643e8b3b0fba2ce244cc18314a121f60c3884990921f843ee8af890f705fc538484995f61f9c59f482b86aa2aaa3fcd12b16411f460bf8a728f9b05fc531414b82961f343ec8afa82972be43e88b3e822b3ce434e87f90b5a1dac1dd814b0f420f6c3e3855d0229202e3f48c74890f133c243876c8f8f1dac10d84198bd610623dbc76b225e133c36a841b8eb60d14178892088331b542ff40dd8832106c06e47b5a1420cfe1cc83c3067d12b61b68490866b44bc36a86d1099e1a9413c833511ea1c844898746890f44bc36881cf099e0f840a687a10e421ca413c83930482121c25641cb875a233a08ac5ff0daa072c1ff82f107ea025c08a82408f531f7c5c6478186420ebc3b590570db2045c2b483670232196438c43d9933613cc1ec42f3893a0bca3bcc7df19051dce1d790570ad21572395c7df195115763b5855d0d3a4332364c99b19811b1e481834480db0f8403680e4895b12b40724015875604f400a82b906ba23a449b433584f21dac267912f0c8207f20e8c7a107be1ea411a83b103a22d9c06d872b01620944319412b84f207543b581fd0ad21b54891410d846a0eb41ea87a10db21cfc47c87c3066a1c92084c10d021204ac06c80e48c63190418c455f87320e5c5fa4543870e0de41814143893a31da07cc1430a86050c07c869902d31f5458c414382d203e4318855f01c205e416985cd0362042c267912f03161d641b687e502861b1c36489210cfe1dcc18f87e916b91dce3f48c788d931fa440546c78fd22fea0a1c619028518c60be81688abf03e40b4817d0d321f542af45b3811603b22c9c7e914c505a60b480f90a5e1a642a3c7e514e114be3ea8a748927127453441698b66151c0b484118fca1fa457c4169895603e42e385b50b16109c89688510306062c37588990d7a15ac3188823104a427c45188d50ba614e42c9846309261044297811b02d20f243f28ae68c631f942c345cf947a2a54549888f153d16ce07c86990a8f1f5447f85470abf1fa457e454781f2157c2da858b0306295c2e78aa905b2209446a85d3119a16cc2a385a5093e3e3434884708b9f07144664587954a0b64529455f893a2c922adc36321ad04c636b813089f70f5c8b7449f8dae1e02244c1db0531078606d80df004906a62d68f390096086a0c5c3df0b8e3fe436d86b50f8a1d6436e879f046a0ee40c5849f03522d4a0d8c7e90f8d062e1dc83df046a1ea40f0857100060e3433f80b910561ed40c581b10e6e0db20f0c3df046a18c47f9882b017206c436441c5875e435c1e9823504f2071435281e1134e087c38d429d8f5221ec33f86ab0006122427d80b101be1dca0f0c6a510f503e60f080f90fca2af207cc55b053a245c07c455b83c22292253c2d9094e22a214ec1e10faa2b020f0c0f903c2157c2c3855b0b1616342e7829d0f6e171c89186eb10921af40bd8b870dbe327a14ec0f9030607842c5858f0faa2d8a0f0c0f910fa078414e89170a871f9458a429d8faa2c640f0c0f910fa1de449986eb0b5a078414e87e502fa2d2214ec1e1126603e443e87790fca))))) (q (q (q (ReplayFast.packedGroup 6 0x2d544718b6485471aa42f2427d9576238c58f426d8bee1f1212cc9130d69095e36c811704ab15b43b5811720ae15a408c41958fae306a052c2a50149047e3b588f5032a1a7408f82f083831ed48954191883a09b20a0c76b0f8e05043b0841a814b0e6c052418b873e1dba0c0c25511f60a1200ec23507720f7c00e80e701be064442090bb07ea0db41f5910c823f0d147eb410f897214f43dc40dd8e9e2b8a06ac0d508d22be206ac2a705462a5a054c3b50be1010e31d8712804300840c380428043010c054802101aa037464e8afb0f06057206ec783193a05aa06ac0430152008406a8aef193a1f8458b40d5808602a401080d501ba2bf464e817081bb1f342e18c9d15f6061452283a70b2e2abc06e8a7f15e244ac0678831104a24140c080a1021e2b641b4892f037e0d4440e8f55200e03a4237849b10c2402c3d58aed0c1e195c48a865a821f170c1ed81d321ce0ce43ad87610da21c6c43f813a81bb170c64e8afb030a29141d3859715e2118c2de912b019e20c448280dd15b20704576849b0dbe043c08f86bd15ea0be40c587168383170c54187ed0cfe2bcc39787aa81bb170c1ed81d321ce0ce43ad87610da2236438d40d5808602a401080d5193a03743f087d081bb32740c287e1078a2afc52a8a8d06b20e6c15283e901ba222a06ac7d701a905961a281d281ab1f8464e8b430fa232740c28a55157e03540b385c3193a2afc5918463225616f40678831106a20943fe81651612126c36f810f092a1af420982f90e2e2cd40c5c6950bf5059664e818514aa022c3f680ed165a26dc56a90b30bb608dc31640d5814205940e04021808602a406a802082d71f5c0b541318e6e0bc206ac0d50f062c643eb8aee81ab1e0c0988a9715fa03540b8c7cb15f503562d0817f14c61e0c57e8185148a0b644118827213e242c45c8995019205c456280d515ea170405685d915e614e408087330ea503562df83cf0e9a05cc14287bb15b22bcc35e83d70e2e0a6414d869103b20352098c1310f06062a117cbe922261c6a098c1850fae04c20efc2f1219904c63c1813102d71f845a141318f06295c16c8823213e05fc53a83c50b422c942de816b019205c40988ad682e30ed43d890cd0e7a1cdc18682f10e3218fc14c413185b2208c84f817f0f0629d41e285a1164a16f40b580c9104e22e41aa8c0b151e04c459b85c1015a1764597853902021ccc26c413182620a141d48b2f15d642440d686d301ab0de41ff402180860354010415d8f962bf206ac17f01aa1f8457740d5830a03543f08aae81ab1f8454b822f14c50086021817f004102964db83531f51008602180a900422c5c5778a9b1566249c53383990542029458c81711619029657780a515ba0d3c1f4888b213e250a010c02102ba09f42d0818503be0b3c12c8257076a433433f80d50f26062a167cac50fae2b5a0aec02102b909f657d87d7168505760c2815d03bf298c3eb8a7482bb0b1c0ef882b079605741aa8a97148a2bf416c85bf1046427c48589950efe09f43dd415d86aa2a5c5228afd014e08c42cc879d02b9077e0ef8259955e1f5c56041df83be095e54b822f948a0b64411909f22562bc20efc7d70c85066e54b818b8fae2aa206ac7d714ad00860c2802101aa2a9c55f8a7314aa0b640b2c82301bb427c8958b2281ab061405280dd14c6296c52e8a6105420d3c06a40dd814a1dac2d0818501ba086c36a856d09ad03765628a931556290435680dc804306140108afb154e2afc5398a5506aa03761e2831280430b1c0c280a50d5a00845318a5b14ba0a8406a4021858e0d94356814901ba00841e482c702e6223c0b280ad0b9e2adc1898af282cb2bd455083131571008656c83c500422b640ef8a9481bb291451e8a3f14860a846ff816481ab298c52d8a39061e2972052c76b0b42074c3ad8761068a0bc4048c9190e35010e054804301aa02440e28b3b06b6028e34c810c8123010c0be8abb1626062c59d8597008602a406a80a315a20d6c537818d15ca0eb4467818306920d8c58f8a51151244ac1d381bf106220cc412887302b602842788091118a3d8a048cae516621a3404840a3957629bc16380a315ca05cc59886a106b5028e398835b0292165c3cd894d225a060c5988b1f14a216ec231912b019e20c441a8825120a22043fe8497074212ec25e80a5014611bc343868101ba12520c5cabb008602a406a817d14de062c568812b031a2cf419a8ae4831707e4594831514a226dc0c5882281ab010c58980a91546095c06a8ad103362cec0c68ae51146060c52882d910461f2c84f8b3d07521a64598419b912205f40c1818d165229bc5288ae50b22029c16c83c90336208c4148b3d213e242c45085bf0e9e2c7c4ca87bb08c6123c23940d580862c4c06a8aa316761a240c18a51014e1cc441640d5808605f45378257008602a45518b1302920e7416383d30306294405382d9104620a441387ff213e242c42a886b01aa2b943c08b95056e2cf43ce85bf132a1d3c1b980c9133a1eea06ac3af21ae1e7c1ce877311d22cf4544899501aa067406488dd045e096433f8cc71f1a1cb42d2837105c1095e02188a315762a8c0218b1306362cec1d28689059e2b4412b835b8f962cf212bc3ab0462060c4678a5106c6095c14f8a88859f2a8c1e5814904620b3c44c431b9576) (ReplayFast.packedGroup 6 0xb1c095809f010a03ac00b85cd00b6005206dc2c70256027c2e680db030602fc085805b01be03b206dc427058e04ac2e68017002b062411d801501b623fa11dc2c70256076e15388fe81b70f4c1d583ef0b521ec437b82a30e6e0b9c17b857306da03f40ed80b7013e0a9407680df07f6009204fc23b01b6119c059809e83b7037c0ed43cf8b5e0fca151c5eb0bda0a8a0edc5190532076c1c743b38f9e2bf43f18b42847b163c2c58a48846f09ec2758304821336f45df40e588764182070c56b1d55005e163812b002e073c11b40c3893e0854480850680db030c1d94017858e04ac00b83cd0821005e0bc82c7025603841e782c7025644bc36e86db099e1e840be823d09ee0f742e680e500da48847f18813052a0de411d8109126e005c085410987c2042436343e189e62ffc3b643cf82fa06c2036c387057201b211ec17d04790f361d5855a847b08f407c87e915e908f6163812b082203842e681f5076a1a8c477873d0e6e0c3411e82990e2a18fc0fe4251846a0ec412843778faa295a095c37702420c3c0a1812b119a2244297818d07831f54597833d15d504ae1d583d50782024c0c681831032233c1a4812b112224fc3ef8b23151a2ba489581bf02461d442f3412b89ee17342a98b27079a04ac3ef819f965a0cf4574412b879613dc59385cd0aa604f404985af198604ac5af819f079e29f414f8a94879f048c19e866d16361274587419f829238347c8812315c22b7c56e84b9033e44aa1e6c09314c2296449f81bf0256400414f8a5a8783109c448818d0a8e1f94573833d16550efe3f28a8a874f1f7c57443a1824629f21cfc58d0b1e29521ccc6d50ccd0dde3f484110286048453181418fbe1f5457d8afd11220504579833d15b10d7653183a915b1050e0a1835d06ee0e641ce812b0af50e661bb835d02860c3c0908399073b1f7c59a439999862c445368aa10306293c16c83f110450dde1ae83738fca2cca1aec14306ba0dcc07c8cc311990b6e2da912b09420b6a1b9c0f90b8e448c462869f0c261c6a1aec8ff01f2171c38f842682871fa41ae858b06e60c3c0908b810b6a1f7c6418891177a11dc84f88d30286174a1aec37306ba202a1b9c0f906bb0d74208437190ba1c621aec7e9101e24721adc6e70c721c6a18cc53b06310d4e1e48319824619b2187caab02420c3c52e87df0fca1f5455f8abd158222440a08917156e2ab419e8ab8855b0ab4548430f8fd22aba090c17d02410a063ef8ad482431fa40908ac482ef1f5456b412d86763c7c5df4121846e1fa40be8af1061e0ec40968281024104b607c812d02ed0c3e2d8817d02f229142c78a9706322bd429f830f068a2bba187c5cd061d0c660be85cd01f20c3e187828185022472187c30f021509f62c38b1482430f840a6912f099e04843208239063108de3f4817d123506be2c086248123133c2d484e700861a8c39080910e8d05de06083b1099e44bc320875481b30fec06c41338d3e1c6a096c3b1119608dc353827d018213c43de88050b960f840d785fb02ee21d409980d9089604b2099c177026614dc26380d8868b24ec16c433f85d6201219ac2b7078e2e1469b41f5839e07d218dc21506250c5632691910c2e1c4a189d10908021422170c37712510b7677f8bf7087a3bd2166c04508150aae009890c854b02240428024850b03cc8b6427d817210c2136c8650d4a09f413c41538c8204ea09fc5710af209b447c404980920474010404982a601241da813e850305041da912f03221b54243427d8e2e1cdc18640438d461dac3f588f506ea1b5402187c284e716943d6873b0e6a141a0cad0a506ea047a0c0c59503020a1425c80a1116a0f0444141678ee202da08fc62f032e1f12024c153023e2b4457b819502ce01240a98a5115ca0084351888f165224ac3b584cf225e190447a41958312059e0a983bb027f1fac010404982a6012408fccc30041012657b8153009222fc0ca8153009222fc581816706d61be4544824504e501260248af6814b1dac20c811e80931f5c152827d02ce0dac37c813f02a61dac20c811f014a133c3ad82f1068a44b402440a597e62fac5d08b4f182a0f0c052404995a2154c38d81130cba0a042a2827300923dc2152c18904fb059c0a9811502f21f5c37c8c49183609f45c8416795ee1f5c0a982a5167904fe6248c1b0462322c15083c30abe31740a9816717220cfc0bc8dfb1bfe22345b5813f059a328405086a3048a2582152c76b022a10640c484cf0eb60d1417887f682cf054c0b38189022a312460d827d9916070465641539672054c0be82dc82031ccc08089b721920b820a9c1530fa62cf2132c77d1f85054e537815305ba0994448802115ca2ca42d486eb0f9109960a982dd06ba0c820a9caa3004209940a98ad115ee29bc2d486eb166205cc572415395a200841528153075e23a41498a6f0b523e3434b86a90bfe0ebc47486eb04fa2a2417c82ab033a3c6418a42a5804216a4132831305ba060c1d786eb1f1a23a415286970d522d2c14982f90bfe450c155819d062b154c1db43139706060c5a342f985f2230434b86a90e6a0db42ff430f876a11520c5c2851002062a17cc3bf118223d439d86dd0bfd0b364128cb702ae158416642a7854e1a5c35487b30bf60b3e39b88ba854f16a463183bf0bca1cf436e8676854b)) (q (ReplayFast.packedGroup 6 0x2fb45ab877b056a047a053cc530286073c136880f11220eec14d8bf918ea2ef463b812b16b5024600e81630ed6024401b87eb09ce1a8c1ba8258812300dc0218091050e31f45c08b5b136e223c4118c5f213e22fc12a40a382f21de434c8142806f03e457a401d806e23fc3f2801d006e0054569401d8fca029c05182c707be13dc06d8169075e04fc19085a50f62433400e86170e6a0db42488f85052e0a641c3838f01d2183431d8367048a08a206dc0db006e05de0878b2a81b700dc06d82668257163c1a240a7825600dc05387e5006e028c27b817d01b6099c5388f110b1e16bc55e810f16562c8417982db162a0fdc5834169806e109a053c7e515a5028e3f287e915f200de053803701460ebc00a825702ee036c05380a3198600dc1d7825706ee07140b485af0faa14fc0878aa9032a2cbc58585a5093e1ec4866873505e1028e01b80a70352028c46641a9806e036c0d488cd04ee241c17381170db224c43ad87170cfe085418f83468353233401b81cf127e09c402dc015050100de05380db09ee04ac01b83ad02fa016c13c81f90e5a045447481a902ee13dc59387d514ae0d0c59741a983fa0e6208ac1f9064e076a02dc0a7025600dc0aa894100b623341a38931114a0aa435e8115092105561d683a311960304353880502aa08e4317871b07de188c1c0405b825608da01bc12b014e036c2d78213075e330c0be805b11d20a4c0d4830f006e2b2429f82f3159506a666181a902d21f545478a571552082c56041a9998616bc27b85cd014a2c9c2a981a9047a086c51f810f156d086e10d8234847b28ec0878a84846b2a6c1798a9c835328e40878a6a80b7029c109817d1986036c11e853f00b608d40d481730771084e14080a71262036c13b890702fa24fc1cf88a5225620c441289b705b20d1c3ef853f165a0b6c1fb8b08819f08c40f3819d053e094433780cf04263d0424588fd1f6909de3ef8a54846f08dc49f828104e305cc1d3405b8b5e016c2e9420b833a0a7c118820a846f05f405342359596127456441b187522b7c8958aac835306c456e405b91a6235484f88250352016a053c7e9014e246a0cac58f094d05e63f4881e8293085438b40a7814e036c7a640a78fd21e8406d84f7148a058c3b58149014a1694448804304ee1ab41b28aef152e298c053814d0b96133c89784f30daa2bc420b83c7222e3caa0a4c5cd0292073c0c4414995e6043c01b4141832a139a08ac3390e2d036e0c1841103061fa41e083bf022a0a1c06d8afd155e2bbc578858b078e140208ac0db02f2050206dc3c10b5a09dc1df85ab01b6029444885930fd22b1411b8aae81b70f0414383bf0b5e045409583d301b60d4c11a8149159a2b2c1e68ac8846b0c7411a8aad06322ada0a4c397029216ac27b8115027a0a1c1ec812306960adc27783a904e20d946c543dd8daa1c621ecc5af15ba2b7c1e68ae086a713dc18e85cd15e213f456c83c706a50f4e1e085ab0b250f3629d82f287932afc591821d154d0bce2c582f2878f127457743bf877e0f041dd818308210eee1dd82568783060c0b143bf8fd2060c48d41a9875206a2193c3d5075e075435282790ad2227c1934237952e08dc56c43b98926299a11acab3093a2ad201bc12b0242297a00ec01d07be0ee411a813f219a1ec439280370d56236c442873e8767214436d86b48747242419f43818d4e0d6c67541fd87721a943b582770f5e1c5c38d85690c221b5433081fd0276269c39083810f890e661dc86a50f5e1c6c38b861107310e36353880504a203047f9412d83ce04b20fac1f50215082e1d1820a819717d40654347917a008219ac69f12010246407809084a30cfc13d40b98172094218ec589004104fe1bd813e85cf17cc20c412b858e04aa0a1c2c7028509c61e382708593079c41e42a58cea1f0201bc7a3006d0a7623a8004815702ac5d3824f19dd02ae7f580ab20610a6e2d785b5170108de0a48123046d09f615b834d1d51076614d81d9071d095623b8c2c8477120c0764237878e0adc2d7834d0a7e1d4419a831d0aca142a0c5c2b7069a062a10dc29f033a3ee20e8c38f0cf900561638014835f160c0d7410d8cfe000c06640df89ba033200bc4e9046d00560958015002e10440e8826d0765005e06f8017119a109c07c810c81bb037459b40df92220f4c1d882350f3e0a7200bc3b1046a0f4c48880c1071a221a00ac2c70256005400b81170db2037c07c821b02c60b241ec421b858e04ac00a8017022e1b641da8254828329d43ed8a62802f005406f80f9002e233429787e9112215ec0ed818d0281076e2bd83c10a5d06c624e8ade83532b7452182d91529037e00a8017058e04ac40788cd127e1a6408b816301260b2427980df0c4e067e1fb920a82c71fa448e40df8fbe067c59a408183b20d1a00ac427058e04ac00a88d10821005600a88ff01f222445938017058e04ac06f81a901021b2206fc23d0a8e16d425585d311aa20943f2827c81b70f141e48ad880b7299c51c82d914b50056163812b002a109c44881db164d005621382c702560ed488e85a90d2e086c04f8015030602fc0d8805b0dba037c24440158b520ed43d88737002a17344488559223a1a5c10d8017058e04ac0c483d3079a0fbc468866905ea23fc1df86dd110a058a00ac0151122109a00ac42701b6) (q (ReplayFast.packedGroup 6 0xe404a81cd018a0a3c145864b0c0601c4004814101da437409c8393003e097c7f040c588961c5413680c5039d026e136847b068d025602380d1012a0a4404d871504da073c06cc621008e471c22580c5a2fe0d2a04dc64b11fa0d4c8b2809505120a3400480470342188432580c503c2026c0dd8261107d026e15d82e91f3d02561a991650072084400480470342471c32580d10c42434404a80d901c211e40798523013617240f185850ed206ea04dc047238e03cc1a9916501c218840688039012a0364868864b0c5a026c07c81a70d5e174435d81ee81f300e400480470342459423c852321a2084432580d1048a0f448e883db01f2029c325885281f30b3c17940f38c9623f2070c621008e03448e3835322ca025406c844b0c9623f4868864b01ce038431784850a62119416040d9a1a2112c32580710b3e11fc47e85e90ec61d7409d80d90e361b8a06cc715020e073c08580e2812b43443258095025e23f204ac04703420d4c868833701e60ccc46191650012471c2258039042201c406880250136248c04a824505f603e2062c5250a52033204ac095018a1b3c1d68fdd0b3e03640c440f3808e188400480f30366026c49182e90d9606ea1a9d1c706a30fdc0104337851a0cdc868434b8bb20666325807103310d1e38a81cf086617043b843458dde10ca19cc6390b4224642ea854f0cc61c3c3d688f509be454a041c08701060092197d0a5085d0bfe1b481bf05410b6600f801b01c50a8615087090e0e406a150d0470e1a407210bc619229907d6209804281af035c0fa8f1704963cba0fac249049e3f520aec15d15f5075e2938268837f231c1ac835115b1064657887d71649039622f80e50085055e13b840c828305fc00a817d03e904fe28785630a19010e09f804315d904fe0c381be80871f9c3eb8b0b00860d14150813f07c60ce40b781850aaa291c896839b042e0fa44468825160e1dac0c8834703ae0b640ab82ff01421fac351814080870d141978b070086008219cc3c306710a86150834486730ce409f83c502fe2dd21a2c7e116110a861a28339068e0a845584347827e327454c4345867230cc1508c030687047401043398fce04fc1978783160d0cbe3eb8b0a864f1a9c38d413f802a1f8409f42ff98b226dc64942e795fe005216dc87505fd0aa620588f1081109b637a826d0e0e1c0481a40ff81fe0dba072c2a905b603941738ef684cf061c133831984b20c82133c32104ce0c643b0875b0db20524010432584ce0c8600a81c4863f23dc47081f311e50c660c380150632071218ec5a100290c6612c811704cd047e08f8960856b1e7c15a4045881601146624125845208b41978124861f0da419d43078cb22362179c6a90f1d07ee3f387dd15f507b60fd900d03da3f4a0fdc20703f63e9a178c67909090b9e16d84391e050b76269892e85b70aa40728443086e3be2072c447088a039215ac7a1014d0aa616e8bf7089210fc82e429b860e0ae41b441bd87b606f2149c749233a135a140cdc7004109fe2d086f082170054374817d021500f6174803c84f3224456942778c26186438d4271975246d2136c4db0dea1bec385908e84cf1f740e742598f96076a109c7e10425095e10980150fc20712040c45b229501261eb87650101005600a8048804300540104057802a015a12ac0150d19094600a8a6e847b00545514239802a2aea11bc015096908d600a84b2843700545944213802a2bda105c01515a107f600a8b3083f3005457241db802a2cf20e7c0151671072e00a8a50838b005459d41bf802a2c120d4c0151511065600a8bdc82f300545e94169802a12c20b1c0151875050e00a8b1e827f005464b40cf819e08041038cd8819f33b40ff8e12814f033c05340b98026004405c80e282671d7c404412d8f461e9409d412b837e048c7c5412187be08ca08fc8210496093c78a41158fae32d207cc0f90dc209fc8298785212903e639688c904fe42243c8905481b7036c5eb87311761036e39787331769033e3f087dd0f96323a053c0a70fa61f5c64640a799221f9c65d407d886a01f202dc0c10ecd00de06483fc803b08542424015802a23fc01b801d00b61bac2d480f880b7005406d401d884e005601b801d002a016c661812a80b7233400ac03700b6007400a81830242047c1d78cc302fa23a45888257022a2a845278b1d063e033c05341219ec603e446280a38cbe04ca02dc01d006e0054051805b198603e4567405b80b6028e09088ff025a028c1908036825b109c090c0a3006e00740908cc3064204ae07c857a8243233446b801d024244b41ce4121806e028c0e582c7023e1a647b1852b118a184c096411f803a0e72051c2c701460d9c47f912d01b700741b940cf8cfe227a051c2c7006e028c07c8367198644b446640a3803a15ec01b82c70f420f5405181170db223e41b382e70eb60c941f6860b0e2e183c38c40a3806e0b1c00e836705ce05f40538cc3067e028c06d811f0242033c5434121803a1caa08fc01d0f51003e074800e81b700743ef8c16814f00dc1e7801d0b9a2c4455c8b1d14da1f7c1798b350a221dac23840a3803a1f7c62240378fd200dc48d40918d521a5c2fd403788221fa400e809101461dac0538699032204841878c4f16f644ac4188825006e010c3f584e7023a0a1c3518375214a) (ReplayFast.packedGroup 6 0x203c02b4037806e29d40bf81da806f008401b8aa9023a02c201bc037016302c402b403781622bf40ed8021018e2b0459285bd030a295c0698b410d46203c3f58ad706f209cc59789b7111e04044118aeb151e427c01b81ac81a702c43f38afc818f02c457e8021018e203c56b835503822c92063cb4111c62c92058c18703b501f63ec8af080df0dd491f40698fb22aba02fc3ad11d1015e0b5815c80a704c4058405182ca1b44269404f8dae04b2015c3430dfd00560078fb9009e3b2c00a8133000900560078fb904ca014c7dd802b001e3ee402b8021002a198432e8051150e06a47d980d307ee1e444368fc0802b00840298fbb0c76003c470861307ee199400a859f00be3f0439081970e861d1c232816f05e60ed424291f5150217043b8835f1f92057c8b6405f801e1e247dc4015802a086c7e0872f0641015e0078fb903ce146c028c0531f7618ec0078fb911c236bc01087891f8218443908f0d0276085438b83f700a219ec19582c480a7003c32783b680a31c843a0801502de42fa027c05108b6013a028c00f1f7201447da80f300090146002800f1f72031c79d8fba8057003c1db8053001e3ee427b8051001e3ee4010802b09ee003c03091f480a7003c7dc81110a7a0d4410d40519f86154427c8f7f1f6a01bc84e404f801e0eda015c7891f81005600a886c801f003c7dd80050e0e014c002800f1f7600ac7a0805708963ed2015c04f00563ed2027c00f1f76058c027887903ce058402f806920723efc7658053000a01442458219027100ae0b1800f009e21e4029802b0a9a36f2027c225009e3e8c0b18ecb00be0014029800f1f7600a42258fb50c5201440da807d1f7e200c0b08291031e44ec092832d02aa14147e1404f82c63b2c0028053001e3eec315804f01ce3c4c014807d100e46e422588b111ce3ed40c481a7036a11bc3028cb91f7e3ef47e08fc302f319cc108416388b2014a02fc00f1f0d00ae029800f1f761164765802b1f6608b410781a88057014c22c8ecb08963ed4028800f1f7618a402f84f70a96055444e884f101a058c0c0802b04520a440c7812506be3f0c3ba82611f8100ae765805100a6003c0b08fa310f205e48cb830b06ce00540ca872f1f820bdc7b3802b00f906060028f4100ae03b437e84af1f79058e02984591d96112c7da8051001e3eec31484f702aa225c45880051fa23efc245818080bf003c7dd855309d21e1c7e0405380a6003c7dd8ecb01a20012029c00f1f76001407c8fb5238244147e087751f85003e12f8ecb00a602042a4800e80a70014029825f1d9647047e092091ece3ecc18282d70415014e12f8ecb247a3e8c01d845d00a63ed411182e5011a18e402f8fbf05323d048d7828302c5097e12f800484c3005435d425f80a63ed422b8106844b039c7894219912e22c40c0405380a648da035c0110819014e0f384e51efe114479d822504323e8c12f8fc300b2212c8cc83170c6a3b2c0298f41241201ac48f8f66844b471c112425f88a21d22029c4e51efe014c0f381c9109a46e41118ecb05fa48247b3425b97f61f5c60e423f83ea2bd206ed17d01b908ee13b90c0846f1d3441b42358e720c0c620868281a71534069422789d203920d9c1f50365054e3908152842319040cb41ef8d52187c3d641e38c62439a0e6c03b055102ae14e80ab01e6035a0ddc3b104d506ce304905a834f10d432a4189886a08da0c0c4350469055621a8420827310d420f40438946010a099c445008504462a080428217110402141078876010a07cc439008503ce21b804281c3105402140d98892010a068c4470085031e2218042818b194c02140bd8ca2010a02dc05b02a902ce7fc82dc8103184c04040b184fe0052057c5c7026502a60548014813f051c0c0409b825a105a04cc7cb18f5025604b80950fae1f8462540978fae1f8465840958fae02540e087e1172502563f08c1e80cf0aac16c8110808f433449c87ac807b090c122811e807317741b24025808e188400480710c96068401c86030422025401e90d101da019c207802504b61b3405e825f0162248c15f8341181a46340c483830865009603380b30012011c0d080950c96180c076803d21a20914012818307a208fc0634025807a0914310804700ce0254004840f0342192c30180ed21a201c46de84bf05a6025c01280af0132027c0c4917f0b09025e097850280cf002402381a1012a192c30180ed007a434403880d1017e030405b84830902091404d809707a2019c2638432816b035415640678c9601c403391108167002402381a1012a1884325860301da00f48688071027602d401080bf018202cc05b8481048a0904264858507a2019e0cc8067086502d632580950c0603b423d864680db07bc3ae91352132119c361403d812a00f40368020813f06640c4406d8c96180c11d403d812a002402381a1238e1884325860300e20344062828b051e00f406c810b01da008403680c1013e062412283ab0c6501b600483e7016a01b4122403d812a192c30180ed00420384310804701a206848e38095018a0a3c145864b00e20fdc01e80f301f215cc0cc80fd039e0b0c11340f988f612041a240f380e202da070c0090c42011c06881a1238e00e40e680c50566038407991110a4a1292079c0950c96180c07640e18c42011c06881a1238e)))) (q (q (ReplayFast.packedGroup 6 0x21dc5b480fc837306d40568856836b444c20385e1081217ac01a80e4835b04ec18681d083570b9c053416182c207fc0f48ee082a301540a890b8829b032c0984025845600941164139829a04e208bc117027106a68678138834f073409c405180a204e20a2c1450271069619c813882cb059409c41a1855204e2022c0450271067e1498138833b135c09c41998f3204e20cbd20f0271064e3f68138830f08cc09c41858f0604e2030c0610271060e3c6813882df05bc09c403f807e04e2098cdc7027104860e98138821f09d409c40dd832604e2065c5c1027102f62a48138816b153c09c40a98a9a04e2048c59d027102162e1813880f7171409c40718bb204e2036c5d7027101562cf81388097010c057402b8056012a021c055017a04e403682430042062c0c385c300aa037c37487e715e2010c81480b510921c0c0908dc720f21d24048823f20b901b609c818700da1f9c54b406d8272061c37483431091015609c802100aa061c0c18dc680ab04e40c389030272153c2a68187030a037c374805505fe0f6c3f38a4515ea2bcc0878ac50152212202ac1390baa153c2a6818700aa037c010859f0dd2022c114822b00da09b442490cf0f5a07bc1b2853302a6074a036c22b0452186c038803900d901c609c84d30ce60592036c22b04520d9409882f500f623ac359899b0f81015609c806d00aa153401e854f00e204e401086e910921f4c354869702ca00da038c1390042037c2cf86e904da21243e990cf0f5a00dc299821103a501b609c80550a9a00f403883650272008437488490fa60ed403640718272008402a854d01be00f417f808b07f20fec374822d05421ab442487d3220601b603d90cf006e1cdc34b80cb095101a62ea813880ab04e406f806d01160214038805503ba48e43248cc1032e170406e83e480ab04e4038806d010a022c02a80691ede170c5f740558272008406f807104da01b4074818707ae015448181390b860fe40de407180da00841fc807101d604aa038c1390042167c3748070832f0a0409c412b827219142cf81a505e204ea038c139241e430a036c13901be00842cf86e901ca0fec1fc81990c9636f403881a1038e065c0959231098a01b414891110b661fc2095c1390b3e17f409d8679025612120cbc1391b7a066406f80210b3e09b4241847901da1dc40f08069102243420cac2b500f906361ae8af483171f4c01b40df8272061c06f81838b86240a06fc13901be0a020c0c63902e502b6056813881bf04e406f8181030e405c481414b95422a7c51e810f1525037e0a580df030318e43748888829704e437480df06220a0206fc13901be1ba40a5417f830e04e20a5c0690b8604ca06fc1390042167c0c380690b86037c2a684d709a618ec3b68727054a07ea06fc13900d2061c0b781fa80fb037c7614069827200dc0c3817f00d201f401086e90fb2298c471814b023a2a5a034c139030e01a20bec17f027105ee0c2813882ef03a45df41738cd2024c331413982720c920b5c3df0765059e0b5801502ce205a0b5c895041207c20b3c1eb04063b5a0b1c33b03722efa09cc1390631058676a81f31f5d057e1ad871682bb19641ee415b8916123481081611eb10566075831282ab2de4189414d876a0532006c1ff06620034019413382aa19a404983df0cd604cc3e0413f8e9604fa0aac395012619a20a6c5a103bd04663b58118828f093c75c4143a23e04fa09cc257007a04e41904141866a008209cc2130b8e448c13b88c4826718e4271413186f60de41ba822905c608aa095c48102cd017602e8422824b094c75d411789ae048435f40938c1e184432f832515fe045c3ee87e70125045e32f80ae8127061c57d4019859a3db42f58093003210ba08ac29b06d5044e782810720c504063f0811481ff42948da40a18e8a044c34d8f72812717b4200846a80bf078c3e240498092038a02dc65f035500f60c38325007a07e402f81c500b608f40fe80a1047209641ea80ff0416024c0d48819053e05f4128813d025503fe3d0805b047a08c401e81f900be07141d2879b028607f401082c7056e1cc41a6885b04a205340bd85cb099e44bc0e584f323221b540a3818b0eda13b410d872710ce168c2c280ff05bd028601e81f900be07140a181fd004209640a081170db2094409e825509e60284049833d0436067c38c40a1838a082c18a873104fa3e842478f9a807b017c0e2805b028604040c6818302fa09441e581cb0b36051c11e823104160e943cd912b1062209448287f502b6056405082cb05a204943d581a90cfe0d8401e4125841608f40ce8245002a0a7c080c2670471017e0108cc30649016e010805b038a16a40ea832480b70084192805b031a017c19f405b80420c940fe8259075a233c35381f902fa0304675805b04a21b541b184f10e360cf433383f70435035618f85350a59031e3908b6e815f03545908a71026204940808af9039e008401b80c7023a2a948968ae7069e070455e83df015e214409086db054e1b0404888f515a6226c529413194e22c840808b33024a00dc063813115ce0cf40b98279165504c601081cf0202031c08e8aa50b862be41ed84d30d8202a435e8a5315a608740bb82f9157904964908101830e073a06ac17f039d02d606a80b5155d034e0e18ad8818f2cfc3f08af88163) (ReplayFast.packedGroup 6 0x6140ce90e70e320dfc1ba865708ba014c43687570602019c03980ec812f009c03f408f950e0e8452c407f80c2008203bc5ef09920b0c0b28c0080eb08540d6406b81fe203c138405d86ea061a02cc0530351013e43c8385009e3b3c07c8ed2809f041c0f6404d934608d2022c0cb015201c2020c71b0e32249413b8645025a00d606686b8805300a401a903b01a240f201ac10b020e411a019c017006605f48d3813d0a42045a019c017215a155406585150a4204dc097817d006a03b403b817f024200cc00b8117080a0aac025871b0e32013c0664035816e3c72019c1bd045e029a017c79f09e900b615c824d175e2112014ceef1dda03e47784017816a01a4010817f005213a42758403002e00b433482e50c721c5c675802e805b00b40108017080613ac274802902fe01a405a871b064e00be0b6827b00fa0df408a402d82fe008400b836b11220da42008403005201a405a802d0cfe000c0ca402da21211940b280a6805305fc0108069017a02d4060802909d213ac13d9237002e00b408a82b506f620ba016d19d0e3100a601480b50cd200842418c5b05c900a605a80eb004201d40bf8069044e13ac00b811506f60df4417401789d613a40bf804b00520d5c00b854301821a9c0dd4029805a00a4025402d80d205fc20084dd09d202d404886692416199c91b84e70c72067438b867f08f2000c2c28e2b1c7605647134029880605fc27480b500d21c6c273867f000601f43d08e33018a13d2013c04b08ae1c6a00cc02701d9002e0ff809c800b0064014802d005e21d48898c0f08da010400281071faa3cbc0be902501ae03b438681ff02710016014802f181e01047998875000a444c236802d02fa40ac14e80ed03fe002c155826f01be0ac2018c7e1164500be266802d003200a43098103241213a4017905f1eea41bc81282e70e1a01a40bf878b207e02bc02b800d00a23f5410f8368805f00a408184e9241213340168613020e420481582e700d205fc017800502661c5c31c8667043e1e2c824402f801a3dda016c0191df63c04079811300d2008403f8019005233c477d8f0101e6044c016817d01da3af4775870d005e21d46078ed505560924137803105221c5c02540319dc2058434582d4805f01fc00c802919e23bec78080f3022600b40be817f01da48247608613099a13a405e8f0905ce04cc38b86390cce079c01781f501c20404028813d031e3b1c77080f111da3bcc10f80331da900be00c80290c263bec78080f3022601fc678802d02fe13a417381330e2e18e433381e7017a133423680ed019248247608ebd005e05f4775870d012e05a402888af115a04f40c790fb0dca44ec76381e51dc2017407886370392041413e8a68805b01047c0882f181d00a600c80291df63c0407c8f06805300a4068810720d100a683c810b20bd006600c802d009a00d48e38031202a00a40f990348053471c80a807f0132049c3a48f9d011e0c5c02c8847109643d48cc804509ee032c28980bd24ba444443a8f791e6e3fc415780290c0217ac0d1842f058e155a022c0990e92023c8e39015024e3e7402c884d237201ac27582fd1ef10066016804d00fe215c06580190342004c008842f0c2a17ac20384e100890136748861305dd00d60168f070063184c31e8031006a102a018c0550c2632fc87780cb0022103405e8070805b00b404c804d017a159c02680bd10ea3b54303851f1d8e14740478513019633c4327807f22223af48e380311dc224f402c884721ea068c16387751e124794197404d80d613a405c8f088033006488c402d81a2036483a80d1023e13dc05e851d0a3e21d40478f99000a00b48e3804d0c0e081c807831700b2211c42590f52332068c92e8129058e3ddc07785e2823f01ac274908101731d2442f406b885a10ac2f5806a809303b405c801100ee004c8e381750d620c2409389350e32144c02482b506d206fc17f80cd03ee047c5d14117822e10320afc459007602048a681179d86045a0acc48b012d04e6155800b0fdd045e38d8117015504467728efb04963b3a055c17f0c3a06aa04cc099007604e40819225022243dc0da840b0eee02440bf80eb015609a438d8071010a08ec136825a822304c404c804b01d6060c042818082070264081863904c6044402a819721ca0204861815882230154387815f00e1040e04c826302fa00ec0e1813900c203a414c803702062ae458e8a6d17561df441b41038222026401d81c301d20a6409c8103175606cc55a415f81d618ba0a2c3431342091209cc099019604e40568099007605ec0af840d050a17ac0a2415f897e31020a2c6c5028904e609881a681330264076804102be04e42068c0f0bd603940a6842a82bf06e47c080e4827302b404c80ed21c204e4072919d0e2a012a09cc0ad02e2012c04c80ed00823e040988085018243840be817f02be17e42f981810272073457a84d103821f5c65541c18fae311c5c781c1183107360be817f038a00dc5578af1046e298a0e2c7d7006d06060bf805682e3026407680411f0204c404290e102fe07140c0827300ad040608081711909071638b81c50531053e0a784c322210266010817f01ce012c0c1806100ad025e04b809915f5072e3518056838f01543178070838b18fc0b941c380c61fca099c133014d06f618e886281fb)) (q (ReplayFast.packedGroup 6 0x3ac01f80b50152012c01a817f00ba008201fc099004204c404280eb0c5e0fdc044817f009600ee6038056806f123c0184025804a024404c4025816a022c330802501c900b6025802d006e44b40bf86ad037e02b401a834900420574051803b030e0dfc1ba82da80771d642fd86d1029100de01b817f0f9600b401d80ad038a1e5c3c58afb00422bcc4078287158a1d1452289b7104e22e426c403b831607140bf8af8805b012c0bf80490f2a1e2c3cb803b007e1dfc016804d006a007c57a8ad902fa298c0c68123028500b601a801f010a06640168071245241aa016c08500a20d24016809306ad00b601a801f010a0f6c028802d0126184404e9066809300ec0c0803f8092043c01f80dd02f247d438c40498042203c35184e70d5a012401a816f014a1552024c72110b247d4388403b8f2e1dfc3ca8049063a05fc010880f0d46139c143835700a600dc3ce87d7148a2bd456285b9013e2bcc01d84e9013101260bf80490042015c03080350aa901260bf80210efe1e5402b8085006a1f0409080610da2007c04e86ad033e1ce4183906c8077198405a90888067198432b805906ad00a601080b1120602ba011c01d15e90056002829d020e00541258124802b051c00a401f806207d402f809902fe008457a808f003b1f8459a4019842a019c086400f8182008a003c04b000e02640038073000e01840bf80b10076007c1fb800701ca184c3a381e702fe0d5c1b580610cae007423d807509ce0e8c05f80950141001e01d80070032079c00b804b02fe00d4054801f00aa01a40618719064e1c6c429864500ca216413d80790d4611e45d480d500921612003c1e70032007c01d806b002e21d404b800f009e05fc019809d002e00a41b58fc7019614dc2bf8323225a029c15183b5023a4474206800705e61a5c00984d5048100a60df8369005101ae0f38019002e21d401d801f0e32013c3228246809f013c1c5401982fe079c22b80190c7248d200cc1e70096115c91a863b0c7e005c6078013241230dc04e806b00de00ec0b3836906d604545e08be505c20a5c09a801880df079c00b845710e9019601d81e7012e2efc1fc827b018204aa01dc1e7007602cc025803501d605fc1fb805d80ae060c351805c807700ec0f3806480c71a4c3798056807700ec0f3814d002e02a40bf8063042e453443a815f01561afc40a8811061d018e0f38017042e1c6a01dc1e700ca05fc01d845900dd00ee01d81e7009605fc04c83f9061a0da407480b68077079c025838d04f600ec032833b00c6030c04640b785320f5c0ec406f82f603a401d81e70132023400b91e523c2018c43a806f022a0cea03fc0550089019622d8081002e0262024c0b90995007e0258049089a02dc02483f9003a1094325801e803b015409d84650039007e02481e700ca007c07a83f707f202dc062862f1fee01fa062c04907f220ea05cc36901f603dc1708114816f012c05b84830e3502de2268048803f079c13d80c103ce09ec02483f900461094214801e8047015409d85d119b5007e0f38049089a02dc1fd844b00ca10cc34781c703ce09ec01190b705d60bb41fb800904ba1a9c05c801f09960544042817f014d02e60f3817d02fe03b427d80e2816f01240f380b704f602e422782c8817301240f380c103ae0fe42e885fd0c9605dc14c40b78092114c05481088167026404ec0170aa901260f3923703ce01948e38055013203545df80170e92027443a857508f6045c0be817f00920daa04ec1e700ca005c2aa887501ea145a032c0650139003e06785df001e0834472409d889e0ca204bc097192a005410182051dd1025e04b8ecd002a08347e54097812e3bc41008ee2812f07fc511407f80aa04b4219813b0036119440d407b85ce06a4063403182fe01fc01b802100f6203c018407b80f600d404b8555225a05ec3828a4a8137005c01a80850f4203ac041831b00ce054204bc02100f6023c018c03115e10246010808f8fd61a8c1bd8717034a1c6a03fc17f0fae2bc203dc17f013200d40c8407180e204c404881b480e701ec0984067898a13042aa405f8aaa026202ec0270aa9014e18e805d219900e625780b521c100d60be803502fe025c04281930072197432b86610e1e01441b58357033a439c059837500be008402a86a704f6116c022816700a5017e18e8118807302140c9803502fa05fc04b818500fe02a401c812106ca1ab4033892f02c6014c02dc6a30041014e09e86bb01b6023c7ca40398e321b5449280970cfe000c042817b006a05fc0c287bf0042015434f86a70d46085404d83bd0e5206ba01ac17d02fe025c0428193006a1984045871900b6019c0298039031e017a029c07f006a022c02d86610e321af404b815d00a619fc0018085015214e40bf81850f42008406684b700e629cc3f08a6280e701cc3f083c880e7034c57a40678116198404b808503260dc402fc4af0b65016e042805106be016a026c7e1228100d60a080970cfe000c042817b00fe05fc0c981850f4201441b480670da21b5409d82bd006a061c1ba804d0e46470402f80ed00da11f202fc67f00060aac066840e806b019c36886d502760af404b8053010a01440bf836900fe02a433f80030f421efc0a9872700be0ec401a405f810a017c449867080cf05fc042805106d205ec03f80970326) (q (ReplayFast.packedGroup 5 0xfdc001804b006a010c02a846d02fe05ec01280450e360cd4541800901ce030405d81b7089a00c4003818911662034002880f0fd600cc023836b02960dd41bc8b79052a002c0ad848d1d7e3d0c0ff80008017000c088901900163f12002c0050005002638d80030c5e115c0984007800e000c0258021006a0fdc03f803d00120fec01d871a8013000c010807f007a012c01a866100520daa003c00300420fdc0168007208a008400183fb009605fc01a877d0076015c03d904a800f000c025817f006a00840e580270005001602580350301000e010804b013200940be8007000a003438c82770e3619fc01c810d000603b4033807d061a0aaa003c005001a15f43d0879f07221e8c004856f000e05fc053802f004a0104114400d80d20262002c099002202f465f80210c2600ac04c8011002e196409680bd003e13740349209000a00540068d692221001601080110056184c04c80170cb204b426e806909d2482400c840302fe02f400f8539068600dc0248269001e00140769109043e00c4064846119d6008c35e85b70932229c45587fb1072006c009802d2085006e00d80fd1326046c09f401382fa0264010806903c2004c02887a7036229ca006c6130056026400880170cb204b426e80690042054420180bd003e13a42669209002a44440a7838906f6380c72c808319be00346da821f060640da00ac02b006200742db8015004a00ac008817f152e008404c80170cb201a4309812d003200c48848461017a007c076817d01921c5c52d86bd0b4e0ff200ac011013200ac00b865900d2184c0968021003202f400f80d70442087c00a8004803b00ac01080110132005c32c80690c2604b400c817f017a007c57a8aa101ae051400e4049818231b201bc2630442201200ac02d1e52093c80c401381ce0552008c02b0c2602642aa8875186e02048898c0f100a03b40be817f0026004401b871702ea038c0b58015033500de04c817f0056155438780368057184c04c802b0aaa444c065817f00da012401f8132809302642aa80cb02e617d40238132805705fc04c817300d2137415a802b09d20b9c04c80690265005600a80d680570434015403f8d46012a01bc7170c1e00843518062804b00fc024804b009a00dc18e8919004a005c33385f500b6011a012c04b0092021c0ab804d044600dc012804a806f01340bf804b007e008402b817d01d600dc38b86390da20204904831b015a01dc04d4037809a012c0748f3b009200fc016860f0e1e1a4c379809d003e088c820903b006e3d72026c17f0096012401f87190e3619fc00180210d46015c3d080850daa085403380cc8093) (ReplayFast.packedGroup 0 0x21000a00fc02587170006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35574 : (runProg 6 (evenMask 217) (s35574,get4 s35574 0) p35574).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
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
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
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
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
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
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5931 := (m.poolC false [51] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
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
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h60 h64 h72 h76 h80 h88 h98 h103 h104 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s35574 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3339,(R Z7571 u88 88),(R u1 Z3 1)⟩,⟨Z1002,Z4607,Z1002,Z1002⟩,⟨(R u98 Z1755 98),Z5466,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2522,(R Z6452 u88 88),Z2522,Z2522⟩⟩,⟨⟨(R (R Z167 u8 8) u12 12),Z3594,(R Z7809 u104 104),(R (R Z167 u8 8) u12 12)⟩,⟨Z1165,(R (R Z4942 u12 12) u76 76),Z1165,Z1165⟩,⟨(R u98 Z1968 98),Z5736,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2742,Z6636,Z2742,Z2742⟩⟩,⟨⟨Z478,Z3866,Z478,Z478⟩,⟨Z1355,(R (R Z5014 u12 12) u76 76),Z1355,Z1355⟩,⟨Z2205,Z6034,Z2205,Z2205⟩,⟨(R u64 Z2854 64),(R Z6858 u104 104),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u80 Z813 80),Z4206,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1490 93),Z5262,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2325 109),Z6242,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u60 Z3060 60),Z7309,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3427,(R Z7639 u88 88),(R u65 Z29 65)⟩,⟨Z1031,Z4687,Z1031,Z1031⟩,⟨Z1789,Z5522,Z1789,Z1789⟩,⟨(R u113 (R u98 Z2558 98) 113),(R Z6486 u88 88),(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩⟩,⟨⟨Z247,Z3675,Z247,Z247⟩,⟨Z1203,(R (R Z4960 u12 12) u76 76),Z1203,Z1203⟩,⟨Z2035,Z5810,Z2035,Z2035⟩,⟨Z2773,Z6678,Z2773,Z2773⟩⟩,⟨⟨Z528,(R (R Z4063 u12 12) u76 76),Z528,Z528⟩,⟨Z1385,(R (R (R Z5032 u12 12) u76 76) u103 103),Z1385,Z1385⟩,⟨Z2225,Z6080,Z2225,Z2225⟩,⟨(R u113 Z2921 113),(R Z6971 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z906,Z4330,Z906,Z906⟩,⟨(R u29 Z1507 29),Z5322,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2358 109),Z6280,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7392,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3493,Z7701,(R u98 (R u65 Z68 65) 98)⟩,⟨Z1091,(R (R Z4908 u12 12) u76 76),Z1091,Z1091⟩,⟨Z1828,(R Z5565 u103 103),Z1828,Z1828⟩,⟨(R u113 Z2612 113),Z6528,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u72 Z289 72),Z3719,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u93 Z1293 93),(R (R Z4978 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2115 109),Z5931,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2795,Z6759,Z2795,Z2795⟩⟩,⟨⟨(R Z563 u76 76),(R (R (R Z4090 u12 12) u76 76) u103 103),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1409,(R (R Z5053 u12 12) u76 76),Z1409,Z1409⟩,⟨(R u60 Z2250 60),Z6126,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R Z2993 u124 124),(R Z7083 u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z953,Z4427,Z953,Z953⟩,⟨(R u29 Z1554 29),Z5377,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2409 109),Z6374,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3258 u128 128),(R Z7509 u88 88),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3546,Z7776,(R u65 Z116 65)⟩,⟨Z1139,(R (R Z4925 u12 12) u76 76),Z1139,Z1139⟩,⟨Z1871,Z5659,Z1871,Z1871⟩,⟨Z2673,Z6596,Z2673,Z2673⟩⟩,⟨⟨(R u72 Z334 72),Z3793,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1333,(R (R Z4995 u12 12) u76 76),Z1333,Z1333⟩,⟨(R u98 Z2170 98),Z5996,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R Z2836 u103 103),Z6813,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u80 Z711 80),Z4130,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1444,Z5163,Z1444,Z1444⟩,⟨(R u45 Z2300 45),Z6182,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3043,Z7154,Z3043,Z3043⟩⟩,⟨⟨Z985,Z4534,Z985,Z985⟩,⟨(R u93 Z1595 93),Z5414,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2494 49),(R Z6420 u104 104),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u64 (R u60 Z3277 60) 64),(R Z7541 u104 104),(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3355,Z7582,(R u1 Z7 1)⟩,⟨Z1006,(R Z4627 u103 103),Z1006,Z1006⟩,⟨(R u98 (R Z1760 u97 97) 98),Z5479,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u49 Z2527 49),(R (R Z6464 u88 88) u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u72 Z180 72),Z3613,Z7821,(R u72 Z180 72)⟩,⟨Z1186,(R (R Z4947 u12 12) u76 76),Z1186,Z1186⟩,⟨Z1982,Z5745,Z1982,Z1982⟩,⟨Z2754,Z6646,Z2754,Z2754⟩⟩,⟨⟨Z495,Z3879,Z495,Z495⟩,⟨Z1359,(R (R Z5019 u12 12) u76 76),Z1359,Z1359⟩,⟨Z2211,Z6050,Z2211,Z2211⟩,⟨(R u64 Z2858 64),Z6875,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4227,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1494 93),(R Z5286 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2330 45),Z6250,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 (R u60 Z3064 60) 64),Z7314,(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3455,(R (R Z7661 u88 88) u104 104),(R u1 Z36 1)⟩,⟨(R Z1038 u88 88),Z4703,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1801,Z5528,Z1801,Z1801⟩,⟨(R u49 Z2578 49),(R Z6502 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3684,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1212,(R (R Z4965 u12 12) u76 76),Z1212,Z1212⟩,⟨Z2042,(R Z5826 u103 103),Z2042,Z2042⟩,⟨Z2777,Z6683,Z2777,Z2777⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4069 u12 12) u76 76),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1392,(R (R Z5037 u12 12) u76 76),Z1392,Z1392⟩,⟨Z2233,Z6090,Z2233,Z2233⟩,⟨(R u113 Z2934 113),Z6983,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z922,Z4351,Z922,Z922⟩,⟨Z1526,(R Z5332 u103 103),Z1526,Z1526⟩,⟨(R u109 Z2363 109),Z6288,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 Z3171 64),(R Z7493 u104 104),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨Z88,Z3501,(R Z7707 u104 104),Z88⟩,⟨Z1107,(R (R Z4912 u12 12) u76 76),Z1107,Z1107⟩,⟨Z1838,Z5580,Z1838,Z1838⟩,⟨(R u113 Z2616 113),Z6576,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z300,Z3735,Z300,Z300⟩,⟨Z1309,(R (R Z4982 u12 12) u76 76),Z1309,Z1309⟩,⟨(R u109 Z2128 109),Z5958,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2807,Z6793,Z2807,Z2807⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4098 u12 12) u76 76),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1413,Z5069,Z1413,Z1413⟩,⟨Z2269,(R Z6138 u104 104),Z2269,Z2269⟩,⟨(R Z2998 u124 124),Z7088,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z960,Z4463,Z960,Z960⟩,⟨(R u29 Z1565 29),Z5389,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2421 109),Z6380,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3263,Z7515,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3564,Z7782,(R u65 Z126 65)⟩,⟨(R Z1144 u88 88),(R (R (R Z4929 u12 12) u76 76) u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z1917 109),(R Z5683 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2679 u124 124),(R Z6608 u104 104),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3800,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1341,(R (R Z5000 u12 12) u76 76),Z1341,Z1341⟩,⟨(R u98 Z2176 98),Z6004,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z2840,(R Z6823 u88 88),Z2840,Z2840⟩⟩,⟨⟨(R Z747 u16 16),Z4147,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1464 u76 76) u124 124),(R Z5171 u103 103),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u109 Z2313 109),Z6198,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3047 u124 124),Z7204,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z990,Z4547,Z990,Z990⟩,⟨(R Z1627 u16 16),(R Z5423 u103 103),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2505 49),Z6428,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u64 (R u60 Z3283 60) 64),Z7546,(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3375,Z7612,(R u65 Z19 65)⟩,⟨Z1017,(R Z4647 u103 103),Z1017,Z1017⟩,⟨Z1765,(R Z5484 u103 103),Z1765,Z1765⟩,⟨(R u113 Z2550 113),(R Z6470 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3620,Z7835,(R u1 Z195 1)⟩,⟨Z1193,(R (R Z4952 u12 12) u76 76),Z1193,Z1193⟩,⟨Z1996,Z5752,Z1996,Z1996⟩,⟨Z2762,Z6656,Z2762,Z2762⟩⟩,⟨⟨(R Z507 u76 76),Z3884,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1370,(R (R Z5023 u12 12) u76 76),Z1370,Z1370⟩,⟨Z2215,Z6058,Z2215,Z2215⟩,⟨(R (R Z2887 u104 104) u128 128),Z6946,(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4251,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1498 93),Z5306,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2334 45),Z6260,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u60 Z3068 60),(R Z7336 u88 88),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3462,(R Z7668 u88 88),(R u1 Z41 1)⟩,⟨(R u29 Z1044 29),Z4718,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1815 u97 97),Z5545,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u49 Z2588 49),Z6510,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u72 Z276 72),Z3691,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R Z1224 u8 8),(R (R Z4969 u12 12) u76 76),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R Z2054 u8 8),(R Z5837 u103 103),(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z2781,Z6694,Z2781,Z2781⟩⟩,⟨⟨Z555,(R (R Z4075 u12 12) u76 76),Z555,Z555⟩,⟨Z1396,(R (R Z5042 u12 12) u76 76),Z1396,Z1396⟩,⟨Z2238,Z6106,Z2238,Z2238⟩,⟨(R u60 Z2959 60),(R Z7009 u104 104),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z927,Z4375,Z927,Z927⟩,⟨(R u93 Z1531 93),Z5345,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2384 45),(R Z6356 u88 88),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R Z3207 u128 128),Z7498,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3527,Z7716,(R u1 Z92 1)⟩,⟨Z1112,(R (R Z4916 u12 12) u76 76),Z1112,Z1112⟩,⟨Z1852,Z5601,Z1852,Z1852⟩,⟨(R u60 Z2645 60),Z6582,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R Z321 u8 8),Z3756,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1317,(R (R Z4986 u12 12) u76 76),Z1317,Z1317⟩,⟨Z2152,Z5976,Z2152,Z2152⟩,⟨Z2815,(R Z6798 u104 104),Z2815,Z2815⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4103 u12 12) u76 76),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u60 Z1422 60),Z5105,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R Z2290 u76 76),Z6148,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u60 Z3009 60),Z7092,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z969,Z4495,Z969,Z969⟩,⟨(R u93 Z1580 93),(R Z5396 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u64 Z2452 64),Z6394,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨(R u64 Z3268 64),Z7532,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3574,Z7789,(R u65 Z130 65)⟩,⟨Z1149,(R (R Z4933 u12 12) u76 76),Z1149,Z1149⟩,⟨(R Z1945 u34 34),Z5715,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2705,(R Z6616 u104 104),Z2705,Z2705⟩⟩,⟨⟨(R u1 Z408 1),Z3818,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1346,(R (R (R Z5004 u12 12) u76 76) u103 103),Z1346,Z1346⟩,⟨(R u98 Z2180 98),Z6012,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u64 Z2845 64),Z6833,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u80 Z756 80),Z4163,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1477 29),Z5199,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2317 109),Z6212,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3051,Z7241,Z3051,Z3051⟩⟩,⟨⟨Z994,(R Z4558 u103 103),Z994,Z994⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5435 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2510 113),Z6436,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3320,Z7552,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3390,(R Z7634 u88 88),(R u65 Z24 65)⟩,⟨Z1024,Z4667,Z1024,Z1024⟩,⟨Z1782,Z5498,Z1782,Z1782⟩,⟨(R u113 (R u98 Z2554 98) 113),(R Z6478 u88 88),(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3647,Z7846,(R u65 Z227 65)⟩,⟨(R Z1197 u88 88),(R (R Z4956 u12 12) u76 76),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2003,Z5784,Z2003,Z2003⟩,⟨Z2769,Z6664,Z2769,Z2769⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z4054 u12 12) u76 76),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1381,(R (R Z5028 u12 12) u76 76),Z1381,Z1381⟩,⟨Z2221,(R Z6070 u104 104),Z2221,Z2221⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),(R Z6951 u104 104),(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4314,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1502 29),Z5317,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2338 45),Z6270,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u60 Z3072 60),(R Z7372 u104 104),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3467,(R Z7683 u88 88),(R u65 Z64 65)⟩,⟨(R u93 Z1077 93),(R (R Z4904 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1824,(R Z5560 u103 103),Z1824,Z1824⟩,⟨(R u113 Z2602 113),Z6518,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u72 Z285 72),Z3710,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u93 Z1281 93),(R (R Z4973 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2084 45),Z5868,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2785,Z6717,Z2785,Z2785⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4082 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1404,(R (R Z5047 u12 12) u76 76),Z1404,Z1404⟩,⟨Z2242,Z6118,Z2242,Z2242⟩,⟨Z2982,Z7029,Z2982,Z2982⟩⟩,⟨⟨Z933,Z4395,Z933,Z933⟩,⟨(R u93 Z1535 93),Z5371,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2394 45),(R Z6369 u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u64 Z3216 64),(R Z7505 u88 88),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3540,Z7730,(R u1 Z102 1)⟩,⟨Z1120,(R (R Z4921 u12 12) u76 76),Z1120,Z1120⟩,⟨(R u98 Z1859 98),Z5608,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2661,Z6590,Z2661,Z2661⟩⟩,⟨⟨(R u72 Z328 72),Z3763,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1326,(R (R Z4991 u12 12) u76 76),Z1326,Z1326⟩,⟨(R Z2160 u34 34),(R Z5984 u88 88),(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨Z2822,Z6807,Z2822,Z2822⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4115 u12 12) u76 76),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u60 Z1431 60),Z5141,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6158,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3037,(R Z7107 u88 88),Z3037,Z3037⟩⟩,⟨⟨Z980,Z4519,Z980,Z980⟩,⟨(R u93 Z1591 93),Z5404,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2482 u104 104) u128 128),Z6408,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨(R u64 Z3273 64),Z7536,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3585,(R Z7803 u104 104),(R (R Z163 u8 8) u12 12)⟩,⟨Z1155,(R (R Z4938 u12 12) u76 76),Z1155,Z1155⟩,⟨(R u98 Z1956 98),(R Z5728 u103 103),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u113 Z2719 113),(R Z6624 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3830,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1350,(R (R Z5008 u12 12) u76 76),Z1350,Z1350⟩,⟨Z2197,Z6020,Z2197,Z2197⟩,⟨(R u64 Z2849 64),Z6850,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4175,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u93 Z1486 93),(R Z5227 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2321 109),Z6220,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u60 Z3056 60),Z7278,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z998,Z4595,Z998,Z998⟩,⟨(R u98 Z1750 98),Z5458,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u113 Z2515 113),Z6444,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3327,Z7559,Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3351,(R Z7572 u88 88),(R u1 Z4 1)⟩,⟨Z1003,Z4615,Z1003,Z1003⟩,⟨(R u98 Z1756 98),Z5469,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u49 Z2523 49),(R Z6458 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u72 Z173 72),Z3595,(R Z7810 u104 104),(R u72 Z173 72)⟩,⟨Z1167,(R (R (R Z4944 u12 12) u76 76) u103 103),Z1167,Z1167⟩,⟨(R u98 Z1969 98),Z5741,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2746,Z6638,Z2746,Z2746⟩⟩,⟨⟨(R Z480 u12 12),Z3868,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1356,(R (R Z5015 u12 12) u76 76),Z1356,Z1356⟩,⟨Z2206,Z6036,Z2206,Z2206⟩,⟨(R u64 Z2855 64),Z6863,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4211,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u93 Z1491 93),Z5263,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2326 109),Z6244,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u60 Z3061 60),Z7311,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3451,(R Z7641 u88 88),(R u65 Z31 65)⟩,⟨Z1035,Z4694,Z1035,Z1035⟩,⟨Z1791,(R Z5524 u103 103),Z1791,Z1791⟩,⟨Z2575,(R Z6488 u88 88),Z2575,Z2575⟩⟩,⟨⟨Z256,Z3680,Z256,Z256⟩,⟨Z1205,(R (R Z4961 u12 12) u76 76),Z1205,Z1205⟩,⟨Z2036,(R Z5817 u103 103),Z2036,Z2036⟩,⟨Z2774,Z6680,Z2774,Z2774⟩⟩,⟨⟨Z531,(R (R Z4065 u12 12) u76 76),Z531,Z531⟩,⟨Z1388,(R (R (R Z5034 u12 12) u76 76) u103 103),Z1388,Z1388⟩,⟨Z2229,Z6082,Z2229,Z2229⟩,⟨(R u113 Z2927 113),(R Z6973 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z907,Z4334,Z907,Z907⟩,⟨(R u29 Z1508 29),Z5323,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2360 109),Z6282,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7489 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3495,Z7702,(R u65 Z69 65)⟩,⟨Z1095,(R (R Z4909 u12 12) u76 76),Z1095,Z1095⟩,⟨Z1835,Z5568,Z1835,Z1835⟩,⟨(R u113 Z2613 113),(R Z6570 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z291,Z3722,Z291,Z291⟩,⟨(R u93 Z1299 93),(R (R Z4979 u12 12) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2116 109),Z5935,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2797,Z6766,Z2797,Z2797⟩⟩,⟨⟨Z564,(R (R (R Z4091 u12 12) u76 76) u103 103),Z564,Z564⟩,⟨Z1410,(R (R Z5056 u12 12) u76 76),Z1410,Z1410⟩,⟨(R u60 Z2254 60),Z6128,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R Z2994 u124 124),Z7084,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z957,Z4435,Z957,Z957⟩,⟨(R u29 Z1555 29),Z5378,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2411 109),Z6377,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3259 u128 128),(R Z7510 u88 88),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3547,Z7777,(R u65 Z117 65)⟩,⟨Z1140,(R (R Z4926 u12 12) u76 76),Z1140,Z1140⟩,⟨(R u45 Z1873 45),(R Z5664 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2675 u124 124),(R Z6602 u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z352 u103 103),Z3794,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1335,(R (R Z4996 u12 12) u76 76),Z1335,Z1335⟩,⟨(R u98 Z2171 98),(R Z5998 u104 104),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R Z2837 u103 103),(R Z6818 u88 88),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z715,Z4131,Z715,Z715⟩,⟨Z1450,Z5164,Z1450,Z1450⟩,⟨(R u45 Z2302 45),Z6184,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3044,Z7165,Z3044,Z3044⟩⟩,⟨⟨Z986,Z4535,Z986,Z986⟩,⟨Z1606,Z5417,Z1606,Z1606⟩,⟨(R u49 Z2495 49),Z6422,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u64 Z3280 64),(R Z7542 u104 104),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3357,Z7583,(R u1 Z8 1)⟩,⟨Z1007,(R Z4633 u103 103),Z1007,Z1007⟩,⟨(R u98 (R Z1761 u97 97) 98),(R Z5481 u103 103),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u49 Z2529 49),(R Z6466 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u72 Z186 72),Z3614,Z7825,(R u72 Z186 72)⟩,⟨Z1187,(R (R Z4948 u12 12) u76 76),Z1187,Z1187⟩,⟨Z1983,Z5746,Z1983,Z1983⟩,⟨Z2755,Z6647,Z2755,Z2755⟩⟩,⟨⟨Z502,Z3880,Z502,Z502⟩,⟨Z1360,(R (R Z5020 u12 12) u76 76),Z1360,Z1360⟩,⟨Z2212,Z6052,Z2212,Z2212⟩,⟨Z2859,Z6876,Z2859,Z2859⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4235,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1495 93),Z5294,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2331 45),Z6251,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 (R u60 Z3065 60) 64),(R Z7320 u88 88),(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3456,(R (R Z7662 u88 88) u104 104),(R u1 Z37 1)⟩,⟨(R Z1040 u88 88),Z4706,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R Z1812 u97 97) u103 103),Z5531,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u49 Z2579 49),(R Z6504 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3688,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1214,(R (R Z4966 u12 12) u76 76),Z1214,Z1214⟩,⟨Z2044,(R Z5827 u103 103),Z2044,Z2044⟩,⟨Z2778,Z6684,Z2778,Z2778⟩⟩,⟨⟨Z550,(R (R Z4070 u12 12) u76 76),Z550,Z550⟩,⟨Z1393,(R (R Z5038 u12 12) u76 76),Z1393,Z1393⟩,⟨Z2235,Z6092,Z2235,Z2235⟩,⟨Z2942,(R Z6984 u104 104),Z2942,Z2942⟩⟩,⟨⟨Z924,Z4354,Z924,Z924⟩,⟨(R u93 Z1527 93),Z5334,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2364 109),Z6350,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3183,Z7494,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3503,(R Z7710 u104 104),(R u1 Z89 1)⟩,⟨Z1108,(R (R (R Z4913 u12 12) u76 76) u103 103),Z1108,Z1108⟩,⟨(R u98 Z1846 98),Z5586,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 Z2617 113),Z6578,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z314,Z3737,Z314,Z314⟩,⟨Z1310,(R (R (R Z4983 u12 12) u76 76) u103 103),Z1310,Z1310⟩,⟨(R Z2133 u97 97),Z5962,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2810,(R Z6794 u88 88),Z2810,Z2810⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4099 u12 12) u76 76),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1414,Z5083,Z1414,Z1414⟩,⟨Z2270,(R Z6140 u104 104),Z2270,Z2270⟩,⟨Z2999,Z7089,Z2999,Z2999⟩⟩,⟨⟨Z962,Z4467,Z962,Z962⟩,⟨(R u29 Z1567 29),(R Z5391 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2424 109),Z6382,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u64 (R u60 Z3265 60) 64),Z7516,(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3566,Z7784,(R u65 Z127 65)⟩,⟨(R Z1145 u88 88),(R (R Z4930 u12 12) u76 76),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R Z1920 u97 97) u103 103),Z5701,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R Z2680 u124 124),(R Z6610 u104 104),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3809,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1342,(R (R Z5001 u12 12) u76 76),Z1342,Z1342⟩,⟨(R u98 Z2177 98),Z6006,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z2841,(R Z6824 u88 88),Z2841,Z2841⟩⟩,⟨⟨(R Z748 u16 16),Z4149,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1465 u76 76) u124 124),Z5186,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u109 Z2314 109),Z6200,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3048 u124 124),Z7206,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z991,Z4550,Z991,Z991⟩,⟨(R u80 Z1638 80),Z5426,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2506 113),Z6430,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3317,Z7547,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3382,Z7614,(R u65 Z20 65)⟩,⟨Z1018,Z4651,Z1018,Z1018⟩,⟨Z1770,(R Z5487 u103 103),Z1770,Z1770⟩,⟨(R u113 (R u98 Z2551 98) 113),(R Z6472 u88 88),(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3642,Z7838,(R u1 Z201 1)⟩,⟨Z1194,(R (R Z4953 u12 12) u76 76),Z1194,Z1194⟩,⟨Z1998,Z5754,Z1998,Z1998⟩,⟨Z2763,Z6658,Z2763,Z2763⟩⟩,⟨⟨(R Z508 u76 76),Z3885,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1374,(R (R Z5024 u12 12) u76 76),Z1374,Z1374⟩,⟨Z2217,Z6060,Z2217,Z2217⟩,⟨(R (R Z2888 u88 88) u128 128),(R Z6947 u88 88),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4254,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1499 93),Z5312,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2335 45),(R Z6262 u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u64 (R u60 Z3069 60) 64),(R Z7341 u88 88),(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3463,(R Z7669 u88 88),(R u1 Z43 1)⟩,⟨(R u29 Z1056 29),Z4719,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R (R Z1817 u97 97) u103 103),Z5547,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u49 Z2589 49),Z6512,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u72 Z277 72),Z3696,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R Z1226 u8 8),(R (R Z4970 u12 12) u76 76),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R Z2055 u8 8),Z5839,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2782,Z6696,Z2782,Z2782⟩⟩,⟨⟨Z556,(R (R Z4078 u12 12) u76 76),Z556,Z556⟩,⟨Z1400,(R (R Z5043 u12 12) u76 76),Z1400,Z1400⟩,⟨Z2239,Z6108,Z2239,Z2239⟩,⟨(R u60 Z2962 60),(R Z7011 u104 104),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z930,Z4379,Z930,Z930⟩,⟨(R u93 Z1532 93),Z5347,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2385 45),Z6358,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3208 u128 128),(R Z7501 u88 88),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3528,Z7720,(R u1 Z99 1)⟩,⟨Z1114,(R (R Z4917 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1853,Z5602,Z1853,Z1853⟩,⟨(R u60 Z2648 60),Z6584,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z322 u8 8),Z3758,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1321,(R (R Z4987 u12 12) u76 76),Z1321,Z1321⟩,⟨Z2155,Z5978,Z2155,Z2155⟩,⟨Z2817,Z6800,Z2817,Z2817⟩⟩,⟨⟨Z671,(R (R Z4106 u12 12) u76 76),Z671,Z671⟩,⟨Z1424,(R Z5107 u103 103),Z1424,Z1424⟩,⟨(R (R Z2291 u76 76) u124 124),Z6150,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3015,Z7093,Z3015,Z3015⟩⟩,⟨⟨Z970,Z4499,Z970,Z970⟩,⟨(R u93 Z1581 93),Z5398,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2457 u16 16),(R Z6402 u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u64 (R u60 Z3269 60) 64),Z7533,(R u64 (R u60 Z3269 60) 64),(R u64 (R u60 Z3269 60) 64)⟩⟩⟩,⟨⟨⟨Z139,Z3575,(R Z7797 u104 104),Z139⟩,⟨Z1151,(R (R Z4935 u12 12) u76 76),Z1151,Z1151⟩,⟨(R Z1946 u34 34),Z5716,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u113 Z2708 113),(R Z6618 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3821,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1347,(R (R Z5005 u12 12) u76 76),Z1347,Z1347⟩,⟨(R u98 Z2182 98),Z6014,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z2846,Z6834,Z2846,Z2846⟩⟩,⟨⟨(R u80 Z758 80),Z4167,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1483 29),Z5213,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2318 109),Z6214,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u64 (R u60 Z3053 60) 64),Z7245,(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨Z995,Z4565,Z995,Z995⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5438,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2511 113),Z6438,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3321,Z7553,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3413,(R (R Z7635 u88 88) u104 104),(R u65 Z25 65)⟩,⟨Z1025,Z4671,Z1025,Z1025⟩,⟨Z1783,Z5502,Z1783,Z1783⟩,⟨(R u113 Z2555 113),(R Z6480 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3649,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1198 u88 88),(R (R Z4957 u12 12) u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2031,Z5785,Z2031,Z2031⟩,⟨Z2770,Z6666,Z2770,Z2770⟩⟩,⟨⟨Z512,(R (R Z4055 u12 12) u76 76),Z512,Z512⟩,⟨Z1382,(R (R (R Z5029 u12 12) u76 76) u103 103),Z1382,Z1382⟩,⟨Z2222,(R Z6072 u104 104),Z2222,Z2222⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),Z6952,(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z883,Z4318,Z883,Z883⟩,⟨(R u29 Z1503 29),Z5318,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2339 45),Z6272,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7374 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3488,(R Z7697 u104 104),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u93 Z1082 93),(R (R Z4905 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1825,(R Z5561 u103 103),Z1825,Z1825⟩,⟨(R u113 Z2603 113),Z6520,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u72 Z286 72),Z3715,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1286 93),(R (R Z4974 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2095 45),Z5871,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2786,(R Z6719 u88 88),Z2786,Z2786⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4083 u12 12) u76 76),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1406,(R (R Z5049 u12 12) u76 76),Z1406,Z1406⟩,⟨Z2243,Z6120,Z2243,Z2243⟩,⟨Z2989,Z7039,Z2989,Z2989⟩⟩,⟨⟨Z934,Z4403,Z934,Z934⟩,⟨(R u93 Z1536 93),Z5372,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2395 45),(R Z6370 u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3237,(R Z7506 u88 88),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3542,(R Z7769 u104 104),(R u1 Z103 1)⟩,⟨Z1127,(R (R Z4922 u12 12) u76 76),Z1127,Z1127⟩,⟨(R u98 Z1860 98),Z5638,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2664,Z6592,Z2664,Z2664⟩⟩,⟨⟨(R u72 Z329 72),Z3765,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1327,(R (R Z4992 u12 12) u76 76),Z1327,Z1327⟩,⟨(R Z2162 u34 34),Z5986,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z2828,Z6809,Z2828,Z2828⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4118 u12 12) u76 76),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1434 u12 12),Z5142,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u45 Z2297 45),Z6162,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3038,(R Z7111 u88 88),Z3038,Z3038⟩⟩,⟨⟨Z981,(R Z4523 u103 103),Z981,Z981⟩,⟨(R u93 Z1592 93),Z5408,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2490 49),Z6414,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u64 Z3274 64),Z7537,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3586,(R Z7804 u104 104),(R Z164 u8 8)⟩,⟨Z1156,(R (R Z4939 u12 12) u76 76),Z1156,Z1156⟩,⟨(R u98 Z1957 98),(R Z5731 u103 103),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u113 Z2720 113),Z6630,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3854,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1351,(R (R Z5010 u12 12) u76 76),Z1351,Z1351⟩,⟨Z2198,Z6022,Z2198,Z2198⟩,⟨Z2850,Z6851,Z2850,Z2850⟩⟩,⟨⟨(R u80 Z806 80),Z4183,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1487 93),Z5236,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2322 109),Z6224,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 (R u60 Z3057 60) 64),Z7285,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨Z999,Z4599,Z999,Z999⟩,⟨(R u98 Z1751 98),Z5460,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u113 Z2517 113),(R Z6449 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3333,Z7562,Z3333,Z3333⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3352,(R Z7576 u88 88),(R u1 Z5 1)⟩,⟨Z1004,Z4619,Z1004,Z1004⟩,⟨(R u98 Z1757 98),Z5476,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u49 Z2524 49),(R Z6460 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u72 Z174 72),Z3596,(R Z7813 u104 104),(R u72 Z174 72)⟩,⟨Z1172,(R (R Z4945 u12 12) u76 76),Z1172,Z1172⟩,⟨(R Z1974 u104 104),Z5742,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2750,Z6640,Z2750,Z2750⟩⟩,⟨⟨(R Z483 u12 12),Z3874,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1357,(R (R Z5016 u12 12) u76 76),Z1357,Z1357⟩,⟨Z2209,Z6038,Z2209,Z2209⟩,⟨Z2856,Z6864,Z2856,Z2856⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4219,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u93 Z1492 93),(R Z5269 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2328 109),(R Z6246 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u60 Z3062 60),(R Z7312 u104 104),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3452,(R Z7655 u88 88),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z1036 u88 88),Z4695,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1799,Z5526,Z1799,Z1799⟩,⟨(R u49 Z2576 49),Z6498,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z265,Z3682,Z265,Z265⟩,⟨Z1206,(R (R Z4962 u12 12) u76 76),Z1206,Z1206⟩,⟨Z2038,(R Z5819 u103 103),Z2038,Z2038⟩,⟨Z2775,Z6681,Z2775,Z2775⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4066 u12 12) u76 76),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1390,(R (R (R Z5035 u12 12) u76 76) u103 103),Z1390,Z1390⟩,⟨Z2230,Z6086,Z2230,Z2230⟩,⟨(R u113 Z2928 113),(R (R Z6974 u88 88) u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z908,(R Z4338 u103 103),Z908,Z908⟩,⟨(R u29 Z1509 29),Z5328,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2361 109),Z6284,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7490,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3498,(R Z7705 u104 104),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1096,(R (R Z4910 u12 12) u76 76),Z1096,Z1096⟩,⟨Z1836,Z5575,Z1836,Z1836⟩,⟨(R u113 Z2614 113),(R Z6572 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z293,Z3724,Z293,Z293⟩,⟨Z1304,(R (R Z4980 u12 12) u76 76),Z1304,Z1304⟩,⟨(R u109 Z2121 109),Z5943,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2803,Z6770,Z2803,Z2803⟩⟩,⟨⟨Z618,(R (R Z4094 u12 12) u76 76),Z618,Z618⟩,⟨Z1411,Z5057,Z1411,Z1411⟩,⟨(R u60 Z2256 60),Z6134,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R Z2995 u124 124),Z7086,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z958,(R Z4439 u103 103),Z958,Z958⟩,⟨(R u29 Z1556 29),Z5381,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2412 109),Z6378,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R Z3260 u128 128),Z7513,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3550,Z7778,(R u65 Z118 65)⟩,⟨(R Z1142 u88 88),(R (R Z4927 u12 12) u76 76),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z1905 109),Z5668,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2676 u124 124),(R Z6604 u104 104),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u72 Z380 72),Z3795,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1336,(R (R Z4997 u12 12) u76 76),Z1336,Z1336⟩,⟨(R u98 Z2173 98),(R Z6000 u104 104),(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨(R Z2838 u103 103),(R Z6820 u88 88),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z722,Z4135,Z722,Z722⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5167 u103 103),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2307 45),(R Z6186 u88 88),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3045,Z7202,Z3045,Z3045⟩⟩,⟨⟨Z988,Z4538,Z988,Z988⟩,⟨(R u64 Z1621 64),Z5418,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u49 Z2497 49),Z6424,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u64 (R u60 Z3281 60) 64),(R Z7543 u104 104),(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3359,Z7599,(R u1 Z9 1)⟩,⟨Z1008,(R Z4635 u103 103),Z1008,Z1008⟩,⟨(R u98 (R Z1762 u97 97) 98),(R Z5482 u103 103),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u49 Z2531 49),(R Z6467 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z191 u76 76),Z3615,Z7830,(R Z191 u76 76)⟩,⟨Z1191,(R (R Z4950 u12 12) u76 76),Z1191,Z1191⟩,⟨Z1984,Z5748,Z1984,Z1984⟩,⟨Z2757,Z6648,Z2757,Z2757⟩⟩,⟨⟨Z505,Z3881,Z505,Z505⟩,⟨Z1368,(R (R (R Z5021 u12 12) u76 76) u103 103),Z1368,Z1368⟩,⟨Z2213,(R Z6054 u88 88),Z2213,Z2213⟩,⟨(R u64 Z2860 64),Z6887,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4239,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1496 93),Z5301,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2332 45),Z6252,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u60 Z3066 60),Z7323,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3458,(R (R Z7663 u88 88) u104 104),(R u1 Z38 1)⟩,⟨(R Z1041 u88 88),Z4707,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R Z1813 u97 97) u103 103),Z5536,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u49 Z2586 49),Z6506,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z273 u8 8),Z3689,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1216,(R (R Z4967 u12 12) u76 76),Z1216,Z1216⟩,⟨(R Z2052 u8 8),(R Z5831 u103 103),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2779,Z6690,Z2779,Z2779⟩⟩,⟨⟨Z551,(R (R Z4071 u12 12) u76 76),Z551,Z551⟩,⟨Z1394,(R (R Z5040 u12 12) u76 76),Z1394,Z1394⟩,⟨Z2236,Z6094,Z2236,Z2236⟩,⟨Z2946,Z6987,Z2946,Z2946⟩⟩,⟨⟨Z925,Z4355,Z925,Z925⟩,⟨(R u93 Z1528 93),Z5336,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2365 109),Z6352,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3205 u128 128),Z7495,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3505,Z7712,(R u1 Z90 1)⟩,⟨Z1109,(R (R Z4914 u12 12) u76 76),Z1109,Z1109⟩,⟨(R u98 Z1847 98),Z5594,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2626,Z6579,Z2626,Z2626⟩⟩,⟨⟨Z315,Z3739,Z315,Z315⟩,⟨Z1315,(R (R Z4984 u12 12) u76 76),Z1315,Z1315⟩,⟨Z2136,Z5966,Z2136,Z2136⟩,⟨Z2811,Z6795,Z2811,Z2811⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4101 u12 12) u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u60 Z1417 60),Z5092,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2273,Z6142,Z2273,Z2273⟩,⟨(R u60 Z3005 60),Z7090,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z967,Z4471,Z967,Z967⟩,⟨(R u29 Z1568 29),(R Z5393 u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2435,Z6386,Z2435,Z2435⟩,⟨(R u64 Z3266 64),Z7517,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3570,Z7785,(R u65 Z128 65)⟩,⟨(R Z1147 u88 88),(R (R Z4931 u12 12) u76 76),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1924,(R Z5709 u103 103),Z1924,Z1924⟩,⟨Z2681,(R Z6612 u104 104),Z2681,Z2681⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z3811,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1344,(R (R Z5002 u12 12) u76 76),Z1344,Z1344⟩,⟨Z2178,Z6008,Z2178,Z2178⟩,⟨Z2843,Z6830,Z2843,Z2843⟩⟩,⟨⟨Z750,Z4155,Z750,Z750⟩,⟨(R u29 Z1473 29),Z5194,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2315 109),(R Z6202 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3049 u124 124),(R Z7207 u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z992,Z4551,Z992,Z992⟩,⟨(R u80 Z1644 80),Z5432,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2507 113),Z6432,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3318,Z7548,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3384,Z7618,(R u65 Z21 65)⟩,⟨Z1019,Z4655,Z1019,Z1019⟩,⟨Z1771,Z5489,Z1771,Z1771⟩,⟨(R u113 Z2552 113),(R Z6474 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3644,Z7840,(R u65 Z221 65)⟩,⟨(R Z1195 u88 88),(R (R Z4954 u12 12) u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1999,(R Z5762 u103 103),Z1999,Z1999⟩,⟨Z2764,Z6660,Z2764,Z2764⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4050 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1377,(R (R Z5025 u12 12) u76 76),Z1377,Z1377⟩,⟨Z2219,Z6066,Z2219,Z2219⟩,⟨(R (R Z2889 u88 88) u104 104),Z6948,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4258,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1500,Z5313,Z1500,Z1500⟩,⟨(R u45 Z2336 45),(R Z6264 u104 104),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u64 (R u60 Z3070 60) 64),Z7350,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3464,(R Z7673 u88 88),(R u65 Z62 65)⟩,⟨(R u93 Z1070 93),Z4730,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1818,Z5550,Z1818,Z1818⟩,⟨(R u49 Z2590 49),Z6514,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z282,Z3707,Z282,Z282⟩,⟨(R Z1227 u8 8),(R (R (R Z4971 u12 12) u76 76) u103 103),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R Z2056 u8 8),Z5862,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2783,Z6702,Z2783,Z2783⟩⟩,⟨⟨Z557,(R (R Z4079 u12 12) u76 76),Z557,Z557⟩,⟨Z1401,(R (R Z5045 u12 12) u76 76),Z1401,Z1401⟩,⟨Z2240,Z6114,Z2240,Z2240⟩,⟨Z2978,Z7017,Z2978,Z2978⟩⟩,⟨⟨Z931,Z4382,Z931,Z931⟩,⟨(R u93 Z1533 93),Z5350,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2386 45),Z6366,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3209,(R Z7503 u88 88),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3531,Z7721,(R u1 Z100 1)⟩,⟨Z1116,(R (R Z4919 u12 12) u76 76),Z1116,Z1116⟩,⟨Z1854,Z5604,Z1854,Z1854⟩,⟨Z2651,Z6586,Z2651,Z2651⟩⟩,⟨⟨(R Z323 u8 8),Z3759,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1322,(R (R Z4989 u12 12) u76 76),Z1322,Z1322⟩,⟨(R Z2157 u34 34),Z5980,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z2818,Z6801,Z2818,Z2818⟩⟩,⟨⟨Z688,(R (R Z4107 u12 12) u76 76),Z688,Z688⟩,⟨(R u60 Z1426 60),Z5110,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R (R Z2292 u76 76) u124 124),Z6154,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3018,Z7096,Z3018,Z3018⟩⟩,⟨⟨Z971,Z4507,Z971,Z971⟩,⟨(R u93 Z1583 93),Z5399,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u80 Z2468 80),(R Z6404 u88 88),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R u64 (R u60 Z3270 60) 64),Z7534,(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩⟩,⟨⟨⟨Z141,Z3578,(R Z7798 u104 104),Z141⟩,⟨Z1153,(R (R Z4936 u12 12) u76 76),Z1153,Z1153⟩,⟨Z1948,Z5719,Z1948,Z1948⟩,⟨(R u113 Z2713 113),(R Z6620 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3823,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1348,(R (R Z5006 u12 12) u76 76),Z1348,Z1348⟩,⟨Z2185,Z6016,Z2185,Z2185⟩,⟨Z2847,(R Z6848 u104 104),Z2847,Z2847⟩⟩,⟨⟨Z767,Z4170,Z767,Z767⟩,⟨(R u93 Z1484 93),Z5225,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2319 109),Z6216,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u60 Z3054 60),Z7260,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z996,Z4575,Z996,Z996⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5442,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2512 113),Z6440,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3323,Z7554,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3417,(R Z7637 u88 88),(R u65 Z26 65)⟩,⟨Z1029,Z4675,Z1029,Z1029⟩,⟨Z1787,Z5505,Z1787,Z1787⟩,⟨(R u113 (R u98 Z2556 98) 113),(R Z6482 u88 88),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3651,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1199 u88 88),(R (R (R Z4958 u12 12) u76 76) u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2032,(R Z5792 u103 103),Z2032,Z2032⟩,⟨Z2771,Z6668,Z2771,Z2771⟩⟩,⟨⟨Z524,(R (R Z4058 u12 12) u76 76),Z524,Z524⟩,⟨Z1383,(R (R (R Z5030 u12 12) u76 76) u103 103),Z1383,Z1383⟩,⟨Z2223,Z6074,Z2223,Z2223⟩,⟨Z2893,Z6953,Z2893,Z2893⟩⟩,⟨⟨Z894,Z4319,Z894,Z894⟩,⟨(R u29 Z1505 29),(R Z5319 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2356 109),Z6274,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7383,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3489,Z7699,(R u65 Z66 65)⟩,⟨(R u93 Z1083 93),(R (R Z4906 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1826,(R Z5562 u103 103),Z1826,Z1826⟩,⟨(R u113 Z2604 113),Z6524,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u72 Z287 72),Z3716,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u93 Z1287 93),(R (R Z4975 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2096 45),Z5875,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2787,Z6726,Z2787,Z2787⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4086 u12 12) u76 76),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1407,(R (R Z5050 u12 12) u76 76),Z1407,Z1407⟩,⟨(R u60 Z2245 60),(R Z6122 u88 88),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z2990,Z7054,Z2990,Z2990⟩⟩,⟨⟨Z936,Z4407,Z936,Z936⟩,⟨Z1552,(R Z5374 u103 103),Z1552,Z1552⟩,⟨(R u45 Z2397 45),(R Z6371 u104 104),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3254,(R Z7507 u88 88),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3543,(R Z7770 u104 104),(R u1 Z104 1)⟩,⟨Z1128,(R (R Z4923 u12 12) u76 76),Z1128,Z1128⟩,⟨Z1864,Z5646,Z1864,Z1864⟩,⟨Z2666,Z6594,Z2666,Z2666⟩⟩,⟨⟨(R u72 Z331 72),Z3767,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1329,(R (R Z4993 u12 12) u76 76),Z1329,Z1329⟩,⟨(R u98 Z2164 98),Z5988,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z2831,(R Z6810 u104 104),Z2831,Z2831⟩⟩,⟨⟨Z696,(R (R Z4119 u12 12) u76 76),Z696,Z696⟩,⟨Z1440,Z5144,Z1440,Z1440⟩,⟨(R u45 Z2298 45),Z6164,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3041,Z7119,Z3041,Z3041⟩⟩,⟨⟨Z983,Z4527,Z983,Z983⟩,⟨(R u93 Z1593 93),Z5410,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2491 49),Z6416,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u64 (R u60 Z3275 60) 64),(R Z7539 u104 104),(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3589,(R Z7806 u104 104),(R Z165 u12 12)⟩,⟨Z1158,(R (R Z4940 u12 12) u76 76),Z1158,Z1158⟩,⟨Z1960,Z5732,Z1960,Z1960⟩,⟨Z2731,Z6632,Z2731,Z2731⟩⟩,⟨⟨Z455,Z3857,Z455,Z455⟩,⟨Z1353,(R (R Z5011 u12 12) u76 76),Z1353,Z1353⟩,⟨Z2199,Z6024,Z2199,Z2199⟩,⟨Z2852,(R Z6856 u104 104),Z2852,Z2852⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4187,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u93 Z1488 93),Z5243,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2323 109),Z6228,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 (R u60 Z3058 60) 64),Z7307,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨Z1000,Z4602,Z1000,Z1000⟩,⟨(R u98 Z1753 98),Z5464,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u113 Z2519 113),(R Z6450 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3335,(R Z7567 u88 88),Z3335,Z3335⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3353,(R Z7580 u104 104),(R u1 Z6 1)⟩,⟨Z1005,(R Z4623 u103 103),Z1005,Z1005⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5477,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u49 Z2526 49),(R (R Z6462 u88 88) u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u72 Z179 72),Z3601,Z7820,(R u72 Z179 72)⟩,⟨Z1174,(R (R Z4946 u12 12) u76 76),Z1174,Z1174⟩,⟨Z1978,Z5743,Z1978,Z1978⟩,⟨Z2751,Z6644,Z2751,Z2751⟩⟩,⟨⟨Z491,Z3875,Z491,Z491⟩,⟨Z1358,(R (R Z5017 u12 12) u76 76),Z1358,Z1358⟩,⟨Z2210,Z6046,Z2210,Z2210⟩,⟨(R u64 Z2857 64),Z6869,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z4223 u103 103),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u93 Z1493 93),Z5283,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2329,(R Z6248 u88 88),Z2329,Z2329⟩,⟨(R u64 (R u60 Z3063 60) 64),Z7313,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩⟩,⟨⟨⟨Z35,Z3454,(R (R Z7660 u88 88) u104 104),Z35⟩,⟨(R Z1037 u88 88),Z4702,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1800,Z5527,Z1800,Z1800⟩,⟨(R u49 Z2577 49),Z6500,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z267,Z3683,Z267,Z267⟩,⟨Z1210,(R (R Z4964 u12 12) u76 76),Z1210,Z1210⟩,⟨Z2041,(R Z5824 u103 103),Z2041,Z2041⟩,⟨Z2776,Z6682,Z2776,Z2776⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4067 u12 12) u76 76),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1391,(R (R Z5036 u12 12) u76 76),Z1391,Z1391⟩,⟨Z2232,Z6088,Z2232,Z2232⟩,⟨(R u113 Z2933 113),(R Z6975 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z920,Z4350,Z920,Z920⟩,⟨(R u29 Z1510 29),Z5330,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2362 109),Z6286,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u64 Z3169 64),Z7492,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3500,(R Z7706 u104 104),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1101,(R (R Z4911 u12 12) u76 76),Z1101,Z1101⟩,⟨Z1837,Z5576,Z1837,Z1837⟩,⟨(R u113 Z2615 113),Z6574,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z298,Z3733,Z298,Z298⟩,⟨Z1307,(R (R Z4981 u12 12) u76 76),Z1307,Z1307⟩,⟨(R u109 Z2122 109),Z5954,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2805,Z6774,Z2805,Z2805⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4095 u12 12) u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1412,Z5068,Z1412,Z1412⟩,⟨(R u60 Z2259 60),Z6136,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R Z2996 u124 124),(R Z7087 u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z959,Z4455,Z959,Z959⟩,⟨(R u29 Z1564 29),Z5386,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2420 109),Z6379,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3261 u128 128),(R Z7514 u104 104),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3563,Z7779,(R u65 Z125 65)⟩,⟨(R Z1143 u88 88),(R (R Z4928 u12 12) u76 76),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z1906 109),Z5671,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2678 u124 124),(R Z6606 u104 104),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3799,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1337,(R (R Z4998 u12 12) u76 76),Z1337,Z1337⟩,⟨Z2175,Z6002,Z2175,Z2175⟩,⟨(R Z2839 u103 103),(R (R Z6821 u88 88) u104 104),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z724,Z4143,Z724,Z724⟩,⟨(R (R Z1463 u76 76) u124 124),(R Z5168 u103 103),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u45 Z2312 45),(R Z6188 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3046 u124 124),(R Z7203 u88 88),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z989,Z4539,Z989,Z989⟩,⟨(R u64 Z1624 64),Z5422,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2498 49),Z6426,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R u64 (R u60 Z3282 60) 64),(R Z7544 u104 104),(R u64 (R u60 Z3282 60) 64),(R u64 (R u60 Z3282 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3373,(R Z7607 u104 104),(R u1 Z18 1)⟩,⟨Z1009,(R Z4643 u103 103),Z1009,Z1009⟩,⟨(R u98 (R Z1763 u97 97) 98),(R Z5483 u103 103),(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u113 Z2549 113),(R Z6468 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z194,Z3619,Z7833,Z194⟩,⟨Z1192,(R (R Z4951 u12 12) u76 76),Z1192,Z1192⟩,⟨Z1987,Z5749,Z1987,Z1987⟩,⟨Z2760,Z6654,Z2760,Z2760⟩⟩,⟨⟨(R Z506 u76 76),Z3882,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1369,(R (R Z5022 u12 12) u76 76),Z1369,Z1369⟩,⟨Z2214,(R Z6056 u88 88),Z2214,Z2214⟩,⟨Z2867,Z6918,Z2867,Z2867⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4247,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1497 93),Z5302,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2333 45),Z6258,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u60 Z3067 60),(R Z7332 u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3460,(R Z7667 u88 88),(R u1 Z40 1)⟩,⟨Z1042,Z4715,Z1042,Z1042⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z5543 u103 103),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u49 Z2587 49),Z6508,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u72 Z275 72),Z3690,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R Z1222 u8 8),(R (R Z4968 u12 12) u76 76),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2053 u8 8),(R Z5834 u103 103),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2780,Z6692,Z2780,Z2780⟩⟩,⟨⟨Z554,(R (R Z4074 u12 12) u76 76),Z554,Z554⟩,⟨Z1395,(R (R Z5041 u12 12) u76 76),Z1395,Z1395⟩,⟨Z2237,Z6096,Z2237,Z2237⟩,⟨(R u60 Z2958 60),Z7004,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z926,Z4367,Z926,Z926⟩,⟨(R u93 Z1530 93),Z5339,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2383 45),(R Z6354 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3206 u128 128),Z7496,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3506,Z7715,(R u1 Z91 1)⟩,⟨Z1111,(R (R Z4915 u12 12) u76 76),Z1111,Z1111⟩,⟨(R u98 Z1848 98),(R Z5600 u103 103),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2628,Z6580,Z2628,Z2628⟩⟩,⟨⟨Z320,Z3741,Z320,Z320⟩,⟨Z1316,(R (R Z4985 u12 12) u76 76),Z1316,Z1316⟩,⟨Z2146,Z5974,Z2146,Z2146⟩,⟨Z2812,Z6797,Z2812,Z2812⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4102 u12 12) u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u60 Z1420 60),Z5097,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2279,Z6146,Z2279,Z2279⟩,⟨(R u60 Z3006 60),Z7091,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z968,(R Z4483 u103 103),Z968,Z968⟩,⟨(R u29 Z1569 29),(R Z5395 u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u64 Z2449 64),Z6390,(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨(R u64 Z3267 64),(R Z7531 u104 104),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3572,Z7788,(R u65 Z129 65)⟩,⟨Z1148,(R (R Z4932 u12 12) u76 76),Z1148,Z1148⟩,⟨Z1940,Z5713,Z1940,Z1940⟩,⟨(R u49 Z2682 49),(R Z6614 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z406,Z3813,Z406,Z406⟩,⟨Z1345,(R (R Z5003 u12 12) u76 76),Z1345,Z1345⟩,⟨(R u98 Z2179 98),Z6010,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z2844,(R Z6831 u104 104),Z2844,Z2844⟩⟩,⟨⟨(R u80 Z755 80),(R Z4159 u103 103),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1476 29),Z5198,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2316 109),Z6210,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3050 u124 124),Z7209,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z993,Z4555,Z993,Z993⟩,⟨(R (R Z1654 u88 88) u128 128),Z5434,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2508 113),Z6434,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3319,Z7550,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3385,Z7625,(R u65 Z22 65)⟩,⟨Z1023,Z4659,Z1023,Z1023⟩,⟨Z1772,Z5497,Z1772,Z1772⟩,⟨(R u113 Z2553 113),(R Z6476 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3645,Z7844,(R u65 Z226 65)⟩,⟨(R Z1196 u88 88),(R (R Z4955 u12 12) u76 76),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2001,Z5781,Z2001,Z2001⟩,⟨Z2768,Z6662,Z2768,Z2768⟩⟩,⟨⟨Z510,(R (R Z4051 u12 12) u76 76),Z510,Z510⟩,⟨Z1380,(R (R Z5027 u12 12) u76 76),Z1380,Z1380⟩,⟨Z2220,Z6068,Z2220,Z2220⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),Z6950,(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4282 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1501 29),Z5314,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2337 45),Z6268,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 (R u60 Z3071 60) 64),Z7351,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3465,(R Z7680 u88 88),(R u65 Z63 65)⟩,⟨(R u93 Z1076 93),Z4731,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1823,(R Z5551 u103 103),Z1823,Z1823⟩,⟨(R u49 Z2591 49),Z6516,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u72 Z284 72),Z3708,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u29 Z1255 29),(R (R Z4972 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2083,Z5864,Z2083,Z2083⟩,⟨Z2784,Z6704,Z2784,Z2784⟩⟩,⟨⟨Z558,(R (R Z4081 u12 12) u76 76),Z558,Z558⟩,⟨Z1403,(R (R Z5046 u12 12) u76 76),Z1403,Z1403⟩,⟨Z2241,Z6116,Z2241,Z2241⟩,⟨Z2979,Z7022,Z2979,Z2979⟩⟩,⟨⟨Z932,(R Z4390 u103 103),Z932,Z932⟩,⟨(R u93 Z1534 93),Z5353,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2393 45),Z6368,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3211,(R (R Z7504 u88 88) u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3538,Z7725,(R u1 Z101 1)⟩,⟨Z1119,(R (R Z4920 u12 12) u76 76),Z1119,Z1119⟩,⟨(R u98 Z1858 98),Z5606,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2660,Z6588,Z2660,Z2660⟩⟩,⟨⟨(R Z325 u8 8),Z3761,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1323,(R (R Z4990 u12 12) u76 76),Z1323,Z1323⟩,⟨Z2159,(R Z5982 u88 88),Z2159,Z2159⟩,⟨Z2820,(R Z6806 u88 88),Z2820,Z2820⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4114 u12 12) u76 76),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u60 Z1428 60),Z5116,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6156,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3025,Z7100,Z3025,Z3025⟩⟩,⟨⟨Z979,Z4515,Z979,Z979⟩,⟨(R u93 Z1590 93),Z5401,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u80 Z2474 80),Z6406,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R u64 (R u60 Z3271 60) 64),Z7535,(R u64 (R u60 Z3271 60) 64),(R u64 (R u60 Z3271 60) 64)⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3579,(R Z7801 u104 104),(R (R Z162 u8 8) u12 12)⟩,⟨Z1154,(R (R Z4937 u12 12) u76 76),Z1154,Z1154⟩,⟨(R Z1949 u34 34),(R Z5726 u103 103),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R u113 Z2714 113),(R Z6622 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3824,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1349,(R (R Z5007 u12 12) u76 76),Z1349,Z1349⟩,⟨Z2189,Z6018,Z2189,Z2189⟩,⟨(R u64 Z2848 64),Z6849,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z776,Z4171,Z776,Z776⟩,⟨(R u93 Z1485 93),Z5226,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2320 109),Z6218,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u60 Z3055 60),(R Z7267 u104 104),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z997,Z4583,Z997,Z997⟩,⟨(R u98 Z1749 98),Z5454,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u113 Z2514 113),Z6442,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3325,Z7555,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3422,(R Z7638 u88 88),(R u65 Z28 65)⟩,⟨Z1030,Z4679,Z1030,Z1030⟩,⟨Z1788,Z5508,Z1788,Z1788⟩,⟨(R u113 Z2557 113),(R Z6484 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z244,Z3671,Z244,Z244⟩,⟨Z1202,(R (R Z4959 u12 12) u76 76),Z1202,Z1202⟩,⟨Z2033,(R Z5794 u103 103),Z2033,Z2033⟩,⟨Z2772,Z6676,Z2772,Z2772⟩⟩,⟨⟨Z525,(R (R Z4062 u12 12) u76 76),Z525,Z525⟩,⟨Z1384,(R (R (R Z5031 u12 12) u76 76) u103 103),Z1384,Z1384⟩,⟨Z2224,Z6078,Z2224,Z2224⟩,⟨(R u49 Z2895 49),Z6957,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z904,Z4327,Z904,Z904⟩,⟨(R u29 Z1506 29),Z5321,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2357 109),Z6278,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7390,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3491,Z7700,(R u65 Z67 65)⟩,⟨(R u93 Z1088 93),(R (R Z4907 u12 12) u76 76),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1827,(R Z5564 u103 103),Z1827,Z1827⟩,⟨(R u113 Z2605 113),Z6526,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u72 Z288 72),Z3718,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u93 Z1292 93),(R (R Z4977 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2110 109),(R Z5907 u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2792,Z6737,Z2792,Z2792⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4087 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1408,(R (R Z5052 u12 12) u76 76),Z1408,Z1408⟩,⟨(R u60 Z2248 60),(R Z6124 u88 88),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z2991,Z7082,Z2991,Z2991⟩⟩,⟨⟨Z941,Z4415,Z941,Z941⟩,⟨Z1553,Z5376,Z1553,Z1553⟩,⟨(R u45 Z2398 45),(R Z6372 u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3255,(R Z7508 u88 88),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3545,(R Z7771 u104 104),(R u65 Z115 65)⟩,⟨Z1138,(R (R Z4924 u12 12) u76 76),Z1138,Z1138⟩,⟨(R Z1869 u104 104),Z5657,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2667,Z6595,Z2667,Z2667⟩⟩,⟨⟨(R u72 Z332 72),Z3773,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1330,(R (R (R Z4994 u12 12) u76 76) u103 103),Z1330,Z1330⟩,⟨Z2165,Z5994,Z2165,Z2165⟩,⟨(R Z2834 u103 103),Z6812,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u80 Z708 80),Z4123,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1441,Z5158,Z1441,Z1441⟩,⟨(R u45 Z2299 45),Z6178,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3042,Z7138,Z3042,Z3042⟩⟩,⟨⟨Z984,Z4531,Z984,Z984⟩,⟨(R u93 Z1594 93),Z5413,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2493 49),(R Z6418 u104 104),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u64 (R u60 Z3276 60) 64),(R Z7540 u104 104),(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z3591,(R Z7808 u104 104),(R (R Z166 u8 8) u12 12)⟩,⟨Z1160,(R (R Z4941 u12 12) u76 76),Z1160,Z1160⟩,⟨(R u98 Z1967 98),Z5734,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z2734,Z6634,Z2734,Z2734⟩⟩,⟨⟨Z459,Z3861,Z459,Z459⟩,⟨Z1354,(R (R (R Z5013 u12 12) u76 76) u103 103),Z1354,Z1354⟩,⟨Z2204,Z6030,Z2204,Z2204⟩,⟨Z2853,(R Z6857 u104 104),Z2853,Z2853⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4203,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u93 Z1489 93),Z5254,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2324 109),Z6238,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 (R u60 Z3059 60) 64),(R Z7308 u88 88),(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨Z1001,Z4603,Z1001,Z1001⟩,⟨(R u98 Z1754 98),(R Z5465 u103 103),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z6451 u88 88),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3337,(R (R Z7570 u88 88) u104 104),Z3337,Z3337⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35574 ok35574)
